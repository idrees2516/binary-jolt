//! Component and streamed proofs share the fixed-width integer PIOP round check.
//! The zerocheck sends its unscaled quadratic cofactor without its constant
//! coefficient; the bit query sends its quadratic without its linear one.

use binary_jolt_integer::{ProofPrime, Residue};
use jolt_transcript::{FieldTranscript, PrivateChannel};

use super::verify::{difficulty, draw_bits, PiopSend, INNER_DEGREE, OUTER_DEGREE};
use super::wire::SumcheckWire;
use super::PiopError;
use crate::{domain::PrimeDomain, error::BinaryJoltVerifierError, proof::stream::Stream};

pub(super) enum Rounds<'a, 'wire> {
    Component(&'a SumcheckWire),
    Body(&'a mut Stream<'wire>),
}

/// The challenges and the final claim of `rounds` rounds from `claim`.
pub(super) fn reduce_stream<'q, T: FieldTranscript<Residue<'q>>, P: PrimeDomain<'q>>(
    fq: &ProofPrime<'q>,
    mut source: Rounds<'_, '_>,
    transcript: &mut T,
    (mut claim, domain): (P::Value, &mut P),
    rounds: usize,
    equality: Option<&[Residue<'q>]>,
) -> Result<(Vec<Residue<'q>>, P::Value), BinaryJoltVerifierError> {
    let (degree, failure) = if equality.is_some() {
        (OUTER_DEGREE, PiopError::OuterSumcheck)
    } else {
        (INNER_DEGREE, PiopError::InnerSumcheck)
    };
    let bits = draw_bits::<T>(degree)?;
    let grind = difficulty(bits)?;
    if let Rounds::Component(proof) = &source {
        if proof.rounds.len() != rounds
            || proof.pow_nonces.len() != if grind.is_some() { rounds } else { 0 }
        {
            return Err(failure.into());
        }
    }
    crate::transcript::bind_derived_clear_hook(transcript, &claim);
    let mut challenges = Vec::with_capacity(rounds);
    for index in 0..rounds {
        let (wire, nonce) = match &mut source {
            Rounds::Body(stream) => {
                let (wire, nonce) = stream.residue_round(fq, grind)?;
                (wire, nonce.map(u64::from))
            }
            Rounds::Component(proof) => {
                let [a, b] = *proof.rounds.get(index).ok_or(failure)?;
                let decode = |x| fq.from_canonical(x).map_err(|_| PiopError::Encoding);
                (
                    [decode(a)?, decode(b)?],
                    proof.pow_nonces.get(index).copied(),
                )
            }
        };
        domain.receive(PiopSend::Round {
            inner: equality.is_none(),
            round: index,
        });
        let [low, high] = wire.map(|lane| domain.private(lane));
        transcript.append_private(&wire);
        transcript
            .check_public_grind(bits, nonce)
            .map_err(|_| failure)?;
        let r = transcript.challenge().map_err(|_| failure)?;
        // `constant + (high x + linear) x` from the sent `[low, high]`: the
        // eq-factored cofactor sends its linear term, the compressed round its constant.
        let (constant, linear) = if let Some(point) = equality {
            let tau = *point.get(index).ok_or(failure)?;
            let sum = domain.add(&low, &high);
            (domain.sub(&claim, &domain.scale(&sum, tau)), low)
        } else {
            let linear = domain.sub(&domain.sub(&domain.sub(&claim, &low), &low), &high);
            (low, linear)
        };
        let above = domain.scale(&domain.add(&domain.scale(&high, r), &linear), r);
        claim = domain.add(&constant, &above);
        challenges.push(r);
    }
    Ok((challenges, claim))
}
