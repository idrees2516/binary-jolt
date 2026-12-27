//! Component and streamed proofs share the fixed-width integer PIOP round check.
//! The zerocheck sends its unscaled quadratic cofactor without its constant
//! coefficient; the bit query and the residual send their quadratics without
//! their linear ones.

use binary_jolt_integer::{ProofPrime, Residue};
use jolt_transcript::{FieldTranscript, PrivateChannel};

use super::residual::RESIDUAL_LOSS;
use super::sampler::{sample, Support, WindowDraw};
use super::verify::{difficulty, draw_bits, PiopSend, INNER_DEGREE, OUTER_DEGREE};
use super::wire::SumcheckWire;
use super::PiopError;
use crate::transcript::absorb_send;
use crate::{domain::PrimeDomain, error::BinaryJoltVerifierError, proof::stream::Stream};

pub(super) enum Rounds<'a, 'wire> {
    Component(&'a SumcheckWire),
    Body(&'a mut Stream<'wire>),
}

/// A round's quadratic format and challenge site.
#[derive(Clone, Copy)]
pub(super) enum Format<'a, 'q> {
    /// The zerocheck's cofactor, eq-factored at `tau`.
    Outer(&'a [Residue<'q>]),
    Inner,
    /// A residual round: a `stage-send` frame, then a challenge outside zero
    /// and one.
    Residual,
}

/// The challenges and the final claim of `rounds` rounds from `claim`. A ZK
/// proof draws each challenge by [`sample`] through `window`.
pub(super) fn reduce_stream<'q, T: FieldTranscript<Residue<'q>>, P: PrimeDomain<'q>>(
    fq: &ProofPrime<'q>,
    mut source: Rounds<'_, '_>,
    (transcript, window): (&mut T, Option<WindowDraw<T>>),
    (mut claim, domain): (P::Value, &mut P),
    rounds: usize,
    format: Format<'_, 'q>,
) -> Result<(Vec<Residue<'q>>, P::Value), BinaryJoltVerifierError> {
    let (bits, failure, support) = match format {
        Format::Outer(_) => (
            draw_bits::<T>(OUTER_DEGREE)?,
            PiopError::OuterSumcheck,
            Support::Field,
        ),
        Format::Inner => (
            draw_bits::<T>(INNER_DEGREE)?,
            PiopError::InnerSumcheck,
            Support::Field,
        ),
        Format::Residual => (
            Support::Restricted.bits(fq, RESIDUAL_LOSS)?,
            PiopError::ResidualSumcheck,
            Support::Restricted,
        ),
    };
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
        domain.receive(match format {
            Format::Residual => PiopSend::Residual { round: index },
            Format::Outer(_) | Format::Inner => PiopSend::Round {
                inner: matches!(format, Format::Inner),
                round: index,
            },
        });
        let [low, high] = wire.map(|lane| domain.private(lane));
        if let Format::Residual = format {
            absorb_send(transcript, &wire.map(|lane| fq.to_canonical(lane)));
        } else {
            transcript.append_private(&wire);
        }
        transcript
            .check_public_grind(bits, nonce)
            .map_err(|_| failure)?;
        let r = match window {
            Some(window) => sample(fq, support, || window(transcript))?,
            None => transcript.challenge().map_err(|_| failure)?,
        };
        // `constant + (high x + linear) x` from the sent `[low, high]`: the
        // eq-factored cofactor sends its linear term, the compressed round its constant.
        let (constant, linear) = if let Format::Outer(point) = format {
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
