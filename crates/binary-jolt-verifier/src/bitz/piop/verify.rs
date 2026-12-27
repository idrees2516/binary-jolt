//! The integer PIOP verifier: the zerocheck, the bit query, and their transcript
//! schedule.

use crate::{
    bitz::front::FrontError, domain::PrimeDomain, error::BinaryJoltVerifierError,
    grinding::GrindBits, proof::stream::Stream,
};
use binary_jolt_integer::{ProofPrime, Residue};
use jolt_sumcheck::round_pow_bits;
use jolt_transcript::{ClearDomain, FieldTranscript, RuntimePrimeChallenge, Transcript};

use super::claims::recipe;
use super::layout::IntegerLayout;
use super::query::{batched_claim, block_weights};
use super::residual::{self, Terminal};
use super::rounds::{reduce_stream, Format, Rounds};
use super::sampler::{draws, Window, WindowDraw};
use super::weight::coefficient_at;
use super::wire::PiopProof;
use super::{LogicalBitQuery, PiopError};
use crate::transcript::{absorb, Integers128};

/// The degree of the zerocheck's normalized round cofactor: `A * B`.
pub const OUTER_DEGREE: usize = 2;
/// The degree of the bit query's round polynomials: `W * x`.
pub const INNER_DEGREE: usize = 2;

/// Proof-of-work bits that bring a draw with soundness loss `loss` to the
/// security target, priced from the actual q (rule P4).
pub fn draw_bits<'q, T: FieldTranscript<Residue<'q>>>(loss: usize) -> Result<u32, PiopError> {
    if loss == 0 {
        return Ok(0);
    }
    round_pow_bits::<Residue<'q>, T>(loss).map_err(|_| PiopError::Difficulty)
}

/// Fails unless this thread leases `fq`'s modulus, which the clear domain's
/// operators read.
pub fn require_lease(fq: &ProofPrime<'_>) -> Result<(), PiopError> {
    let leased = Residue::modulus() == fq.modulus().value();
    leased.then_some(()).ok_or(PiopError::Lease)
}

/// One prime-field message of the PIOP, in transcript order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PiopSend {
    /// A round of the zerocheck, or of the bit query when `inner`.
    Round { inner: bool, round: usize },
    /// The zerocheck's `3E` terminal claims.
    Claims,
    /// The bit query's terminal value `u`.
    Value,
    /// A round of a ZK proof's prime-field residual.
    Residual { round: usize },
    /// The residual's endpoints `(a, d)`, whose pads are the free cells.
    Endpoint,
}

/// The zerocheck's challenges after `q`: `tau` over the record variables and
/// the guard coefficients `eta_1..eta_(E-1)`, with `eta_0 = 1` prepended.
pub struct OuterChallenges<'q> {
    pub tau: Vec<Residue<'q>>,
    pub eta: Vec<Residue<'q>>,
}

impl<'q> OuterChallenges<'q> {
    /// Splits the joint draw of `m + E - 1` challenges.
    pub fn new(fq: &ProofPrime<'q>, mut draw: Vec<Residue<'q>>, log_slots: usize) -> Self {
        let mut eta = vec![fq.one()];
        eta.extend(draw.split_off(log_slots.min(draw.len())));
        Self { tau: draw, eta }
    }

    /// Checks the normalized claim against the ordered A, B, C terminals,
    /// with one product `A * B` per equation slot. Fails with
    /// [`PiopError::Lease`] unless the thread leases `fq`'s modulus.
    pub fn check_residual<P: PrimeDomain<'q>>(
        &self,
        (fq, domain): (&ProofPrime<'q>, &mut P),
        equation_slots: usize,
        claims: &[P::Value],
        output_claim: P::Value,
    ) -> Result<(), BinaryJoltVerifierError> {
        let (triples, remainder) = claims.as_chunks::<3>();
        if triples.len() != equation_slots
            || self.eta.len() != equation_slots
            || !remainder.is_empty()
        {
            return Err(PiopError::ClaimCount.into());
        }
        require_lease(fq)?;
        let mismatch = |error| P::error(error, || PiopError::OuterCheck.into());
        let mut residual = domain.constant(fq.zero());
        for (slot, ([a, b, c], &eta)) in triples.iter().zip(&self.eta).enumerate() {
            let ab = domain.product(a.clone(), b.clone()).map_err(mismatch)?;
            residual = recipe::residual(
                residual,
                [ab, c.clone()],
                (slot != 0).then_some(eta),
                |e, x| domain.scale(&x, e),
                |x, y| domain.sub(&x, &y),
                |x, y| domain.add(&x, &y),
            );
        }
        domain
            .check_zero(domain.sub(&output_claim, &residual))
            .map_err(mismatch)
    }
}

/// Verifies an integer PIOP proof for `layout` and returns the logical-bit query
/// it reduces to.
///
/// The transcript must already bind q (step `spartan.integer-prime`), and the
/// caller must hold the modulus lease `fq` came from: the
/// sumcheck verifier uses the field operators, which read it. Without it,
/// `verify` fails with [`PiopError::Lease`] before any draw.
///
/// Schedule: grind at loss [`IntegerLayout::outer_draw_loss`];
/// draw `tau || eta`; the normalized degree-2 zerocheck from claim 0 (see [`super::rounds`]); absorb the `3E`
/// claims; grind at loss 1; draw `3E` lambdas; the
/// degree-2 bit query from `v`; absorb `u`.
pub fn verify<'q, T: FieldTranscript<Residue<'q>>>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    proof: &PiopProof,
    transcript: &mut T,
) -> Result<LogicalBitQuery<'q>, PiopError> {
    if layout.zerocheck_rounds().is_none()
        && (!proof.outer.rounds.is_empty() || !proof.outer.pow_nonces.is_empty())
    {
        return Err(PiopError::OuterSumcheck);
    }
    run(
        fq,
        layout,
        Input::Component(proof),
        (transcript, None),
        &mut ClearDomain,
    )
    .map_err(PiopError::from)
}

/// [`verify`] over a proof body in `domain`. A domain with
/// [`PrimeDomain::free_cells`] checks the outer terminal by the prime-field
/// residual after `u`, not by [`OuterChallenges::check_residual`], and
/// returns the query whose value batches the inner check and the residual.
pub(crate) fn verify_stream<'q, T, P: PrimeDomain<'q>>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    stream: &mut Stream<'_>,
    transcript: &mut T,
    domain: &mut P,
) -> Result<LogicalBitQuery<'q, P::Value>, BinaryJoltVerifierError>
where
    T: FieldTranscript<Residue<'q>> + FieldTranscript<Window>,
{
    let window = <T as FieldTranscript<Window>>::challenge;
    run(
        fq,
        layout,
        Input::Body(stream),
        (transcript, Some(window)),
        domain,
    )
}

/// [`verify_stream`] in the clear, for a transcript without raw windows.
#[cfg(feature = "test-utils")]
pub(crate) fn verify_clear_stream<'q, T: FieldTranscript<Residue<'q>>>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    stream: &mut Stream<'_>,
    transcript: &mut T,
) -> Result<LogicalBitQuery<'q>, BinaryJoltVerifierError> {
    let input = Input::Body(stream);
    run(fq, layout, input, (transcript, None), &mut ClearDomain)
}

impl From<PiopError> for BinaryJoltVerifierError {
    fn from(error: PiopError) -> Self {
        Self::Integer(FrontError::Piop(error))
    }
}

/// The PIOP error of a component proof; any other failure is a wire error.
impl From<BinaryJoltVerifierError> for PiopError {
    fn from(error: BinaryJoltVerifierError) -> Self {
        if let BinaryJoltVerifierError::Integer(FrontError::Piop(error)) = error {
            error
        } else {
            Self::Wire
        }
    }
}

enum Input<'p, 'wire> {
    Component(&'p PiopProof),
    Body(&'p mut Stream<'wire>),
}

pub(super) fn difficulty(bits: u32) -> Result<Option<GrindBits>, PiopError> {
    if bits == 0 {
        Ok(None)
    } else {
        GrindBits::new(bits).map(Some).ok_or(PiopError::Difficulty)
    }
}

impl Input<'_, '_> {
    fn grind<'q, T: FieldTranscript<Residue<'q>>>(
        &mut self,
        transcript: &mut T,
        bits: u32,
        phase: PiopError,
        select: impl FnOnce(&PiopProof) -> Option<u64>,
    ) -> Result<(), BinaryJoltVerifierError> {
        let nonce = match self {
            Self::Component(proof) => select(proof),
            Self::Body(stream) => stream.nonce(difficulty(bits)?)?.map(u64::from),
        };
        transcript
            .check_public_grind(bits, nonce)
            .map_err(|_| phase)?;
        Ok(())
    }

    /// The sent residues' values in `domain`.
    fn terminal<'q, T: Transcript, P: PrimeDomain<'q>>(
        &mut self,
        (fq, domain): (&ProofPrime<'q>, &mut P),
        transcript: &mut T,
        (send, count): (PiopSend, usize),
        select: impl FnOnce(&PiopProof) -> &[u128],
    ) -> Result<Vec<P::Value>, BinaryJoltVerifierError> {
        let (words, values);
        let canonical = match self {
            Self::Component(proof) => {
                let sent = select(proof);
                if sent.len() != count {
                    return Err(PiopError::ClaimCount.into());
                }
                values = sent
                    .iter()
                    .map(|&word| fq.from_canonical(word).map_err(|_| PiopError::Encoding))
                    .collect::<Result<Vec<_>, _>>()?;
                sent
            }
            Self::Body(stream) => {
                values = stream.residues(fq, count)?;
                words = values
                    .iter()
                    .map(|&value| fq.to_canonical(value))
                    .collect::<Vec<_>>();
                &words
            }
        };
        let payload = Integers128::new(canonical, count).map_err(|_| PiopError::ClaimCount)?;
        absorb(transcript, &payload);
        domain.receive(send);
        Ok(values.iter().map(|&value| domain.private(value)).collect())
    }
}

/// A domain with free cells and a `window` runs the ZK proof.
fn run<'q, T: FieldTranscript<Residue<'q>>, P: PrimeDomain<'q>>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    mut input: Input<'_, '_>,
    (transcript, window): (&mut T, Option<WindowDraw<T>>),
    domain: &mut P,
) -> Result<LogicalBitQuery<'q, P::Value>, BinaryJoltVerifierError> {
    require_lease(fq)?;
    let zk = domain.free_cells().zip(window);
    let window = zk.as_ref().map(|&(_, window)| window);
    let log_slots = layout.log_slots();
    let outer_rounds = layout.zerocheck_rounds();
    let claim_count = 3 * layout.equation_slots();

    input.grind(
        transcript,
        draw_bits::<T>(layout.outer_draw_loss())?,
        PiopError::OuterGrind,
        |p| p.outer_nonce,
    )?;
    let draw = draws(
        fq,
        transcript,
        window,
        log_slots + layout.equation_slots() - 1,
    )?;
    let challenges = OuterChallenges::new(fq, draw, log_slots);
    let zero = domain.constant(fq.zero());
    let (rho, outer) = match outer_rounds {
        Some(_) => reduce_stream(
            fq,
            match &mut input {
                Input::Component(proof) => Rounds::Component(&proof.outer),
                Input::Body(stream) => Rounds::Body(stream),
            },
            (&mut *transcript, window),
            (zero, &mut *domain),
            log_slots,
            Format::Outer(&challenges.tau),
        )?,
        None => (Vec::new(), zero),
    };
    let claims = input.terminal(
        (fq, &mut *domain),
        transcript,
        (PiopSend::Claims, claim_count),
        |p| &p.claims,
    )?;
    let residual = if let Some((free, window)) = zk {
        Some((outer, free, window))
    } else {
        challenges.check_residual((fq, &mut *domain), layout.equation_slots(), &claims, outer)?;
        None
    };

    input.grind(transcript, draw_bits::<T>(1)?, PiopError::InnerGrind, |p| {
        p.inner_nonce
    })?;
    let lambdas = draws(fq, transcript, window, claim_count)?;
    let weights = block_weights(fq, layout, &rho);
    let claim = batched_claim((fq, &*domain), layout, &weights, &lambdas, &claims)?;
    let (point, output) = reduce_stream(
        fq,
        match &mut input {
            Input::Component(proof) => Rounds::Component(&proof.inner),
            Input::Body(stream) => Rounds::Body(stream),
        },
        (&mut *transcript, window),
        (claim, &mut *domain),
        layout.log_bits(),
        Format::Inner,
    )?;
    let values = input.terminal((fq, &mut *domain), transcript, (PiopSend::Value, 1), |p| {
        std::slice::from_ref(&p.value)
    })?;
    let Some(value) = values.into_iter().next() else {
        return Err(PiopError::ClaimCount.into());
    };
    let weight = coefficient_at(fq, layout, &weights, &rho, &lambdas, &point);
    let difference = domain.sub(&output, &domain.scale(&value, weight));
    let Some((output, free, window)) = residual else {
        domain
            .check_zero(difference)
            .map_err(|error| P::error(error, || PiopError::InnerCheck.into()))?;
        return Ok(LogicalBitQuery { point, value });
    };
    let Input::Body(stream) = input else {
        return Err(PiopError::Wire.into());
    };
    let terminal = Terminal {
        eta: &challenges.eta,
        claims: &claims,
        output,
        free,
        inner: difference,
    };
    let value = residual::verify(fq, stream, (transcript, window), domain, (terminal, value))?;
    Ok(LogicalBitQuery { point, value })
}
