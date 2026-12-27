//! The raw-byte advice host of a zero-knowledge advised genesis, after the endpoint
//! lookup (`specs/zk-hidden-shape.md`, "Shape columns and check order").

use crate::advice::AdviceRegion;
use crate::commitment::BitsCommitmentScheme;
use crate::domain::{StageDomain, Sum};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::grinding::GrindBits;
use crate::points::{eq, eq_index};
use crate::proof::stream::{Channel, Source};
use crate::statement::CheckedInputs;
use crate::transcript::absorb_send;
use binary_jolt_transcript::event::{Encoding, Message, Numbered};
use binary_jolt_transcript::sumcheck::BinaryDegreeSchedule;
use jolt_field::{One, Zero, F128};
use jolt_sumcheck::{round_pow_bits, DegreeSchedule};
use jolt_transcript::FieldTranscript;
use jolt_verifier::VerifierError;

type Read<T> = Result<T, BinaryJoltVerifierError>;

pub const STAGE: &str = "memory.advice";
pub const DEGREE: usize = 3;
/// The exit lanes `z`, `z⁺` and the packed byte.
pub const LANES: usize = 3;

/// The region of `advice` if `checked`'s row runs the host.
pub fn host<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    advice: Option<AdviceRegion>,
) -> Option<AdviceRegion> {
    advice.filter(|_| checked.is_zero_knowledge())
}

/// The loss of the initial group: `τ` of `variables` coordinates and the linear `c₀..c₃`.
pub const fn loss(variables: usize) -> usize {
    variables + 1
}

/// Draws `τ` of `variables = log₂ A` coordinates, low first, then `c₀` through `c₃`.
pub fn draw(
    transcript: &mut impl FieldTranscript<F128>,
    variables: usize,
) -> Read<(Vec<F128>, [F128; 4])> {
    let tau = transcript.challenge_vector(variables)?;
    let mut draw = || transcript.challenge();
    Ok((tau, [draw()?, draw()?, draw()?, draw()?]))
}

/// Runs the host on `region`.
pub fn verify_stream<'a, T: FieldTranscript<F128>, D: StageDomain>(
    region: Option<AdviceRegion>,
    channel: &mut Channel<'a, impl Source<'a>, T>,
    domain: &mut D,
) -> Read<()> {
    let Some(region) = region else {
        return Ok(());
    };
    let variables = region.capacity_bytes().trailing_zeros() as usize;
    let bits = round_pow_bits::<F128, T>(loss(variables)).map_err(failure)?;
    let grind = GrindBits::new(bits).ok_or(ProofDecodeError::GrindingDifficulty { bits });
    channel.grind((bits > 0).then_some(grind).transpose()?)?;
    let (tau, coefficients) = draw(&mut channel.transcript, variables)?;
    let schedule = DegreeSchedule::binary_uniform(variables, DEGREE);
    let zero = domain.constant(F128::zero());
    let (point, claim) = channel.reduce_framed_in(STAGE, true, &schedule, zero, domain)?;
    let sent = channel.stream.values::<LANES>()?;
    absorb_send(&mut channel.transcript, &sent);
    domain.receive(&Numbered::new(STAGE).next(Message::Output, Encoding::Vector, LANES));
    let lanes = domain.private_array(sent)?;
    check(domain, (&tau, &point), coefficients, &lanes, &claim)
}

/// Checks `claim = eq(τ,r) (1+z) [c₀z + c₁z⁺ + c₂eq(r,0) + c₃byte]` as one final pair.
fn check<D: StageDomain>(
    domain: &mut D,
    (tau, r): (&[F128], &[F128]),
    [c0, c1, c2, c3]: [F128; 4],
    [z, next, byte]: &[D::Value; LANES],
    claim: &D::Value,
) -> Read<()> {
    let weight = eq(tau, r).map_err(failure)?;
    let first = eq_index(r, 0).map_err(failure)?;
    let bracket = domain.add_scaled(&domain.constant(c2 * first), z, c0);
    let bracket = domain.add_scaled(&domain.add_scaled(&bracket, next, c1), byte, c3);
    let inactive = domain.add(z, &domain.constant(F128::one()));
    let bracket = domain.scale(&bracket, weight);
    let mut sum = Sum::new(domain.constant(F128::zero()));
    sum.add_product(domain, inactive, bracket)?;
    (sum.check(domain, claim))
        .map_err(|error| D::error(error, || failure("the advice host's final claim disagrees")))
}

fn failure(reason: impl ToString) -> BinaryJoltVerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: STAGE.to_owned(),
        reason: reason.to_string(),
    }
    .into()
}
