//! The stall host of a zero-knowledge row (`specs/zk-hidden-shape.md`, "Shape
//! columns and check order", Cycles), after the endpoint lookup: `log_T`
//! rounds of `Σ_u eq(τ,u) [a p(1 + p) + b p(1 + p⁺) + c p Inc] = 0`, with
//! `p_T = 1` in `p⁺`. The address batch checks `p = E(h, x)`.

use crate::commitment::BitsCommitmentScheme;
use crate::domain::{StageDomain, Sum, TraceRead};
use crate::error::BinaryJoltVerifierError;
use crate::points;
use crate::proof::stream::{Channel, Source};
use crate::stages::memory::prefix::grind_group;
use crate::statement::CheckedInputs;
use crate::transcript::absorb_send;
use binary_jolt_arith::TraceExponent;
use binary_jolt_transcript::event::{Encoding, EventId, Message, Numbered};
use binary_jolt_transcript::sumcheck::BinaryDegreeSchedule;
use jolt_field::{Zero, F128};
use jolt_sumcheck::DegreeSchedule;
use jolt_transcript::FieldTranscript;
use jolt_verifier::VerifierError;

type Read<T> = Result<T, BinaryJoltVerifierError>;

pub const STAGE: &str = "memory.stall";
/// The degree of every cycles host's rounds: this host's and the cut host's.
pub const DEGREE: usize = 3;
/// The exit lanes `p(ρ), p⁺(ρ), Inc(ρ)`.
const EXIT: usize = 3;

/// The loss of a cycles host's initial group: `τ` of `log_T` coordinates and the linear coefficients.
pub fn loss(log_T: TraceExponent) -> usize {
    usize::from(log_T.get()) + 1
}

/// The most bytes that a cycles host with `lanes` exit lanes sends at `log_T`: the initial nonce,
/// every round with its nonce, then the exit.
pub(crate) fn wire_bytes(log_T: TraceExponent, lanes: usize) -> usize {
    8 + (16 * DEGREE + 8) * usize::from(log_T.get()) + 16 * lanes
}

pub(super) fn wire_allowance(log_T: TraceExponent) -> usize {
    wire_bytes(log_T, EXIT)
}

/// Draws `τ` of `log_T` variables, low first, then a cycles host's `K` coefficients in the order
/// of its checks.
pub fn draw<const K: usize>(
    transcript: &mut impl FieldTranscript<F128>,
    log_T: TraceExponent,
) -> Read<(Vec<F128>, [F128; K])> {
    let tau = (0..log_T.get()).map(|_| transcript.challenge()).collect::<Result<_, _>>()?;
    let mut coefficients = [F128::zero(); K];
    for coefficient in &mut coefficients {
        *coefficient = transcript.challenge()?;
    }
    Ok((tau, coefficients))
}

/// The host's exit event, with its private width.
pub fn exit_event() -> EventId<'static> {
    exit(STAGE, EXIT)
}

pub(crate) fn exit(stage: &'static str, lanes: usize) -> EventId<'static> {
    Numbered::new(stage).next(Message::Output, Encoding::Vector, lanes)
}

/// A cycles host after its rounds: `eq(τ,ρ)`, its coefficients, `ρ`, its exit lanes and the
/// reduced claim.
pub(crate) struct Reduced<const K: usize, const N: usize, V> {
    pub weight: F128,
    pub coefficients: [F128; K],
    pub rho: Vec<F128>,
    pub lanes: [V; N],
    pub claim: V,
}

/// Runs a cycles host at a positive `log_T`: its initial group, `log_T` rounds from a zero claim
/// and one exit send, whose lanes it obliges to `reads` at the final point `ρ`.
pub(crate) fn reduce<'a, const K: usize, const N: usize, D: StageDomain>(
    (stage, log_T): (&'static str, TraceExponent),
    reads: impl FnOnce(&[F128]) -> [TraceRead; N],
    channel: &mut Channel<'a, impl Source<'a>, impl FieldTranscript<F128>>,
    domain: &mut D,
) -> Read<Reduced<K, N, D::Value>> {
    if log_T.get() == 0 {
        return Err(failure(stage, "the trace exponent is zero"));
    }
    grind_group(channel, (stage, loss(log_T)))?;
    let (tau, coefficients) = draw(&mut channel.transcript, log_T)?;
    let schedule = DegreeSchedule::binary_uniform(tau.len(), DEGREE);
    let zero = domain.constant(F128::zero());
    let (rho, claim) = channel.reduce_framed_in(stage, Some(0), &schedule, zero, domain)?;
    let sent = channel.stream.values::<N>()?;
    absorb_send(&mut channel.transcript, &sent);
    domain.receive(&exit(stage, N));
    let lanes = domain.private_array(sent)?;
    for (lane, read) in lanes.iter().zip(reads(&rho)) {
        domain.oblige_trace(|_| (lane.clone(), read));
    }
    let weight = points::eq(&tau, &rho).map_err(|error| failure(stage, error))?;
    Ok(Reduced { weight, coefficients, rho, lanes, claim })
}

/// Runs the host on a zero-knowledge row and obliges its exit lanes to the
/// stall column, its shift and the increment word at the final point.
pub(crate) fn verify_stream<'a, S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    channel: &mut Channel<'a, impl Source<'a>, impl FieldTranscript<F128>>,
    domain: &mut D,
) -> Read<()> {
    if !checked.is_zero_knowledge() {
        return Ok(());
    }
    let stall = |point: &[F128], shift| TraceRead::Cycle { column: 0, point: point.to_vec(), shift };
    let increment = |point: &[F128]| TraceRead::Increment { point: point.to_vec() };
    let reads = |rho: &[F128]| [stall(rho, false), stall(rho, true), increment(rho)];
    let host = reduce((STAGE, checked.trace_exponent()), reads, channel, domain)?;
    check(domain, host.weight, host.coefficients, &host.lanes, &host.claim)
}

pub(crate) fn failure(stage: &str, reason: impl ToString) -> BinaryJoltVerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: stage.to_owned(),
        reason: reason.to_string(),
    }
    .into()
}

/// Checks `claim = eq(τ,ρ) p [(a + b) + a p + b p⁺ + c Inc]` as one product.
fn check<D: StageDomain>(
    domain: &mut D,
    weight: F128,
    [a, b, c]: [F128; 3],
    [p, next, inc]: &[D::Value; EXIT],
    claim: &D::Value,
) -> Read<()> {
    let bracket = domain.add_scaled(&domain.constant(a + b), p, a);
    let bracket = domain.add_scaled(&bracket, next, b);
    let bracket = domain.add_scaled(&bracket, inc, c);
    let mut sum = Sum::new(domain.constant(F128::zero()));
    sum.add_chain(domain, [p.clone(), bracket].into_iter(), weight)?;
    sum.check(domain, claim)
        .map_err(|error| D::error(error, || failure(STAGE, "the stall host's final claim disagrees")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stages::counted::Counted;

    // keep: (e) the final check takes one pair and no slot, accepts the
    // reduced claim of a stalling suffix and rejects a stall that breaks the
    // suffix, a nonzero increment on a stall and a non-bit stall
    #[test]
    fn the_final_check_rejects_each_broken_stall() {
        let [a, b, c, weight] = [3, 5, 7, 11].map(F128::from_raw);
        let run = |lanes: [u128; 3]| {
            let [p, next, inc] = lanes.map(F128::from_raw);
            let claim = weight * p * ((a + b) + a * p + b * next + c * inc);
            let mut domain = Counted::default();
            let lanes = [p, next, inc];
            let accepted = check(&mut domain, weight, [a, b, c], &lanes, &F128::zero()).is_ok();
            let reduced = check(&mut Counted::default(), weight, [a, b, c], &lanes, &claim);
            (accepted, reduced.is_ok(), (domain.0, domain.1))
        };
        assert_eq!(run([1, 1, 0]), (true, true, (0, 1)));
        assert_eq!(run([0, 0, 9]), (true, true, (0, 1)));
        for broken in [[1, 0, 0], [1, 1, 9], [2, 1, 0]] {
            assert_eq!(run(broken), (false, true, (0, 1)), "{broken:?}");
        }
    }
}
