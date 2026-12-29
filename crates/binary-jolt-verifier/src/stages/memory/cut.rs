//! The cut host of a zero-knowledge First or Middle chunk
//! (`specs/zk-hidden-shape.md`, "Shape columns and check order", Cycles), after
//! the stall host: `log_T` rounds of `Σ_u eq(τ,u) Σ_i c_i C_i(u) = 0` over the
//! checks `d(1 + d)`, `eq(u,0) d`, `d(1 + d⁺)`, `e(1 + e)`, `e + (1 + d) d⁺`
//! and `d Inc`, with `d_T = 1` in `d⁺`.

use crate::commitment::BitsCommitmentScheme;
use crate::domain::{StageDomain, Sum, TraceRead};
use crate::error::BinaryJoltVerifierError;
use crate::points::eq_index;
use crate::proof::stream::{Channel, Source};
use crate::stages::memory::bytecode::stall::{exit, failure, reduce, wire_bytes};
use crate::statement::CheckedInputs;
use binary_jolt_arith::TraceExponent;
use binary_jolt_transcript::event::EventId;
use jolt_field::F128;
use jolt_transcript::FieldTranscript;

type Read<T> = Result<T, BinaryJoltVerifierError>;

pub const STAGE: &str = "memory.cut";
/// The exit lanes `d(ρ), d⁺(ρ), e(ρ), Inc(ρ)`.
const LANES: usize = 4;

/// The trace exponent of `checked`'s row if it runs the host.
pub fn host<S: BitsCommitmentScheme>(checked: &CheckedInputs<'_, S>) -> Option<TraceExponent> {
    (checked.is_zero_knowledge() && checked.role().has_output()).then(|| checked.trace_exponent())
}

/// The host's exit event, with its private width.
pub fn exit_event() -> EventId<'static> {
    exit(STAGE, LANES)
}

pub(crate) fn wire_allowance(log_T: TraceExponent) -> usize {
    wire_bytes(log_T, LANES)
}

/// Runs the host at `log_T` and obliges its exit lanes to the cycle columns
/// `d` and `e`, the shift of `d` and the increment word at the final point.
pub fn verify_stream<'a, D: StageDomain>(
    log_T: Option<TraceExponent>,
    channel: &mut Channel<'a, impl Source<'a>, impl FieldTranscript<F128>>,
    domain: &mut D,
) -> Read<()> {
    let Some(log_T) = log_T else {
        return Ok(());
    };
    let cycle = |column, point: &[F128], shift| TraceRead::Cycle { column, point: point.to_vec(), shift };
    let reads = |rho: &[F128]| {
        let increment = TraceRead::Increment { point: rho.to_vec() };
        [cycle(0, rho, false), cycle(0, rho, true), cycle(1, rho, false), increment]
    };
    let host = reduce::<6, LANES, D>((STAGE, log_T), reads, channel, domain)?;
    let first = eq_index(&host.rho, 0).map_err(|error| failure(STAGE, error))?;
    check(domain, (host.weight, first), host.coefficients, &host.lanes, &host.claim)
}

/// Checks `claim = eq(τ,ρ) {d [c₀ + c₂ + c₁eq(ρ,0) + c₀d + (c₂ + c₄)d⁺ + c₅Inc]
/// + e [c₃ + c₄ + c₃e] + c₄d⁺}` as two final pairs.
fn check<D: StageDomain>(
    domain: &mut D,
    (weight, first): (F128, F128),
    [c0, c1, c2, c3, c4, c5]: [F128; 6],
    [d, next, e, inc]: &[D::Value; LANES],
    claim: &D::Value,
) -> Read<()> {
    let cut = domain.add_scaled(&domain.constant(c0 + c2 + c1 * first), d, c0);
    let cut = domain.add_scaled(&domain.add_scaled(&cut, next, c2 + c4), inc, c5);
    let edge = domain.add_scaled(&domain.constant(c3 + c4), e, c3);
    let mut sum = Sum::new(domain.scale(next, c4 * weight));
    sum.add_chain(domain, [d.clone(), cut].into_iter(), weight)?;
    sum.add_chain(domain, [e.clone(), edge].into_iter(), weight)?;
    sum.check(domain, claim)
        .map_err(|error| D::error(error, || failure(STAGE, "the cut host's final claim disagrees")))
}
