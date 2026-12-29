//! The prover of a zero-knowledge row's stall host, after the endpoint lookup.

use super::lookup::{grind, send_round};
use crate::bitz::front::shape;
use crate::error::BinaryJoltProverError;
use binary_jolt_arith::{BitsRow, Layout, TraceExponent};
use binary_jolt_kernels::round::{DenseProducts, ProductTerm};
use binary_jolt_transcript::event::{Encoding, EventId, Message, Numbered, Sends};
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::points::equality_table;
use binary_jolt_verifier::stages::memory::bytecode::stall::{draw, exit_event, loss, DEGREE};
use binary_jolt_verifier::stages::memory::bytecode::verify::final_index;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::{absorb_send, PreparedTranscript};
use jolt_field::{One, Zero, F128};
use jolt_poly::UnivariatePoly;
use jolt_prover::ProverError;
use jolt_sumcheck::{compressed_wire, SumcheckError};

/// The stall column `p_j = [x(j) = h]` of the one-sheet trace `rows`, where `h`
/// is the bytecode index of the final PC.
pub fn column<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    layout: &Layout,
    rows: &[BitsRow],
) -> Result<Vec<bool>, BinaryJoltProverError> {
    let h = final_index(checked)?;
    if rows.len() != 1 << checked.log_T() {
        return Err(shape());
    }
    Ok(rows
        .iter()
        .map(|row| layout.bytecode_index(row) == h)
        .collect())
}

/// `p(point) = Σ_j eq(point, j) p_j`.
pub(crate) fn read(column: &[bool], point: &[F128]) -> Result<F128, BinaryJoltProverError> {
    let eq = equality_table(point)?;
    Ok(eq
        .iter()
        .zip(column)
        .filter(|(_, &p)| p)
        .map(|(w, _)| *w)
        .sum())
}

/// Grinds the initial group, then sends `log_T` rounds of `eq(τ,·) [a p(1 + p) + b p(1 + p⁺) + c p Inc]`,
/// low variable first, then the exit `p(ρ), p⁺(ρ), Inc(ρ)`. `p` is [`column`].
pub(super) fn prove<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    p: &[bool],
    (layout, rows): (&Layout, &[BitsRow]),
    at: (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    let bit = |on: bool| if on { F128::one() } else { F128::zero() };
    let next = p.iter().skip(1).copied().chain([true]).map(bit).collect();
    let inc = rows
        .iter()
        .map(|row| F128::from_raw(u128::from(layout.inc(row))));
    let tables = vec![p.iter().copied().map(bit).collect(), next, inc.collect()];
    let terms = |[a, b, c]: [F128; 3]| {
        vec![
            term(a + b, &[0, 1]),
            term(a, &[0, 1, 1]),
            term(b, &[0, 1, 2]),
            term(c, &[0, 1, 3]),
        ]
    };
    let host = (exit_event(), checked.trace_exponent());
    prove_host(host, tables, terms, at, sends)
}

pub(super) fn term(coefficient: F128, factors: &[usize]) -> ProductTerm {
    ProductTerm {
        coefficient,
        factors: factors.to_vec(),
    }
}

/// Grinds a cycles host's initial group at `log_T` and draws `τ` and its coefficients, then runs
/// [`prove_rounds`] over `log_T` variables.
pub(super) fn prove_host<const K: usize>(
    (event, log_T): (EventId<'static>, TraceExponent),
    tables: Vec<Vec<F128>>,
    terms: impl FnOnce([F128; K]) -> Vec<ProductTerm>,
    (transcript, wire): (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    grind(event.stage, (loss(log_T), 0), (transcript, wire))?;
    let (tau, coefficients) = draw(transcript, log_T)?;
    let host = (event, tau.as_slice());
    prove_rounds(host, tables, terms(coefficients), (transcript, wire), sends)
}

/// Sends `|τ|` rounds of `terms` over `eq(τ,·)` and `tables` as host `event.member`, low variable
/// first, then the exit `event` of the first `event.width` tables at the final point. Factor 0 of a
/// term is `eq(τ,·)`.
pub(super) fn prove_rounds(
    (event, tau): (EventId<'static>, &[F128]),
    mut tables: Vec<Vec<F128>>,
    terms: Vec<ProductTerm>,
    (transcript, wire): (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    let stage = event.stage;
    tables.insert(0, equality_table(tau)?);
    let products = DenseProducts::<{ DEGREE + 1 }>::new(tables, terms, tau.len());
    let mut products = products
        .map_err(SumcheckError::backend)
        .map_err(ProverError::from)?;
    let mut events = Numbered::new(stage);
    for round in 0..tau.len() {
        let message = UnivariatePoly::new(products.message());
        let coefficients = compressed_wire(&message, DEGREE).map_err(ProverError::from)?;
        let next = events.next(Message::Round, Encoding::Vector, DEGREE);
        let at = (
            EventId {
                member: event.member,
                ..next
            },
            round,
        );
        let challenge = send_round(at, &coefficients, (transcript, wire), sends)?;
        let bound = products.bind(challenge).map_err(SumcheckError::backend);
        bound.map_err(ProverError::from)?;
    }
    let values = products.values();
    let exit = values.get(1..=event.width).ok_or_else(shape)?;
    let sent = sends.send(&event, exit);
    wire.fields(stage, &sent);
    absorb_send(transcript, &sent);
    Ok(())
}
