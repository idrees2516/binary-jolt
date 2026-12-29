//! The endpoint lookup of a zero-knowledge row (`specs/zk-hidden-shape.md`,
//! "Private halt and advice"), after the last column reduction:
//! `Σ_k E(h,k) [λV(k) + μW(k) + νH(k)] = λ + μ pack(f) + ν`.

use super::stall;
use crate::stages::memory::cut;
use super::verify::{endpoint_width, HaltEndpoint};
use crate::commitment::{BitsCommitmentScheme, Face};
use crate::domain::{Factor, StageDomain, Sum, TraceRead};
use crate::error::BinaryJoltVerifierError;
use crate::proof::stream::{Channel, Source};
use crate::public::bytecode::{endpoint_target, HaltSuccessor, HaltTables};
use crate::stages::memory::records;
use crate::statement::CheckedInputs;
use crate::transcript::absorb_send;
use binary_jolt_arith::{BitsRow, Grid};
use binary_jolt_transcript::event::{Encoding, Message, Numbered};
use binary_jolt_transcript::sumcheck::BinaryDegreeSchedule;
use jolt_field::{One, Zero, F128};
use jolt_sumcheck::DegreeSchedule;
use jolt_transcript::FieldTranscript;
use jolt_verifier::VerifierError;

type Read<T> = Result<T, BinaryJoltVerifierError>;

pub const STAGE: &str = "memory.lookup";
pub const DEGREE: usize = 2;

/// The most bytes that a zero-knowledge row's endpoint vector, lookup, stall,
/// cut and records hosts send, with every nonce and a committed program's `H(r)`.
pub fn wire_allowance<S: BitsCommitmentScheme>(checked: &CheckedInputs<'_, S>) -> Read<Option<usize>> {
    let vector = endpoint_width(checked)?.checked_mul(16);
    let rounds = checked.bytecode_view()?.log_K().checked_mul(16 * DEGREE + 8);
    let cut = cut::host(checked).map_or(0, cut::wire_allowance);
    let records = records::wire_allowance(checked.log_T(), &records::classes(checked)?);
    let cycles = records.and_then(|r| r.checked_add(stall::wire_allowance(checked.trace_exponent()) + cut));
    let lookup = vector.zip(rounds).and_then(|(v, r)| v.checked_add(r)?.checked_add(16));
    Ok(lookup.zip(cycles).and_then(|(lookup, cycles)| lookup.checked_add(cycles)))
}

/// The lookup tables of `checked`, with `H` from the public rows or else from
/// `rows`, and whether the program is committed.
pub fn tables<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    rows: Option<&[BitsRow]>,
) -> Read<(HaltTables, bool)> {
    let view = checked.bytecode_view()?;
    let grid = Grid::for_configuration(view.pc_base(), view.extent(), view.configuration());
    let claim = (view.configuration(), checked.statement().device.panic);
    let tables = HaltTables::new(&grid, view.log_K(), claim, view.rows().or(rows));
    Ok((tables.map_err(failure)?, view.rows().is_none()))
}

fn failure(reason: impl ToString) -> BinaryJoltVerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: STAGE.to_owned(),
        reason: reason.to_string(),
    }
    .into()
}

/// Draws `λ, μ, ν` in that order.
pub fn draw(transcript: &mut impl FieldTranscript<F128>) -> Read<[F128; 3]> {
    let mut draw = || transcript.challenge();
    Ok([draw()?, draw()?, draw()?])
}

/// Runs the lookup on `endpoint`, which only a zero-knowledge row has.
pub(crate) fn verify_stream<'a, S: BitsCommitmentScheme, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    endpoint: Option<HaltEndpoint<D::Value>>,
    channel: &mut Channel<'a, impl Source<'a>, impl FieldTranscript<F128>>,
    domain: &mut D,
) -> Read<()> {
    let Some(HaltEndpoint { f, h, .. }) = endpoint else {
        return Ok(());
    };
    let (tables, _) = tables(checked, None)?;
    let coefficients = draw(&mut channel.transcript)?;
    let target = endpoint_target(domain, &f, coefficients);
    let schedule = DegreeSchedule::binary_uniform(h.len(), DEGREE);
    let (r, claim) = channel.reduce_framed_in(STAGE, Some(0), &schedule, target, domain)?;
    let (public, halt) = tables.at(&r).map_err(failure)?;
    let halt = if let Some(halt) = halt {
        Factor::Public(halt)
    } else {
        let geometry = checked.static_geometry().ok_or_else(|| failure("no static table"))?;
        let [sent] = channel.stream.values()?;
        absorb_send(&mut channel.transcript, &[sent]);
        domain.receive(&Numbered::new(STAGE).next(Message::Output, Encoding::Vector, 1));
        let halt = domain.private(sent)?;
        let panic = checked.statement().device.panic;
        let weights = HaltSuccessor::weights(checked.bytecode_view()?.configuration(), panic);
        let start = geometry.face_offset(Face::Bytecode);
        let row_point = r.clone();
        let read = TraceRead::Face { start, row_point, weights };
        domain.oblige_trace(|_| (halt.clone(), read));
        Factor::Private(halt)
    };
    check(domain, (&h, &r), coefficients, (public, halt), &claim)
}

/// Checks `claim = E(h,r) [λV(r) + μW(r) + νH(r)]`. The factors of `E` fold
/// from the left in increasing bit order, and a private `H(r)` makes the
/// bracket the last factor.
fn check<D: StageDomain>(
    domain: &mut D,
    (h, r): (&[D::Value], &[F128]),
    [lambda, mu, nu]: [F128; 3],
    ([v, w], halt): ([F128; 2], Factor<D::Value>),
    claim: &D::Value,
) -> Read<()> {
    let mut factors: Vec<_> = (h.iter().zip(r))
        .map(|(h, r)| domain.add(h, &domain.constant(*r + F128::one())))
        .collect();
    let public = lambda * v + mu * w;
    let weight = match halt {
        Factor::Public(halt) => public + nu * halt,
        Factor::Private(halt) => {
            factors.push(domain.add_scaled(&domain.constant(public), &halt, nu));
            F128::one()
        }
    };
    let mut sum = Sum::new(domain.constant(F128::zero()));
    sum.add_chain(domain, factors.into_iter(), weight)?;
    (sum.check(domain, claim))
        .map_err(|error| D::error(error, || failure("the lookup's final claim disagrees")))
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures fail by assertion")]
mod tests {
    use super::*;
    use crate::points::eq_index;
    use crate::stages::counted::Counted;

    // keep: (c) the final check folds `n − 2` intermediate products and one pair with a
    // public bracket (none and an affine check at `n = 1`) and `n − 1` and one pair with a
    // private one, and accepts exactly `eq(h,r)` times the bracket
    #[test]
    fn the_final_check_counts_its_products_and_accepts_the_reduced_claim() {
        let [lambda, mu, nu, v, w, halt] = [3, 5, 7, 2, 13, 11].map(F128::from_raw);
        let bracket = lambda * v + mu * w + nu * halt;
        for n in 1..5 {
            let r: Vec<_> = (9..).take(n).map(F128::from_raw).collect();
            let h: Vec<_> = (0..n)
                .map(|l| F128::from_raw(u128::from(l % 2 == 1)))
                .collect();
            let claim = eq_index(&r, 0b1010 & ((1 << n) - 1)).unwrap() * bracket;
            for (private, counts) in [
                (false, (n.saturating_sub(2), usize::from(n > 1))),
                (true, (n - 1, 1)),
            ] {
                let run = |claim: F128| {
                    let factor = if private {
                        Factor::Private(halt)
                    } else {
                        Factor::Public(halt)
                    };
                    let mut domain = Counted::default();
                    let result = check(
                        &mut domain,
                        (&h, &r),
                        [lambda, mu, nu],
                        ([v, w], factor),
                        &claim,
                    );
                    (result.is_ok(), (domain.0, domain.1))
                };
                assert_eq!(run(claim), (true, counts), "{n} {private}");
                assert!(!run(claim + F128::one()).0);
            }
        }
    }
}
