//! The prover of a zero-knowledge First or Middle chunk's cut host, after the
//! stall host.

use super::stall::{prove_host, term};
use crate::bitz::front::shape;
use crate::error::BinaryJoltProverError;
use binary_jolt_arith::{BitsRow, Layout, TraceExponent};
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::continuation::Continuation;
use binary_jolt_verifier::stages::memory::cut::exit_event;
pub(super) use binary_jolt_verifier::stages::memory::cut::host;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_field::F128;

/// The cut columns and increment words of the one-sheet trace `rows` of a row
/// that runs the host at `log_T`.
pub(super) fn columns<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    log_T: TraceExponent,
    layout: &Layout,
    rows: &[BitsRow],
) -> Result<[Vec<F128>; 3], BinaryJoltProverError> {
    let t_c = checked.continuation().and_then(Continuation::t_c);
    let t_c = t_c
        .filter(|_| rows.len() == log_T.cycles())
        .ok_or_else(shape)?;
    let inc = rows
        .iter()
        .map(|row| F128::from_raw(u128::from(layout.inc(row))));
    Ok(build(t_c, inc.collect()))
}

/// `d_j = [j ≥ t_c]` and `e_j = [j = t_c − 1]` beside the increment words `inc`.
fn build(t_c: u64, inc: Vec<F128>) -> [Vec<F128>; 3] {
    let bit = |on: bool| F128::from_raw(u128::from(on));
    let cycles = 0..inc.len() as u64;
    let d = cycles.clone().map(|j| bit(j >= t_c)).collect();
    let e = cycles.map(|j| bit(j + 1 == t_c)).collect();
    [d, e, inc]
}

/// Sends `log_T` rounds of `eq(τ,·)` times the combined cut checks, then the
/// exit `d(ρ), d⁺(ρ), e(ρ), Inc(ρ)`.
pub(super) fn prove(
    log_T: TraceExponent,
    [d, e, inc]: [Vec<F128>; 3],
    at: (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    let next = d
        .iter()
        .skip(1)
        .copied()
        .chain([F128::from_raw(1)])
        .collect();
    let first = (0..d.len())
        .map(|j| F128::from_raw(u128::from(j == 0)))
        .collect();
    let terms = |[c0, c1, c2, c3, c4, c5]: [F128; 6]| {
        vec![
            term(c0 + c2, &[0, 1]),
            term(c0, &[0, 1, 1]),
            term(c1, &[0, 5, 1]),
            term(c2 + c4, &[0, 1, 2]),
            term(c5, &[0, 1, 4]),
            term(c3 + c4, &[0, 3]),
            term(c3, &[0, 3, 3]),
            term(c4, &[0, 2]),
        ]
    };
    let tables = vec![d, next, e, inc, first];
    prove_host((exit_event(), log_T), tables, terms, at, sends)
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(clippy::unwrap_used, reason = "a panic is how a test fails")]
mod tests {
    use super::*;
    use binary_jolt_transcript::event::ClearSends;
    use binary_jolt_verifier::error::BinaryJoltVerifierError;
    use binary_jolt_verifier::proof::stream::{ProofChannel, Stream};
    use binary_jolt_verifier::stages::memory::cut::{verify_stream, STAGE};
    use binary_jolt_verifier::transcript::recorded_fixture;
    use jolt_transcript::ClearDomain;
    use jolt_verifier::VerifierError;

    // keep: (e) the verifier accepts a short cut and a full chunk at T = 8 and rejects
    // columns that break each check: a non-Boolean `d` and `e` that meet the edge
    // equation, a cut at row 0, a gap in the suffix, a misplaced edge and an increment
    // on the suffix
    #[test]
    fn the_cut_host_accepts_a_cut_and_rejects_each_broken_check() {
        let log_T = TraceExponent::literal::<3>();
        let run = |columns| {
            let (mut prover, mut wire) = (recorded_fixture(b"cut"), Wire::default());
            prove(log_T, columns, (&mut prover, &mut wire), &mut ClearSends).unwrap();
            let bytes = wire.into_bytes();
            let mut channel = ProofChannel {
                stream: Stream::new(&bytes, 0),
                transcript: recorded_fixture(b"cut"),
            };
            verify_stream(Some(log_T), &mut channel, &mut ClearDomain)?;
            channel.stream.finish().unwrap();
            assert_eq!(channel.transcript.events(), prover.events());
            Ok::<_, BinaryJoltVerifierError>(bytes.len())
        };
        let lane = |lane: [u128; 8]| lane.map(F128::from_raw).to_vec();
        let inc = [5, 6, 7, 8, 9, 0, 0, 0];
        let sizes = [(5, inc), (8, [3; 8])].map(|(t_c, inc)| run(build(t_c, lane(inc))).unwrap());
        assert_eq!(sizes, [8 + 3 * (3 * 16 + 8) + 4 * 16; 2]);
        let cut = [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0]];
        let broken = [
            [[0, 0, 0, 0, 0, 2, 1, 1], [0, 0, 0, 0, 2, 3, 0, 0], inc],
            [[1; 8], [0; 8], [0; 8]],
            [[0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0, 1, 0], inc],
            [cut[0], [0, 0, 0, 1, 0, 0, 0, 0], inc],
            [cut[0], cut[1], [5, 6, 7, 8, 9, 0, 4, 0]],
        ];
        for columns in broken {
            assert!(matches!(
                run(columns.map(lane)),
                Err(BinaryJoltVerifierError::Verifier(VerifierError::StageClaimSumcheckFailed {
                    stage, reason
                })) if stage == STAGE && reason == "the cut host's final claim disagrees"
            ));
        }
    }
}
