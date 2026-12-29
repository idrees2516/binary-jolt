//! Folded WHIR arena planning and device parity tests.
#![expect(
    clippy::unwrap_used,
    reason = "fixtures use admitted shapes and checked proofs"
)]

#[cfg(feature = "cuda")]
use std::sync::Arc;

#[cfg(feature = "cuda")]
use binary_jolt_pcs::backend::{CheckedCommitShape, PcsExecutionError};
#[cfg(feature = "cuda")]
use binary_jolt_pcs::commit::commit_with_plan;
#[cfg(feature = "cuda")]
use binary_jolt_pcs::open::{open, open_stream};
#[cfg(feature = "cuda")]
use binary_jolt_pcs::opening_search::GrindSite;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry, BitsOpening};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::grinding::GrindBits;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::hash_suite::HashSuite;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::transcript::{recorded_fixture, PreparedTranscript};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::error::WhirPhase;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::params::{ParameterSet, Schedule, TraceOpening};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::wire::{WhirCommitment, WhirOpeningProof};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::WhirBits;
#[cfg(feature = "cuda")]
use jolt_field::F128;

use super::grind::grind_reply;
#[cfg(feature = "cuda")]
use super::{
    commit_claimed_with, grind_on, stage_rows, ClaimedRows, FoldedWhirOracle, Stream,
    WhirWorkspace, LANES,
};
use super::{FoldedWhirError, Span, WhirArena};
use crate::device::{fits, Shape};
#[cfg(feature = "cuda")]
use crate::device::{Device, GpuError, OpError, ProofContext};

mod auxiliary;
mod join;
mod levels;

#[cfg(feature = "cuda")]
fn commit_shape(log_rows: usize, suite: HashSuite) -> CheckedCommitShape {
    let geometry = BitsGeometry { log_rows };
    CheckedCommitShape::trace(geometry, ParameterSet::default(), TraceOpening::Public)
        .unwrap()
        .with_hash_suite(suite)
}

/// Rows from a fixed splitmix sequence.
#[cfg(feature = "cuda")]
fn rows(log_rows: usize) -> Arc<[[u64; 4]]> {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64 ^ log_rows as u64;
    let mut next = || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb) ^ (z >> 31)
    };
    (0..1 << log_rows)
        .map(|_| [next(), next(), next(), next()])
        .collect()
}

/// Column `k` at `point`: the eq-weighted sum of bit `k` of every row.
#[cfg(feature = "cuda")]
fn columns(rows: &[[u64; 4]], point: &[F128]) -> Vec<F128> {
    let mut columns = vec![F128::from_raw(0); 256];
    for (r, row) in rows.iter().enumerate() {
        let eq = point
            .iter()
            .enumerate()
            .fold(F128::from_raw(1), |eq, (i, &p)| {
                eq * if r >> i & 1 == 1 {
                    p
                } else {
                    p + F128::from_raw(1)
                }
            });
        for (bit, column) in columns.iter_mut().enumerate() {
            if row[bit / 64] >> (bit % 64) & 1 == 1 {
                *column += eq;
            }
        }
    }
    columns
}

/// One opening of fixed rows, with the CPU prover's commitment and proof bytes.
#[cfg(feature = "cuda")]
struct Case {
    suite: HashSuite,
    geometry: BitsGeometry,
    rows: Arc<[[u64; 4]]>,
    row_point: Vec<F128>,
    column_point: [F128; 8],
    columns: Vec<F128>,
    commitment: WhirCommitment,
    proof: Vec<u8>,
}

#[cfg(feature = "cuda")]
impl Case {
    fn with_suite(log_rows: usize, suite: HashSuite) -> Self {
        use binary_jolt_transcript::schedule::Output as WireOutput;

        let rows = rows(log_rows);
        let row_point: Vec<F128> = (0..log_rows as u128)
            .map(|i| F128::from_raw(0x1234 + i))
            .collect();
        let columns = columns(&rows, &row_point);
        let (geometry, column_point) = (BitsGeometry { log_rows }, [F128::from_raw(0x5678); 8]);
        let mut cpu = recorded_fixture(b"folded-whir");
        let plan = commit_shape(log_rows, suite).plan().clone();
        let (commitment, state) = commit_with_plan(plan, &rows, &mut cpu).unwrap();
        let opening = BitsOpening {
            geometry,
            row_point: &row_point,
            column_point: &column_point,
            columns: &columns,
        };
        let mut wire = WireOutput::default();
        open_stream(state, &opening, &mut cpu, &mut wire).unwrap();
        Self {
            suite,
            geometry,
            rows,
            row_point,
            column_point,
            columns,
            commitment,
            proof: wire.into_bytes(),
        }
    }

    fn opening(&self) -> BitsOpening<'_> {
        BitsOpening {
            geometry: self.geometry,
            row_point: &self.row_point,
            column_point: &self.column_point,
            columns: &self.columns,
        }
    }

    /// Opens a folded commit, compares the CPU bytes and verifies the proof.
    fn check<T: PreparedTranscript>(
        &self,
        commitment: &WhirCommitment,
        oracle: FoldedWhirOracle,
        transcript: &mut T,
    ) {
        use binary_jolt_transcript::schedule::Output as WireOutput;
        use binary_jolt_verifier::proof::stream::Stream;
        use binary_jolt_verifier::whir::merkle::MerkleScratch;

        assert_eq!(*commitment, self.commitment);
        let mut wire = WireOutput::default();
        oracle
            .open_stream(&self.opening(), transcript, &mut wire)
            .unwrap();
        let bytes = wire.into_bytes();
        assert_eq!(bytes, self.proof, "{:?}", self.geometry);
        let mut verifier = recorded_fixture(b"folded-whir");
        let public = TraceOpening::Public;
        let verified = WhirBits::verify_commit(
            &(),
            self.suite,
            self.geometry,
            public,
            commitment,
            &mut verifier,
        )
        .unwrap();
        let mut stream = Stream::new(&bytes, 0);
        WhirBits::verify_opening_stream(
            verified,
            &self.opening(),
            &mut stream,
            &mut verifier,
            &mut MerkleScratch::default(),
        )
        .unwrap();
        stream.finish().unwrap();
    }
}

// keep: (e) a grind reply that skips a nonce below its hit, overruns its claims or misses without checking the range is refused
#[test]
fn inconsistent_grind_replies_are_refused() {
    let (end, blocks) = (1 << 11, 8);
    assert_eq!(grind_reply(end, blocks, [41, 40, 41]), Ok(Some(40)));
    assert_eq!(grind_reply(end, blocks, [end, end, end]), Ok(None));
    let exhausted_cursor = end + 8 * 8 * 256;
    assert_eq!(
        grind_reply(end, blocks, [exhausted_cursor, end, end]),
        Ok(None)
    );
    for reply in [
        [41, 40, 40],
        [39, 40, 41],
        [end, end, end - 1],
        [end, end + 1, end],
        [exhausted_cursor + 1, 40, 41],
        [41, 40, end + 1],
    ] {
        assert_eq!(
            grind_reply(end, blocks, reply),
            Err(FoldedWhirError::GrindReply),
            "{reply:?}"
        );
    }
}

// keep: (d) the device must return the CPU's first hit even when warps race across claims
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: requires CUDA"]
fn device_opening_grind_returns_least_nonce() {
    let commit = commit_shape(7, HashSuite::Sha3_256);
    let mut shape = Shape::new(7, 1, Vec::new());
    shape.commit(&commit).unwrap();
    let device = Device::new(0, &shape).unwrap();
    let arena = WhirArena::new(device.plan(), &commit).unwrap();
    let stream = Stream::Arena(device.begin().unwrap());
    let snapshot = recorded_fixture(b"opening-grind").prepare_pow().unwrap();
    for bits in [8, 9, 11, 12, 13, 14, 15, 20] {
        let site = GrindSite {
            phase: WhirPhase::Positions,
            level: 0,
            round: 0,
            bits: GrindBits::new(bits).unwrap(),
        };
        let expected = snapshot.search(bits).unwrap();
        let actual = grind_on(&stream, &arena, site, &snapshot).unwrap();
        assert_eq!(actual.map(u64::from), expected, "{bits} bits");
    }
}

// keep: (a) on a device, the folded commit and the opening with its device level-0 fold match the CPU prover byte for byte under both hash suites
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_folded_commit_opens_like_cpu() {
    use crate::native_suite::extent;
    for &(log_t, sheets, log_rows) in &[(10, 4, 12), (11, 4, 13), (14, 4, 16)][extent(0, 2)..] {
        device_trace_open_matches_cpu(log_t, sheets, log_rows);
    }
}

#[cfg(feature = "cuda")]
fn assert_trace_refusals(
    ctx: &ProofContext,
    shape: &CheckedCommitShape,
    log_t: u32,
    sheets: u32,
    log_rows: usize,
    suite: HashSuite,
) {
    let row_count = 1 << log_rows;
    let claimed = |ws: &Arc<WhirWorkspace>| matches!(ws.claim(), Err(FoldedWhirError::Claimed));

    // Mismatched plan: wrong row region on ctx and missing codeword on a bare plan.
    let bigger = commit_shape(log_rows + 1, suite);
    let mut transcript = recorded_fixture(b"folded-whir");
    let staged = ClaimedRows::claim(ctx.whir_workspace(), row_count * 2).unwrap();
    assert!(matches!(
        commit_claimed_with(ctx, staged, bigger, &mut transcript, None),
        Err(PcsExecutionError::Backend(FoldedWhirError::Region {
            name: "committed rows",
            ..
        }))
    ));
    assert!(!claimed(ctx.whir_workspace()));
    let bare = fits(&Shape::new(log_t, sheets, Vec::new())).unwrap();
    assert!(matches!(
        WhirArena::new(&bare, shape),
        Err(FoldedWhirError::Region {
            name: "WHIR commit codeword",
            ..
        })
    ));

    // Foreign claimed rows are refused with Binding and release their claim.
    let foreign = Arc::<WhirWorkspace>::default();
    let foreign_claimed = ClaimedRows::claim(&foreign, row_count).unwrap();
    assert!(claimed(&foreign));
    assert!(matches!(
        commit_claimed_with(ctx, foreign_claimed, shape.clone(), &mut transcript, None),
        Err(PcsExecutionError::Backend(FoldedWhirError::Binding))
    ));
    assert!(!claimed(&foreign));

    // Wrong row count is refused with Rows and releases the claim.
    let short_claimed = ClaimedRows::claim(ctx.whir_workspace(), row_count / 2).unwrap();
    assert!(matches!(
        commit_claimed_with(ctx, short_claimed, shape.clone(), &mut transcript, None),
        Err(PcsExecutionError::Backend(FoldedWhirError::Rows {
            rows,
            expected
        })) if rows == row_count / 2 && expected == row_count
    ));
    assert!(!claimed(ctx.whir_workspace()));
}

#[cfg(feature = "cuda")]
fn device_trace_open_matches_cpu(log_t: u32, sheets: u32, log_rows: usize) {
    use crate::native_suite::extent;

    for &suite in &[HashSuite::Sha3_256, HashSuite::Keccak256][..extent(2, 1)] {
        let commit_shape = commit_shape(log_rows, suite);
        let mut shape = Shape::new(log_t, sheets, Vec::new());
        shape.commit(&commit_shape).unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let arena = WhirArena::new(device.plan(), &commit_shape).unwrap();
        assert_trace_refusals(&ctx, &commit_shape, log_t, sheets, log_rows, suite);
        let case = Case::with_suite(log_rows, suite);
        let staged = stage_rows(
            &ctx,
            arena.rows.offset,
            case.rows.len(),
            case.rows.as_flattened(),
        )
        .unwrap();
        let mut transcript = recorded_fixture(b"folded-whir");
        let (commitment, oracle) = commit_claimed_with(
            &ctx,
            staged,
            commit_shape,
            transcript.integer_prover_transcript(),
            None,
        )
        .unwrap();
        // Workspace stays claimed while the trace oracle lives, and reclaims after drop.
        assert!(oracle.belongs_to(ctx.whir_workspace()));
        assert!(matches!(
            ClaimedRows::claim(ctx.whir_workspace(), case.rows.len()),
            Err(FoldedWhirError::Claimed)
        ));
        case.check(&commitment, oracle, transcript.integer_prover_transcript());
        let reclaimed = ClaimedRows::claim(ctx.whir_workspace(), case.rows.len()).unwrap();
        assert!(reclaimed.belongs_to(ctx.whir_workspace()));
        drop(reclaimed);
        drop(ctx.whir_workspace().claim().unwrap());
    }
}
