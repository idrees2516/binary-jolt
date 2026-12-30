//! Committed join device parity tests against the CPU prover.

use std::sync::Arc;

use binary_jolt_pcs::backend::{CheckedCommitShape, PcsExecutionError};
use binary_jolt_pcs::commit::{commit_static, commit_with_parameters, StaticProverState};
use binary_jolt_pcs::open::{
    open_committed_backend_oracle_with_selection, open_committed_with_selection,
};
use binary_jolt_transcript::{LaneInspection, ScriptedLaneInspection};
use binary_jolt_verifier::commitment::{
    BitsGeometry, BitsOpening, FaceClaim, StaticGeometry, StaticOpening,
};
use binary_jolt_verifier::transcript::{recorded_fixture, PreparedTranscript};
use binary_jolt_verifier::whir::join::CommittedOpeningProof;
use binary_jolt_verifier::whir::join_schedule::Selection;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use jolt_field::F128;

use super::super::{commit_claimed_with, stage_rows, FoldedWhirError, FoldedWhirOracle, WhirArena};
use super::rows;
use crate::device::{Device, Shape};

fn values(seed: u128, len: usize) -> Vec<F128> {
    (0..len as u128)
        .map(|i| F128::from_raw((seed + i).rotate_left(43) ^ 0x5bd1_e995))
        .collect()
}

/// A committed trace with a static table and claims on both, under the
/// forced join of `(log_rows, bytecode_log)`.
struct JoinCase {
    geometry: BitsGeometry,
    statics: StaticGeometry,
    selection: Selection,
    rows: Arc<[[u64; 4]]>,
    static_state: StaticProverState,
    points: [Vec<F128>; 6],
}

impl JoinCase {
    fn new(log_rows: usize, bytecode_log: usize) -> Self {
        let geometry = BitsGeometry { log_rows };
        let statics = StaticGeometry::new(bytecode_log, 2).unwrap();
        let join = Selection::force_join(geometry, statics, ParameterSet::default())
            .unwrap()
            .unwrap();
        let static_rows = Arc::new(rows(statics.log_rows()).to_vec());
        let (_, static_state) = commit_static(
            statics,
            &static_rows,
            &mut recorded_fixture(b"committed-static"),
        )
        .unwrap();
        Self {
            geometry,
            statics,
            selection: Selection::Join(join),
            rows: rows(log_rows),
            static_state,
            points: [
                values(1, log_rows),
                values(2, 8),
                values(3, 256),
                values(4, bytecode_log),
                values(5, 8),
                values(6, 256),
            ],
        }
    }

    fn commit(&self) -> CheckedCommitShape {
        CheckedCommitShape::trace(
            self.geometry,
            ParameterSet::default(),
            TraceOpening::new(Some(self.statics)),
        )
        .unwrap()
    }

    fn opening(&self) -> (BitsOpening<'_>, StaticOpening<'_>) {
        let [row, column, columns, bytecode_row, face_column, face_columns] = &self.points;
        let face = |row_point| FaceClaim {
            row_point,
            column_point: face_column,
            columns: face_columns,
        };
        (
            BitsOpening {
                geometry: self.geometry,
                row_point: row,
                column_point: column,
                columns,
            },
            StaticOpening {
                geometry: self.statics,
                bytecode: face(bytecode_row),
                image: Some(face(&[])),
            },
        )
    }

    /// The CPU prover's proof and transcript state.
    fn expected(&self) -> (CommittedOpeningProof, LaneInspection) {
        let mut transcript = recorded_fixture(b"committed-trace");
        let (_, state) = commit_with_parameters(
            self.geometry,
            ParameterSet::default(),
            TraceOpening::new(Some(self.statics)),
            &self.rows,
            &mut transcript,
        )
        .unwrap();
        let (trace, statics) = self.opening();
        let proof = open_committed_with_selection(
            state,
            &self.static_state,
            &trace,
            &statics,
            self.selection.clone(),
            &mut transcript,
        )
        .unwrap();
        (proof, transcript.state())
    }

    fn open<T: PreparedTranscript>(
        &self,
        oracle: FoldedWhirOracle,
        transcript: &mut T,
    ) -> Result<CommittedOpeningProof, PcsExecutionError<FoldedWhirError>> {
        let (trace, statics) = self.opening();
        let FoldedWhirOracle { state, claim, .. } = oracle;
        let proof = open_committed_backend_oracle_with_selection(
            state,
            &self.static_state,
            &trace,
            &statics,
            self.selection.clone(),
            transcript,
        );
        drop(claim);
        proof
    }
}

// keep: (a) on a device, forced joins and compact scalar/multi-level static prefixes match CPU proof bytes and transcript state
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_kept_join_opens_like_cpu() {
    for (log_rows, bytecode_log) in [(16, 15), (16, 14), (12, 1)] {
        let (log_t, sheets) = (log_rows as u32 - 2, 4);
        let case = JoinCase::new(log_rows, bytecode_log);
        let (expected, state) = case.expected();
        let commit_shape = case.commit();
        let mut shape = Shape::new(log_t, sheets, Vec::new());
        shape.commit(&commit_shape).unwrap();
        let device = Device::new(0, &shape).unwrap();
        let ctx = device.begin().unwrap();
        let arena = WhirArena::new(device.plan(), &commit_shape).unwrap();
        let staged = stage_rows(
            &ctx,
            arena.rows.offset,
            case.rows.len(),
            case.rows.as_flattened(),
        )
        .unwrap();
        let mut transcript = recorded_fixture(b"committed-trace");
        let (_, oracle) = commit_claimed_with(
            &ctx,
            staged,
            commit_shape,
            transcript.integer_prover_transcript(),
            None,
        )
        .unwrap();
        let proof = case
            .open(oracle, transcript.integer_prover_transcript())
            .unwrap();
        assert_eq!(proof, expected, "t{log_rows}");
        assert_eq!(transcript.state(), state, "t{log_rows}");
    }
}
