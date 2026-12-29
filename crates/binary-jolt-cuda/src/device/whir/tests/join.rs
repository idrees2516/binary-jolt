//! Committed join planning and device parity tests against the CPU prover.

#[cfg(feature = "cuda")]
use std::sync::Arc;

use binary_jolt_arith::{Addon, Configuration};
use binary_jolt_pcs::backend::CheckedCommitShape;
#[cfg(feature = "cuda")]
use binary_jolt_pcs::backend::PcsExecutionError;
#[cfg(feature = "cuda")]
use binary_jolt_pcs::commit::{commit_static, commit_with_parameters, StaticProverState};
use binary_jolt_pcs::levels::JoinedLevels;
#[cfg(feature = "cuda")]
use binary_jolt_pcs::open::{
    open_committed_backend_oracle_with_selection, open_committed_with_selection,
};
#[cfg(feature = "cuda")]
use binary_jolt_transcript::{LaneInspection, ScriptedLaneInspection};
use binary_jolt_verifier::commitment::{BitsGeometry, StaticGeometry};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::commitment::{BitsOpening, FaceClaim, StaticOpening};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::transcript::{recorded_fixture, PreparedTranscript};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::whir::join::CommittedOpeningProof;
use binary_jolt_verifier::whir::join_schedule::Selection;
use binary_jolt_verifier::whir::params::{ParameterSet, Schedule, TraceOpening};
#[cfg(feature = "cuda")]
use jolt_field::F128;

use super::super::levels::KeptLevels;
use super::super::WhirArena;
#[cfg(feature = "cuda")]
use super::super::{FoldedWhirError, FoldedWhirOracle};
#[cfg(feature = "cuda")]
use super::rows;
use crate::device::{fits, Shape};

#[cfg(feature = "cuda")]
fn values(seed: u128, len: usize) -> Vec<F128> {
    (0..len as u128)
        .map(|i| F128::from_raw((seed + i).rotate_left(43) ^ 0x5bd1_e995))
        .collect()
}

/// A committed trace with a static table and claims on both, under the
/// forced join of `(log_rows, bytecode_log)`.
#[cfg(feature = "cuda")]
struct JoinCase {
    geometry: BitsGeometry,
    statics: StaticGeometry,
    selection: Selection,
    rows: Arc<[[u64; 4]]>,
    static_state: StaticProverState,
    points: [Vec<F128>; 6],
}

#[cfg(feature = "cuda")]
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

// keep: (a) the Ethereum-geometry T26 committed trace keeps its production join in the WHIR open region's fold part
#[test]
fn production_join_at_t26_plans_in_the_fold_part() {
    let configuration = Configuration::RV64I.with(Addon::M);
    let statics = StaticGeometry::configured(configuration, 19, 22).unwrap();
    let geometry = BitsGeometry { log_rows: 26 };
    let parameters = ParameterSet::default();
    let Selection::Join(join) = Selection::new(geometry, statics, parameters).unwrap() else {
        unreachable!("eth T26 selects the join")
    };
    let commit =
        CheckedCommitShape::trace(geometry, parameters, TraceOpening::Committed { statics })
            .unwrap();
    let mut shape = Shape::new(26, 1, Vec::new());
    shape.commit(&commit).unwrap();
    let plan = fits(&shape).unwrap();
    let arena = WhirArena::new(&plan, &commit).unwrap();
    let static_schedule = Schedule::static_opening(statics).unwrap();
    let static_entrance = &static_schedule.levels()[join.static_count - 1];
    let levels = JoinedLevels::new(
        &join.trace,
        join.trace_count - 1,
        join.query_count,
        static_entrance,
        &join.tail,
    )
    .unwrap()
    .unwrap();
    let kept = KeptLevels::plan_join(&arena, &levels).unwrap();
    assert!(kept.induces_static_join());
}

// keep: (a) on a device, a forced join kept in the fold part opens byte for byte like the CPU prover
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_kept_join_opens_like_cpu() {
    device_join_case(16, 15);
}

// keep: (c) compact scalar and multi-level static prefixes authenticate from independent query queues.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite"]
fn device_resident_static_prefixes() {
    device_join_case(16, 14);
    device_join_case(12, 1);
}

#[cfg(feature = "cuda")]
fn device_join_case(log_rows: usize, bytecode_log: usize) {
    use super::super::{commit_claimed_with, stage_rows};
    use crate::device::{Device, DeviceTelemetry};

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
    let before = DeviceTelemetry::now();
    let proof = case
        .open(oracle, transcript.integer_prover_transcript())
        .unwrap();
    let delta = DeviceTelemetry::now().since(before);
    assert_eq!(delta.whir_query_waits, 1);
    assert!(delta.whir_scalar_windows > 0);
    assert_eq!(proof, expected, "t{log_rows}");
    assert_eq!(transcript.state(), state, "t{log_rows}");
}
