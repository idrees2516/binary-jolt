//! Kept-level WHIR arena planning and device opening tests.

use std::sync::Arc;

use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_pcs::levels::JoinedLevels;
use binary_jolt_pcs::query::LevelZeroQueryCapacity;
use binary_jolt_verifier::commitment::{BitsGeometry, StaticGeometry};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::hash_suite::HashSuite;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::transcript::recorded_fixture;
use binary_jolt_verifier::whir::join_schedule::Selection;
use binary_jolt_verifier::whir::params::{Level, ParameterSet, Schedule, TraceOpening};

use super::super::levels::KeptLevels;
use super::super::WhirArena;
#[cfg(feature = "cuda")]
use super::Case;
use crate::device::plan::WhirReadbackOracle;
use crate::device::{fits, ArenaPlan, Refusal, Shape};

fn check_replies(
    plan: &ArenaPlan,
    arena: &WhirArena,
    levels: &[Level],
    entrance: Option<usize>,
    tail: &[Level],
) {
    let mut reserved = 0;
    for (index, level) in levels.iter().chain(tail).enumerate() {
        let capacity = match entrance.filter(|_| index + 1 == levels.len()) {
            Some(queries) => LevelZeroQueryCapacity::selected(level, queries).unwrap(),
            None => LevelZeroQueryCapacity::new(level).unwrap(),
        };
        reserved += capacity.output_bytes().unwrap();
        assert!(arena.open_indices.bytes >= capacity.index_bytes().unwrap());
        assert!(arena.open_digests.bytes >= capacity.siblings() as u64 * 32);
        assert!(arena.groups.bytes >= (capacity.queries() * level.leaf_bytes) as u64);
    }
    let slot = arena.readback_oracle.unwrap();
    assert!(matches!(
        slot,
        WhirReadbackOracle::Trace | WhirReadbackOracle::Static
    ));
    assert!(plan.whir_readback_range(slot).len() as u64 >= reserved);
}

fn check_placement(
    geometry: BitsGeometry,
    statics: StaticGeometry,
    parameters: ParameterSet,
) -> Result<u64, Refusal> {
    let commit =
        CheckedCommitShape::trace(geometry, parameters, TraceOpening::Committed { statics })
            .unwrap();
    let mut shape = Shape::new(geometry.log_rows as u32, 1, Vec::new());
    shape.commit(&commit)?;
    let plan = fits(&shape)?;
    let arena = WhirArena::new(&plan, &commit).unwrap();
    let other = &arena.static_layout.as_ref().unwrap().arena;
    assert!(plan
        .whir_openings
        .iter()
        .any(|p| Arc::ptr_eq(p, &arena.opening)));
    let schedule = Schedule::static_opening(statics).unwrap();
    match Selection::new(geometry, statics, parameters).unwrap() {
        Selection::TwoRecursions => {
            let trace = commit.plan().schedule();
            let _ = KeptLevels::plan(&arena, trace).unwrap();
            let _ = KeptLevels::plan(other, &schedule).unwrap();
            check_replies(&plan, &arena, trace.levels(), None, &[]);
            check_replies(&plan, other, schedule.levels(), None, &[]);
        }
        Selection::Join(join) => {
            let trace = &join.trace.levels()[..join.trace_count];
            let prefix = &schedule.levels()[..join.static_count];
            let request = JoinedLevels::new_resident(
                &join.trace,
                join.trace_count - 1,
                join.query_count,
                prefix.last().unwrap(),
                &join.tail,
            )
            .unwrap()
            .unwrap();
            let _ = KeptLevels::plan_join(&arena, &request).unwrap();
            let _ =
                KeptLevels::plan_prefix(other, &schedule, join.static_count - 1, join.query_count)
                    .unwrap();
            check_replies(
                &plan,
                &arena,
                trace,
                Some(join.query_count),
                join.tail.levels(),
            );
            check_replies(&plan, other, prefix, Some(join.query_count), &[]);
            let first = &join.tail.levels()[0];
            let oracle = (16_u64 << (first.d + first.k)) + ((2_u64 << first.d) - 1) * 32;
            assert!(arena.banks.fold.bytes >= oracle + (32 << (join.m + 1)));
        }
    }
    Ok(arena.banks.fold.bytes)
}

// keep: (c) each admitted production selection fits its chain and all outstanding replies.
#[test]
fn admitted_trace_static_pairs_keep_the_selected_chain() {
    for log_rows in 7..=26 {
        for static_log in 2..=25 {
            let geometry = BitsGeometry { log_rows };
            let statics = StaticGeometry::new(1, static_log + 1).unwrap();
            let placed = check_placement(geometry, statics, ParameterSet::default());
            assert!(
                matches!(placed, Ok(_) | Err(Refusal::Exceeds { .. })),
                "trace {log_rows}, static {static_log}: {placed:?}"
            );
        }
    }
}

// keep: (a) on a device, openings that keep levels 1.. in the fold part match the CPU prover byte for byte under both hash suites, including a four-level schedule whose last level has 16-lane leaves
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_kept_levels_open_like_cpu_large() {
    use super::super::{commit_claimed_with, stage_rows};
    use super::commit_shape;
    use crate::device::{Device, DeviceTelemetry};

    for suite in [HashSuite::Sha3_256, HashSuite::Keccak256] {
        for (log_t, sheets, log_rows, levels) in [
            (14, 4, 16, 2),
            (17, 4, 19, 3),
            (20, 4, 22, 3),
            (22, 4, 24, 4),
        ] {
            let commit_shape = commit_shape(log_rows, suite);
            let mut shape = Shape::new(log_t, sheets, Vec::new());
            shape.commit(&commit_shape).unwrap();
            let device = Device::new(0, &shape).unwrap();
            let ctx = device.begin().unwrap();
            let arena = WhirArena::new(device.plan(), &commit_shape).unwrap();
            let schedule = commit_shape.plan().schedule();
            assert_eq!(schedule.levels().len(), levels, "{log_rows}");
            assert!(KeptLevels::plan(&arena, schedule).is_some(), "{log_rows}");
            let case = Case::with_suite(log_rows, suite);
            use binary_jolt_verifier::transcript::PreparedTranscript;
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
            let before = DeviceTelemetry::now();
            case.check(&commitment, oracle, transcript.integer_prover_transcript());
            let delta = DeviceTelemetry::now().since(before);
            assert_eq!(delta.whir_query_waits, 1);
            assert!(delta.whir_scalar_windows > 0);
        }
    }
}
