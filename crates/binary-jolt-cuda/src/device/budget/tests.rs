#![expect(
    clippy::unwrap_used,
    reason = "fixtures use admitted shapes and known reservations"
)]

use super::admission::RECORD_BYTES;
use super::{fits, Refusal, Shape, DEVICE_BYTES, OPEN};
use crate::device::expand::ExpandCapacity;
use crate::device::plan::{ArenaPlan, Region, SCRATCH_BYTES};
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_arith::{Addon, Configuration, Layout};
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program};
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::commitment::{BitsGeometry, StaticGeometry};
use binary_jolt_verifier::hosting::Hosting;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::statement::FamilyDescriptor;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use binary_jolt_verifier::whir::WhirBits;
use common::jolt_device::{MemoryConfig, MemoryLayout};
use proptest::prelude::*;

fn committed_shape(log_t: u32, sheets: u32, log_rows: u32, set: u8) -> Result<Shape, Refusal> {
    let commit = CheckedCommitShape::trace(
        BitsGeometry {
            log_rows: log_rows as usize,
        },
        ParameterSet::trace(set).unwrap(),
        TraceOpening::Public,
    )
    .unwrap();
    let mut shape = Shape::new(log_t, sheets, vec![22]);
    shape.commit(&commit)?;
    Ok(shape)
}

fn committed(log_t: u32, sheets: u32, log_rows: u32, set: u8) -> Result<ArenaPlan, Refusal> {
    fits(&committed_shape(log_t, sheets, log_rows, set)?)
}

fn region<'a>(plan: &'a ArenaPlan, name: &str) -> &'a Region {
    &plan
        .regions()
        .iter()
        .find(|(region, _)| region.name == name)
        .unwrap()
        .0
}

// keep: (a) the target chunk fits with a single committed row array and compact input slots
#[test]
fn target_shape_fits() {
    let plan = committed(26, 1, 26, 1).unwrap();
    let region = |name| region(&plan, name);
    assert!(plan.bytes() <= DEVICE_BYTES);
    assert_eq!(region("committed rows").bytes, 2 << 30);
    assert_eq!(region("WHIR commit codeword").bytes, 4 << 30);
    assert_eq!(region("WHIR commit codeword").last, OPEN);
    assert_eq!(region("level-0 Merkle tree").bytes, (512 << 20) - 32);
    assert!(plan.upload_bytes() < region("committed rows").bytes as usize);
    for name in ["checkpoint and value tape A", "checkpoint and value tape B"] {
        assert_eq!(region(name).bytes as usize, plan.upload_bytes());
    }
    assert!(matches!(
        fits(&Shape::new(26, 32, vec![22])),
        Err(Refusal::Exceeds { .. })
    ));
    let (mut exact, peak, capacity) = (Shape::new(16, 1, vec![]), DEVICE_BYTES, DEVICE_BYTES);
    let fill = (peak - fits(&exact).unwrap().bytes()) as usize;
    let _ = exact.table::<u8>(fill, 0..=u32::MAX).unwrap();
    assert_eq!(fits(&exact), Err(Refusal::Exceeds { peak, capacity }));
}

// keep: (a) the reference T26 arena accounts for every live continuation and advice lease.
#[test]
fn target_continuation_shape_fits() {
    let mut shape = Shape::new(26, 1, vec![22]);
    let trace = |opening| {
        CheckedCommitShape::trace(
            BitsGeometry { log_rows: 26 },
            ParameterSet::trace(1).unwrap(),
            opening,
        )
        .unwrap()
    };
    shape.commit(&trace(TraceOpening::Public)).unwrap();
    shape.continuation_snapshots(25, 3).unwrap();
    let advice_bytes = 32 << 20;
    let memory = MemoryLayout::new(&MemoryConfig {
        max_input_size: 8,
        max_output_size: 8,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: advice_bytes,
        stack_size: 8,
        heap_size: 8,
        program_size: Some(32),
    });
    shape
        .continuation_advice(AdviceRegion::new(&memory, advice_bytes).unwrap())
        .unwrap();
    let public = fits(&shape).unwrap();
    assert!(public.bytes() <= DEVICE_BYTES);
    shape.tables.assert_disjoint(&public);
    let statics = StaticGeometry::new(2, 18).unwrap();
    shape
        .commit(&trace(TraceOpening::Committed { statics }))
        .unwrap();
    let committed = fits(&shape).unwrap();
    assert!(committed.bytes() <= DEVICE_BYTES);
    shape.tables.assert_disjoint(&committed);
}

// keep: (b) typed batches replace their estimates so the T26 codeword stays live
#[test]
fn declared_batches_replace_estimates_and_retain_t26_codeword() {
    let log_t = 26;
    let mut shape = committed_shape(log_t, 1, log_t, 1).unwrap();
    shape.estimate_integer_records(Some(log_t - 2));
    let undeclared = fits(&shape).unwrap();
    let configuration = Configuration::RV64I.with(Addon::M);
    let program = Program::CountingLoop;
    let (_, preprocessing, witness, _) = program_words_fixture_with_facts::<WhirBits>(
        program,
        8,
        program.words(),
        3,
        ProgramMode::Committed,
        configuration,
    );
    let router_layout = witness.layout();
    let layout = Layout::new_with_configuration(16, 25, 0, configuration).unwrap();
    let counts = MOpcode::ALL.map(|opcode| u64::from(opcode == MOpcode::MUL) << 24);
    let families = FamilyDescriptor::new(&layout, log_t as usize, &[], &[])
        .unwrap()
        .with_integer_counts(&counts)
        .unwrap();
    let layout = families.layout();
    let bytecode = preprocessing.bytecode();
    shape.outer(1 << (log_t - 12)).unwrap();
    shape
        .expand(ExpandCapacity::for_trace(
            log_t,
            false,
            bytecode.rows().len(),
        ))
        .unwrap();
    shape.router_slots(router_layout, bytecode, 0, 0).unwrap();
    shape
        .router_cycles(router_layout, bytecode, &families, &[])
        .unwrap();
    shape.memory_read(layout).unwrap();
    shape.memory_image(22).unwrap();
    shape.memory_value(layout).unwrap();
    shape.memory_bytecode(layout.log_K_bytecode()).unwrap();
    let hosting = Hosting::for_staged_descriptor(&families).unwrap();
    let (_, _, ports) = families.staged_ports().unwrap();
    assert!(shape
        .hosted_bytecode_for_descriptor(&families, &hosting, &ports)
        .unwrap()
        .is_none());
    shape.reduce_cycles(layout, None).unwrap();

    let plan = fits(&shape).unwrap();
    for (name, bytes_per_cycle) in [
        ("router.slots", 21),
        ("router.cycles native and links", 63),
        ("memory trace", 10),
        ("bytecode groups", 4),
        ("cross-batch Inc", 16),
        ("memory.read", 100),
        ("memory.value", 24),
        ("memory.bytecode", 21),
    ] {
        assert_eq!(region(&undeclared, name).bytes, bytes_per_cycle << log_t);
        assert_eq!(region(&plan, name).bytes, 0, "{name}");
    }
    assert_eq!(
        region(&undeclared, "family records").bytes - region(&plan, "family records").bytes,
        RECORD_BYTES << (log_t - 2)
    );
    assert!(plan.bytes() <= DEVICE_BYTES);
    assert_eq!(region(&plan, "WHIR commit codeword").last, OPEN);
    shape.tables.assert_disjoint(&plan);
}

// keep: (e) a set-4 codeword past the arena and a commit of other rows are refused
#[test]
fn whir_commit_beyond_the_arena_or_shape_is_refused() {
    assert!(matches!(
        committed(26, 1, 26, 4),
        Err(Refusal::Exceeds { peak, .. }) if peak > 32 << 30
    ));
    for (log_t, sheets, log_rows) in [(24, 1, 26), (24, 4, 24), (24, 3, 26)] {
        assert_eq!(
            committed(log_t, sheets, log_rows, 1).unwrap_err(),
            Refusal::CommitRows
        );
    }
}

proptest! {
    // keep: (e) arbitrary shape exponents and sheet counts cannot wrap or panic
    #[test]
    fn arbitrary_shape_is_typed(
        log_t in prop_oneof![0_u32..80, any::<u32>()],
        committed_sheets in prop_oneof![0_u32..40, any::<u32>()],
        family_domain_exponents in prop::collection::vec(prop_oneof![0_u32..80, any::<u32>()], 0..8),
    ) {
        let shape = Shape::new(log_t, committed_sheets, family_domain_exponents);
        let result = fits(&shape);
        if committed_sheets == 0 {
            prop_assert!(matches!(result, Err(Refusal::NoSheets)));
        } else if log_t >= 64 || shape.family_domain_exponents.iter().any(|&exponent| exponent >= 64) {
            prop_assert!(matches!(result, Err(Refusal::Overflow)));
        }
        match result {
            Ok(plan) => {
                prop_assert_ne!(committed_sheets, 0);
                prop_assert!(plan.bytes() <= DEVICE_BYTES);
                prop_assert!(plan.bytes() >= SCRATCH_BYTES);
                for (region, offset) in plan.regions() {
                    prop_assert!(offset + region.bytes <= plan.bytes());
                }
            }
            Err(Refusal::NoSheets) => prop_assert_eq!(committed_sheets, 0),
            Err(Refusal::Overflow) => {},
            Err(Refusal::Exceeds { peak, capacity }) => prop_assert!(peak > capacity),
            Err(
                Refusal::CommitRows
                | Refusal::AuxiliaryWhirDeclared
                | Refusal::AuxiliaryWhirShape
                | Refusal::AdviceWhirDeclared
                | Refusal::AdviceWhirShape
                | Refusal::ContinuationSnapshotsDeclared
                | Refusal::ContinuationSnapshotShape,
            ) => {
                prop_assert!(false, "the shape declares no commit");
            }
        }
    }
}
