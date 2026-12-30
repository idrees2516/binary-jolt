#![expect(
    clippy::unwrap_used,
    reason = "fixtures use admitted shapes and known reservations"
)]

use super::{fits, Refusal, Shape, DEVICE_BYTES};
use crate::device::plan::{ArenaPlan, SCRATCH_BYTES};
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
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

// keep: (e) a set-4 codeword past the arena, an exact DEVICE_BYTES peak, and mismatched commit rows are refused
#[test]
fn whir_commit_beyond_the_arena_or_shape_is_refused() {
    assert!(matches!(
        committed(26, 1, 26, 4),
        Err(Refusal::Exceeds { peak, .. }) if peak > 32 << 30
    ));
    assert!(matches!(
        fits(&Shape::new(26, 32, vec![22])),
        Err(Refusal::Exceeds { .. })
    ));
    let (mut exact, peak, capacity) = (Shape::new(16, 1, vec![]), DEVICE_BYTES, DEVICE_BYTES);
    let fill = (peak - fits(&exact).unwrap().bytes()) as usize;
    let _ = exact.table::<u8>(fill, 0..=u32::MAX).unwrap();
    assert_eq!(fits(&exact), Err(Refusal::Exceeds { peak, capacity }));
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
