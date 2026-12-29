use std::error::Error;

use binary_jolt_arith::Layout;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};

use crate::device::schedule::reduce_family::FamilyCapacity;
use crate::device::{fits, Shape, DEVICE_BYTES};

// keep: (a) the declared T26 reduction shares the proof arena within the 31 GiB ceiling
#[test]
fn t26_reduce_cycles_arena_fits() -> Result<(), Box<dyn Error>> {
    let log_t = 26;
    let layout = Layout::new(20, 20, 0)?;
    let family = FamilyCapacity {
        job_fields: 1 << 16,
        const_fields: 196_090,
        work_fields: 101_961_872 + 196_090,
    };
    for (name, committed_sheets, domains, capacity) in [
        ("RV64I", 1_u32, vec![], None),
        ("RV64IM and mask-63 family tail", 1, vec![24], Some(family)),
        ("two committed sheets", 2, vec![24], Some(family)),
    ] {
        let mut shape = Shape::new(log_t, committed_sheets, domains);
        shape.commit(&CheckedCommitShape::trace(
            BitsGeometry {
                log_rows: (log_t + committed_sheets.ilog2()) as usize,
            },
            ParameterSet::trace(1)?,
            TraceOpening::Public,
        )?)?;
        shape.outer(1 << (log_t - 12))?;
        shape.memory_image(22)?;
        shape.reduce_cycles(&layout, capacity)?;
        let bytes = fits(&shape)?.bytes();
        assert!(bytes <= DEVICE_BYTES, "{name}: {bytes} B");
    }
    Ok(())
}
