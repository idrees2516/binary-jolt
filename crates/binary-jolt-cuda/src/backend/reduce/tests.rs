use std::error::Error;

use binary_jolt_arith::Layout;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::stages::reduce::cycles as reduce_cycles;
use binary_jolt_transcript::event::Message;
use binary_jolt_transcript::schedule::{EndState, Output as WireOutput, Run};
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::stages::reduce::cycles::verify::ReductionShape;
use binary_jolt_verifier::stages::reduce::cycles::ReduceCyclesBatchSumchecks;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use jolt_field::{Zero, F128};

use super::layout::scratch_transcript;
use crate::backend::memory::composite::{device_error, shape_error};
use crate::device::schedule::reduce_family::FamilyCapacity;
use crate::device::{fits, Shape, DEVICE_BYTES};

mod dense_m;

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

// keep: (c) each device schedule derives exactly the inputs its plan skips, writes exactly the
// computed fields it sends, refuses a run without rounds before any write, and refuses the other plan
#[test]
fn cycles_schedules_follow_their_plans() -> Result<(), Box<dyn Error>> {
    let (log_t, layout) = (7, Layout::new(8, 8, 0)?);
    let mut shape = Shape::new(log_t, 1, vec![]);
    let capacity = FamilyCapacity {
        job_fields: 1 << 14,
        const_fields: 1 << 16,
        work_fields: 1 << 16,
    };
    shape.reduce_cycles(&layout, Some(capacity))?;
    let cycles = shape.reduce_layouts().cycles.as_ref().ok_or("no cycles")?;
    let family = &cycles.family.as_ref().ok_or("no family")?.schedule;
    let batch = ReduceCyclesBatchSumchecks::for_geometry(log_t as usize, &layout)?;
    let head = batch.geometry()?;
    let native = reduce_cycles::plan(&ReductionShape::default(), &batch)?;
    let hosted = reduce_cycles::plan(&ReductionShape::hosted(log_t as usize), &batch)?;
    let runs = [
        (&native, &cycles.native, None),
        (&hosted, family, Some(F128::zero())),
    ];
    for (run, (other, crossed, _)) in runs.iter().zip(runs.iter().rev()) {
        let &(plan, schedule, claim) = run;
        let translated = schedule.translate(plan)?;
        let mut values = schedule.values(&head, claim, &translated)?;
        let width = |message| plan.events().filter(move |(_, id)| id.message == message);
        let skipped: u32 = width(Message::Input).map(|(_, id)| id.width as u32).sum();
        let [derived] = values.derived_ranges() else {
            return Err("one derived range".into());
        };
        assert_eq!(derived.len, skipped);
        let sent = width(Message::Output).next().map(|(_, id)| id.width);
        let computed = schedule.composite.lowered().computed_slots().count();
        assert_eq!(sent, Some(computed));
        let writes: Vec<_> = (0..=computed).filter(|&i| translated.writes(i)).collect();
        assert_eq!(writes, (0..computed).collect::<Vec<_>>());
        let mut run = Run::default();
        run.records.computed = vec![F128::zero(); computed];
        let (mut transcript, mut out) = (scratch_transcript(None), WireOutput::default());
        let error = schedule.replay(run, (&mut values, &translated), &mut transcript, &mut out);
        let refused = format!("{:?}", Some(device_error(shape_error())));
        assert_eq!(format!("{:?}", error.err()), refused);
        let fresh = EndState::capture(&scratch_transcript(None));
        assert_eq!(
            (EndState::capture(&transcript), out.into_bytes()),
            (fresh, Vec::new())
        );
        assert!(schedule.translate(other).is_err());
        assert!(schedule
            .values(&head, claim, &crossed.translate(other)?)
            .is_err());
    }
    Ok(())
}
