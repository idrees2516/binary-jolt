use super::mixed::Scenario;
use super::resident::check_programs;
use super::*;
use crate::device::schedule::ram::batch::Batch;
use crate::device::schedule::ram::joint::{Driver, Program, Provider};
use binary_jolt_arith::Layout as ProgramLayout;
use binary_jolt_kernels::ram::RamOptions;
use binary_jolt_transcript::schedule::{Op, Schedule};
use jolt_transcript::TAG_BYTES;
use std::error::Error;

fn compile(bits: usize) -> Result<Program, Box<dyn Error>> {
    fixture_program(bits, Scenario::Mixed, false)
}

fn fixture_program(
    bits: usize,
    scenario: Scenario,
    shifted: bool,
) -> Result<Program, Box<dyn Error>> {
    let mut shape = Shape::new(9, 1, Vec::new());
    let layout = ProgramLayout::new(8, bits.max(8), 0).map_err(|_| invalid())?;
    let (batch, program) = if bits == 0 {
        Batch::value_fixture(&mut shape, &layout)?
    } else {
        let (plan, recipe) = super::mixed::plans(bits, scenario)?;
        let counts = recipe.counts();
        let ports = super::mixed::port_layout(&mut shape, &plan, &recipe, 0)?;
        Batch::read_fixture(&mut shape, &layout, ports, counts, bits == 8)?
    };
    if !shifted {
        return Ok(program);
    }
    let original = batch.schedule();
    let (fields, digests, nonces) = original.slot_counts();
    let mut builder = Schedule::builder(fields, digests, nonces);
    for op in std::iter::once(Op::Label(&[0; TAG_BYTES])).chain(original.ops().iter().copied()) {
        builder.push(op).map_err(|_| invalid())?;
    }
    let script = builder
        .build(original.batch_claim())
        .map_err(|_| invalid())?;
    let batch = Batch::declare(&mut shape, script, batch.members, 0..=0)?;
    let providers = [Provider::Registers, Provider::Ram, Provider::Output];
    Ok(Program::compile(
        bits,
        9,
        &providers[..batch.members.len()],
        &batch,
    )?)
}

// keep: (e) Matching geometry cannot authorize a shifted script or reordered phases.
#[test]
fn explicit_driver_shapes_match_the_verifier_windows() -> Result<(), Box<dyn Error>> {
    let value = compile(0)?;
    let other_value = fixture_program(0, Scenario::Mixed, true)?;
    for bits in [8, 21, 25] {
        let read = compile(bits)?;
        let expected = [&read, &value];
        if bits == 8 {
            for scenario in [Scenario::Empty, Scenario::Sponge] {
                check_programs([&fixture_program(bits, scenario, false)?, &value], expected)?;
            }
        }
        let other_read = fixture_program(bits, Scenario::Mixed, true)?;
        check_programs(expected, expected)?;
        for actual in [[&other_read, &value], [&read, &other_value]] {
            assert!(matches!(
                check_programs(actual, expected),
                Err(ScheduleError::ForeignSchedule)
            ));
        }
        for program in expected {
            let drivers = program.drivers();
            assert!(drivers
                .iter()
                .flat_map(Driver::ops)
                .eq(0..program.ops().len()));
            let rounds = program
                .ops()
                .iter()
                .filter(|op| matches!(op, Op::AbsorbRound { .. }))
                .count();
            assert!(drivers.iter().flat_map(Driver::rounds).eq(0..rounds));
        }
        let phases = bits.div_ceil(RamOptions::default().phase_bits);
        assert_eq!(read.drivers().len(), phases);
        if phases > 1 {
            let mut swapped = read.clone();
            swapped.swap_phases();
            assert!(matches!(
                check_programs([&swapped, &value], expected),
                Err(ScheduleError::ForeignSchedule)
            ));
        }
    }
    Ok(())
}

// keep: (e) A stale or partial terminal stamp must fail even with no device fault.
#[test]
fn drain_requires_both_terminal_absorptions() -> Result<(), ScheduleError> {
    use super::super::check_completion;
    let stamps = [7, 11];
    let complete = [3, 7, 8, 0, 0, 0, 7, stamps[0], 7, stamps[1]];
    let check = |words: &[u64]| check_completion(words, 3, 7, 8, stamps);
    check(&complete)?;
    for word in [0, 1, 2, 6, 7, 8, 9] {
        let mut stale = complete;
        stale[word] -= 1;
        assert!(check(&stale).is_err());
    }
    assert!(check(&complete[..8]).is_err());
    Ok(())
}
