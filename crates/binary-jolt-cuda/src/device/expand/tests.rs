#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::ptr;

use binary_jolt_arith::{BitsRow, Configuration};
use binary_jolt_prover::plane::{BinaryJoltWitness, TraceRef, WitnessTraceRef};
use binary_jolt_prover::state::BinaryProofState;
use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program, PROGRAMS};
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::whir::WhirBits;

use super::*;
use crate::device::{whir, Shape};
use crate::CudaBackend;

fn fixture(program: Program, configuration: Configuration, log_t: u8) -> BinaryJoltWitness {
    let mode = ProgramMode::Committed;
    let words = program.words();
    let (_, _, witness, _) =
        program_words_fixture_with_facts::<WhirBits>(program, log_t, words, 3, mode, configuration);
    witness
}

fn narrow(witness: &BinaryJoltWitness) -> TraceRef<'_, u64> {
    match witness.trace() {
        WitnessTraceRef::Narrow(trace) => trace,
        WitnessTraceRef::Wide(_) => unreachable!("every fixture layout fits 64-bit digits"),
    }
}

struct Truth {
    words: Vec<[u64; MAX_WORDS]>,
    index: Vec<u32>,
}

impl Truth {
    fn of(witness: &BinaryJoltWitness) -> Self {
        let trace = narrow(witness);
        let state = BinaryProofState::for_witness(trace).unwrap();
        let reader = state.cycle_reader(trace.plane_view()).unwrap();
        let rows = witness.bytecode().rows();
        let (words, index) = (0..witness.cycle_count())
            .map(|cycle| {
                let parts = reader.parts(cycle).unwrap();
                let base = parts.base;
                let index = rows
                    .iter()
                    .position(|row| ptr::eq(row, parts.fetched))
                    .unwrap();
                let words = [
                    base.rs1_value,
                    base.rs2_value,
                    base.rd_pre_value,
                    base.ram_read_value,
                    base.next_pc,
                    parts.sources.inc,
                    base.prev_address,
                    base.prev_ft2,
                ];
                (words, index as u32)
            })
            .unzip();
        Self { words, index }
    }

    fn get(&self, cycle: usize) -> Option<[u64; MAX_WORDS]> {
        self.words.get(cycle).copied()
    }
}

fn shape_for(witness: &BinaryJoltWitness, capacity: ExpandCapacity) -> Shape {
    let cycles = witness.cycle_count();
    let mut shape = Shape::new(
        cycles.ilog2(),
        (witness.bits().len() / cycles) as u32,
        Vec::new(),
    );
    shape.expand(capacity).unwrap();
    shape
}

fn ample(witness: &BinaryJoltWitness) -> ExpandCapacity {
    ExpandCapacity {
        zicclsm: witness.layout().configuration().zicclsm(),
        bytecode_rows: witness.bytecode().rows().len(),
        tape: witness.cycle_count(),
        patches: witness.cycle_count() * MAX_WORDS,
    }
}

fn mask_63() -> Configuration {
    Configuration::from_mask(63).unwrap()
}

fn device_expansion(
    witness: &BinaryJoltWitness,
    rows: &[BitsRow],
    truth: &Truth,
    use_suffix: bool,
) -> (Vec<Vec<u64>>, Vec<u32>) {
    let mut shape = shape_for(witness, ample(witness));
    let ram_trace = shape.declare_memory_trace().unwrap();
    let backend = CudaBackend::new(0, &shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let ctx = session.context();
    let offset = whir::rows_offset(&ctx.device().plan, rows.len()).unwrap();
    let claimed = whir::stage_rows(ctx, offset, rows.len(), rows.as_flattened()).unwrap();
    let trace = narrow(witness);
    let state = BinaryProofState::for_witness(trace).unwrap();
    let reader = state.cycle_reader(trace.plane_view()).unwrap();
    let suffix = use_suffix.then(|| {
        let start = (reader.constant_tail().unwrap() + 2).next_power_of_two();
        assert!(start < witness.cycle_count());
        let poison = vec![F128::from_raw(u128::MAX); witness.cycle_count() / 2];
        drop(DeviceTable::from_host(ctx, ram_trace, &poison).unwrap());
        ConstantSuffix {
            start,
            words: truth.get(start).unwrap(),
            index: truth.index[start],
        }
    });
    let source = ExpandSource {
        layout: witness.layout(),
        bytecode: witness.bytecode().rows(),
        rows,
        claim: claimed.share(),
        cycles: witness.cycle_count(),
        ram_trace: Some(ram_trace),
        truth: &reader,
        suffix,
    };
    let expanded = expand(ctx, shape.expand_layout().unwrap(), source, None)
        .unwrap()
        .unwrap();
    let packed = expanded.ram_trace().unwrap().table().to_host().unwrap();
    let packed = packed.iter().flat_map(|field| {
        let bits = field.to_raw();
        [bits as u64, (bits >> 64) as u64]
    });
    for (cycle, word) in packed.enumerate() {
        let parts = reader.parts(cycle).unwrap();
        assert_eq!(word & !(1 << 63), parts.sources.ram_index, "cycle {cycle}");
        assert_eq!(word >> 63 != 0, parts.variant.is_store(), "cycle {cycle}");
    }
    let words = expanded
        .words
        .iter()
        .map(|table| table.to_host().unwrap())
        .collect();
    (words, expanded.index.to_host().unwrap())
}

// keep: (c) device expansion matches CPU words, bytecode indices and RAM inputs across RV64I and mask 63, including corrupt rows and constant suffixes
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_expansion_matches_the_cpu_words() {
    for configuration in [Configuration::RV64I, mask_63()] {
        for (program, corrupt, use_suffix) in PROGRAMS.iter().map(|&p| (p, false, false)).chain([
            (Program::ByteCopy, true, false),
            (Program::ByteCopy, false, true),
        ]) {
            let witness = fixture(program, configuration, 12);
            let truth = Truth::of(&witness);
            let modified = corrupt.then(|| {
                let mut rows = witness.bits().to_vec();
                rows[5][0] ^= 1 << 7;
                rows
            });
            let rows = modified.as_deref().unwrap_or(witness.bits());
            let (words, index) = device_expansion(&witness, rows, &truth, use_suffix);
            let case = format!("{} {configuration:?} corrupt {corrupt}", program.name());
            for (word, values) in words.iter().enumerate() {
                for (cycle, &value) in values.iter().enumerate() {
                    assert_eq!(
                        value, truth.words[cycle][word],
                        "{case}: word {word} cycle {cycle}"
                    );
                }
            }
            assert_eq!(index, truth.index, "{case}");
        }
    }
}
