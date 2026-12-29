#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::ptr;

use binary_jolt_arith::{Addon, BitsRow, Configuration};
#[cfg(feature = "test-utils")]
use binary_jolt_arith::{Bytecode, CycleFacts, KeccakCall, TraceExponent};
#[cfg(feature = "test-utils")]
use binary_jolt_isa::DecodeMode;
use binary_jolt_pcs::backend::CheckedCommitShape;
#[cfg(feature = "test-utils")]
use binary_jolt_prover::continuation::{scout_elf_chunks, AssembledChunk, ChunkWitness};
#[cfg(all(feature = "cuda", feature = "test-utils"))]
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::{BinaryJoltWitness, TraceRef, WitnessTraceRef};
#[cfg(feature = "test-utils")]
use binary_jolt_prover::prover::ProverPreprocessing;
use binary_jolt_prover::state::BinaryProofState;
#[cfg(feature = "cuda")]
use binary_jolt_prover::test_programs::PROGRAMS;
use binary_jolt_prover::test_programs::{asm, program_words_fixture_with_facts, Program};
#[cfg(feature = "test-utils")]
use binary_jolt_trace::preprocess_with_configuration;
#[cfg(feature = "test-utils")]
use binary_jolt_verifier::admission::{
    descriptor::{rows, ContinuationScope, RegistrationDescriptor, ZBC_SLOT},
    Admission, DescriptorPolicy,
};
use binary_jolt_verifier::commitment::BitsGeometry;
#[cfg(feature = "test-utils")]
use binary_jolt_verifier::program::MachineConfig;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::statement::FamilyDescriptor;
#[cfg(feature = "test-utils")]
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use binary_jolt_verifier::whir::WhirBits;
#[cfg(feature = "test-utils")]
use common::jolt_device::{JoltDevice, MemoryConfig, MemoryLayout};
#[cfg(feature = "test-utils")]
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

use super::pack::{decode, Declined, MAX_CHUNKS};
use super::*;
use crate::device::{fits, whir, ArenaPlan, ExpandRefusal, Shape, DEVICE_BYTES};
#[cfg(all(feature = "cuda", feature = "test-utils"))]
use crate::error::CapabilityMiss;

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

/// The CPU's words and bytecode index of every cycle, in expansion order.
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

fn shape_with(witness: &BinaryJoltWitness, rows: usize, capacity: ExpandCapacity) -> Shape {
    let cycles = witness.cycle_count();
    let mut shape = Shape::new(cycles.ilog2(), (rows / cycles) as u32, Vec::new());
    shape.expand(capacity).unwrap();
    shape
}

fn shape_for(witness: &BinaryJoltWitness, capacity: ExpandCapacity) -> Shape {
    shape_with(witness, witness.bits().len(), capacity)
}

fn ample(witness: &BinaryJoltWitness) -> ExpandCapacity {
    ExpandCapacity {
        zicclsm: witness.layout().configuration().zicclsm(),
        bytecode_rows: witness.bytecode().rows().len(),
        tape: witness.cycle_count(),
        patches: witness.cycle_count() * MAX_WORDS,
    }
}

fn pack_for_shape(
    witness: &BinaryJoltWitness,
    rows: &[BitsRow],
    truth: &impl CpuWords,
    shape: &Shape,
    suffix: Option<ConstantSuffix>,
) -> Option<(ExpandInput, ExpandLaunch)> {
    let cycles = witness.cycle_count();
    let native = cycles.checked_shl(witness.layout().log_sheets() as u32)?;
    let native_rows = rows.get(..native)?;
    let mut geometry = Geometry::new(witness.layout(), cycles, native).ok()?;
    geometry.suffix = suffix;
    let bytecode = witness.bytecode().rows();
    let plan = fits(shape).ok()?;
    let layout = shape.expand_layout()?;
    let offset = whir::rows_offset(&plan, rows.len())?;
    let limits = layout.limits(&geometry, bytecode.len(), plan.upload_bytes())?;
    let statics = static_table(bytecode).ok()?;
    let host = HostRows(native_rows, geometry.cycles);
    let input = ExpandInput::build(&geometry, host, statics, truth, limits).ok()?;
    let launch = layout.launch(&plan, offset, geometry, &input)?;
    Some((input, launch))
}

fn mask_63() -> Configuration {
    Configuration::from_mask(63).unwrap()
}

// keep: (c) only the matching proof reader may consume the producer's compact inputs, once
#[test]
fn prepared_expansion_binds_the_original_witness() {
    let witness = fixture(Program::ByteCopy, mask_63(), 11);
    let shape = shape_for(&witness, ample(&witness));
    let layout = shape.expand_layout().unwrap();
    let code = witness.bytecode().rows();
    let origin = TraceOrigin::new(witness.layout(), code);
    let inputs = StreamInputs::new(Arc::from(code), &origin);
    inputs.prebuild(layout, layout.upload_bytes(), &witness);

    let trace = narrow(&witness);
    let state = BinaryProofState::for_witness(trace).unwrap();
    let reader = state.cycle_reader(trace.plane_view()).unwrap();
    let suffix = ConstantSuffix::of_reader(&reader, witness.cycle_count());
    let (expected_input, launch) =
        pack_for_shape(&witness, witness.bits(), &reader, &shape, suffix).unwrap();
    let geometry = &launch.geometry;
    let upload_bytes = fits(&shape).unwrap().upload_bytes();
    let other = fixture(Program::ByteCopy, mask_63(), 11);
    let other_reader = narrow(&other).reader();
    let mut other_geometry = geometry.clone();
    assert!(inputs
        .take_prebuilt(
            other.bits(),
            &other_reader,
            &origin,
            &mut other_geometry,
            layout,
            code.len(),
            upload_bytes,
        )
        .unwrap()
        .is_none());
    let take = || {
        let mut geom = geometry.clone();
        inputs
            .take_prebuilt(
                witness.bits(),
                &reader,
                &origin,
                &mut geom,
                layout,
                code.len(),
                upload_bytes,
            )
            .unwrap()
    };
    assert_eq!(take().unwrap().input, expected_input);
    assert!(take().is_none());
}

#[cfg(feature = "test-utils")]
const FMUL128_X8_X9: u32 = 0xc041_040b;

#[cfg(feature = "test-utils")]
const fn r_type_m(funct3: u32, rd: u8, rs1: u8, rs2: u8) -> u32 {
    (0x01 << 25)
        | ((rs2 as u32) << 20)
        | ((rs1 as u32) << 15)
        | (funct3 << 12)
        | ((rd as u32) << 7)
        | 0x33
}

#[cfg(feature = "test-utils")]
const fn clmul(rd: u8, rs1: u8, rs2: u8) -> u32 {
    (0x05 << 25)
        | ((rs2 as u32) << 20)
        | ((rs1 as u32) << 15)
        | (1 << 12)
        | ((rd as u32) << 7)
        | 0x33
}

#[cfg(feature = "test-utils")]
fn push_u32_const(words: &mut Vec<u32>, rd: u8, value: u64) {
    assert!(value <= u64::from(u32::MAX));
    let top = ((value >> 21) & 0x7ff) as i32;
    let mid = ((value >> 10) & 0x7ff) as i32;
    let bot = (value & 0x3ff) as i32;
    words.push(asm::addi(rd, 0, top));
    words.push(asm::slli(rd, rd, 11));
    words.push(asm::ori(rd, rd, mid));
    words.push(asm::slli(rd, rd, 10));
    words.push(asm::ori(rd, rd, bot));
}

#[cfg(feature = "test-utils")]
fn scout_words_with_row(
    words: &[u32],
    memory: MemoryConfig,
    row: &RegistrationDescriptor,
    log_t: u8,
) -> Vec<AssembledChunk> {
    let configuration = row.fields().configuration;
    let elf = build_elf64(words, &[], StrtabOrder::GnuLd);
    let admission = Admission::admit(DescriptorPolicy::experimental(), &row.encode()).unwrap();
    let program =
        preprocess_with_configuration(&elf, memory, DecodeMode::Strict, configuration).unwrap();
    let mem_cfg = program.memory_config;
    let bytecode = program.bytecode.with_continuations().unwrap();
    let prep = ProverPreprocessing::<WhirBits>::new_descriptor(
        bytecode,
        program.image,
        MachineConfig {
            program: ProgramMode::Committed,
            ..MachineConfig::default()
        },
        (),
        row.digest(),
        &admission,
        program.entry_pc,
    )
    .unwrap();
    let statement = Statement {
        continuation: None,
        device: JoltDevice::new(&mem_cfg),
    };
    let trace = TraceExponent::try_from(u64::from(log_t)).unwrap();
    scout_elf_chunks(&prep, &statement, elf, mem_cfg, trace, None).unwrap()
}

#[cfg(feature = "test-utils")]
fn scout_words(
    words: &[u32],
    memory: MemoryConfig,
    configuration: Configuration,
    log_t: u8,
) -> Vec<AssembledChunk> {
    let row = rows::fixture_for_scope(
        configuration,
        ProgramMode::Committed,
        ContinuationScope::TestChunks,
    )
    .unwrap();
    scout_words_with_row(words, memory, &row, log_t)
}

/// Real two-chunk scout fixture (`log_T = 12`, `mask_63`):
/// - Chunk 0 exercises: unused nonzero `x14` across segment 1, a word-0 store at
///   exact cycle 1,023 (`A -> B`) followed by a plain row at cycle 1,024, a first
///   read of `x9` after `FMUL128` in segment 1, and a patched `x9` read after
///   `FMUL128` in segment 2.
/// - Chunk 1 is a short padded final chunk (`pre.suffix.is_some()`,
///   `reader.constant_tail().is_none()`).
#[cfg(feature = "test-utils")]
fn scout_edge_and_suffix_chunks() -> Vec<AssembledChunk> {
    let memory = MemoryConfig {
        max_input_size: 0,
        max_output_size: 16,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 0,
        stack_size: 256,
        heap_size: 1 << 16,
        program_size: Some(4096),
    };
    let mem_layout = MemoryLayout::try_new(&memory).unwrap();
    assert_eq!(mem_layout.get_lowest_address(), mem_layout.output_start);
    let mut words = Vec::new();
    // Cycles 0..5: load RAM word 0 address (`output_start`) into `x6`.
    push_u32_const(&mut words, 6, mem_layout.output_start);
    // Cycle 5: unused nonzero register `x14` across segment 1 `[1024..2048)`.
    words.push(asm::addi(14, 0, 0x555));
    // Cycles 6..13: operands for FMUL128 (`x2:x3`, `x4:x5`), initial `x9`, and word-0 values A/B.
    words.extend([
        asm::addi(2, 0, 0x321),
        asm::addi(3, 0, 0x654),
        asm::addi(4, 0, 0x777),
        asm::addi(5, 0, 0x555),
        asm::addi(9, 0, 0x111),
        asm::addi(11, 0, 0x222),
        asm::addi(12, 0, 0x333),
        // Cycle 13: store A (`0x222`) to RAM word 0; cycle 14: load word 0 so last_zero = A.
        asm::sd(6, 11, 0),
        asm::ld(13, 6, 0),
        // Cycles 15..1023: 1 + 2 * 503 + 1 = 1008 cycles -> lands store B at exact cycle 1,023.
        asm::addi(21, 0, 503),
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -4),
        asm::addi(0, 0, 0),
        // Cycle 1,023: word-0 store changing A -> B at the last cycle of segment 0.
        asm::sd(6, 12, 0),
        // Cycle 1,024: plain non-RAM row reading word-0 value B while segment-0 carry is A.
        asm::addi(0, 0, 0),
        // Cycle 1,025: FMUL128 writes x8:x9 before any read of x9 in segment 1.
        FMUL128_X8_X9,
        // Cycle 1,026: first read of x9 in segment 1 after the FMUL128 high write.
        asm::addi(16, 9, 3),
        // Cycles 1,027..2,048: 1 + 2 * 510 = 1021 cycles with `x14` untouched in segment 1.
        asm::addi(21, 0, 510),
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -4),
        // Cycle 2,048 (segment 2): read `x14` (seeded on first observation in segment 2).
        asm::addi(19, 14, 1),
        // Cycle 2,049: read `x9` before FMUL128, bump `x3`, run FMUL128, then read changed `x9`.
        asm::addi(17, 9, 1),
        asm::addi(3, 3, 7),
        FMUL128_X8_X9,
        asm::addi(18, 9, 2),
        // Cycles 2,053..4,154: spill into a short padded chunk 1 (~58 executed rows of 4,096).
        asm::addi(21, 0, 1050),
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -4),
        asm::jolt_success(),
    ]);
    scout_words(&words, memory, mask_63(), 12)
}

/// Real single-chunk scout fixture (`log_T = 10`, `mask_63`) whose admitted family
/// records overflow sheet 0 into a growth sheet (`committed_bits().len() > native`).
#[cfg(feature = "test-utils")]
fn scout_growth_chunk() -> AssembledChunk {
    let memory = MemoryConfig {
        max_input_size: 0,
        max_output_size: 16,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 0,
        stack_size: 256,
        heap_size: 1 << 17,
        program_size: None,
    };
    let words = vec![
        asm::auipc(10, 8),
        asm::addi(3, 0, 0x321),
        asm::addi(4, 0, 0x17),
        asm::addi(21, 0, 100),
        r_type_m(0, 5, 3, 4), // mul x5, x3, x4
        r_type_m(5, 6, 5, 4), // divu x6, x5, x4
        r_type_m(7, 7, 5, 4), // remu x7, x5, x4
        KeccakCall::KeccakF.word(),
        asm::addi(3, 3, 1),
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -24),
        asm::jolt_success(),
    ];
    let mut chunks = scout_words(&words, memory, mask_63(), 10);
    assert_eq!(chunks.len(), 1);
    chunks.remove(0)
}

/// Real two-chunk scout fixture (`log_T = 17`, `mask_63`) with Zbc capped at 1
/// record so chunk 0 cuts inside global segment 0 (`t_c = 501`), pushing chunk
/// 1's second expansion task (`SEGMENTS_PER_TASK = 64` fragments) to start
/// mid-segment at local cycle `split = 64 * 1024 - t_c = 65,035`.
///
/// Inside segment 63 across the task boundary:
/// - `split - 3` (task 0): observes `x9 = 0x111`
/// - `split - 2` (task 0): `FMUL128` high write changes `x9`
/// - `split - 1` (task 0): stores `0x333` to RAM word 0 (carry stays `0x222`)
/// - `split` (task 1): first plain row reads `x9` and RAM word 0 (`0x333`)
#[cfg(feature = "test-utils")]
fn scout_cross_task_chunk() -> (AssembledChunk, usize) {
    let base = rows::fixture_for_scope(
        mask_63(),
        ProgramMode::Committed,
        ContinuationScope::TestChunks,
    )
    .unwrap();
    let mut fields = base.fields().clone();
    let mut narrowed = 0_usize;
    for domain in &mut fields.record_domains {
        if domain.key.component_slot == ZBC_SLOT {
            domain.present_log_rows = 1;
            domain.key_log_rows_max = 0;
            domain.max_real_records = 1;
            narrowed += 1;
        }
    }
    assert!(narrowed > 0, "expected Zbc domains in mask_63 descriptor");
    let row = RegistrationDescriptor::new(fields).unwrap();

    let memory = MemoryConfig {
        max_input_size: 0,
        max_output_size: 16,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 0,
        stack_size: 256,
        heap_size: 1 << 16,
        program_size: Some(4096),
    };
    let mem_layout = MemoryLayout::try_new(&memory).unwrap();
    assert_eq!(mem_layout.get_lowest_address(), mem_layout.output_start);
    let mut words = Vec::new();
    // Global cycles 0..5: load RAM word 0 address (`output_start`) into `x6`.
    push_u32_const(&mut words, 6, mem_layout.output_start);
    // Global cycles 5..14: operands for FMUL128, initial `x9`, and word-0 A/B values.
    words.extend([
        asm::addi(2, 0, 0x321),
        asm::addi(3, 0, 0x654),
        asm::addi(4, 0, 0x777),
        asm::addi(5, 0, 0x555),
        asm::addi(9, 0, 0x111),
        asm::addi(11, 0, 0x222),
        asm::addi(12, 0, 0x333),
        asm::sd(6, 11, 0),
        asm::ld(13, 6, 0),
        // Global cycles 14..500: 1 + 2 * 242 + 1 = 486 cycles -> clmul #1 at 500, #2 at 501.
        asm::addi(21, 0, 242),
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -4),
        asm::addi(0, 0, 0),
        clmul(15, 2, 3),
        clmul(15, 2, 3),
    ]);
    // Global cycles 502..65,533: 5 + 2 * 32,513 = 65,031 cycles -> lands task 1 at global 65,536.
    push_u32_const(&mut words, 21, 32_513);
    words.extend([
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -4),
        // Global 65,533 (chunk 1 local `split - 3`, task 0): observe `x9 = 0x111`.
        asm::addi(17, 9, 1),
        // Global 65,534 (chunk 1 local `split - 2`, task 0): FMUL128 high write changes `x9`.
        FMUL128_X8_X9,
        // Global 65,535 (chunk 1 local `split - 1`, task 0): store 0x333 to RAM word 0.
        asm::sd(6, 12, 0),
        // Global 65,536 (chunk 1 local `split`, task 1): plain row reading changed `x9` and word 0.
        asm::addi(18, 9, 2),
        // Run past local segment 64 (`65,536`) so task 1 owns both a leading partial segment and a full segment.
        asm::addi(21, 0, 260),
        asm::addi(21, 21, -1),
        asm::bne(21, 0, -4),
        asm::jolt_success(),
    ]);

    let mut chunks = scout_words_with_row(&words, memory, &row, 17);
    assert_eq!(chunks.len(), 2, "expected 2 chunks from Zbc cap=1 cut");
    let chunk1 = chunks.pop().unwrap();
    let chunk0 = chunks.pop().unwrap();
    let t_c = chunk0
        .statement()
        .continuation
        .as_ref()
        .unwrap()
        .t_c()
        .unwrap() as usize;
    assert!(
        t_c > 0 && t_c < SEGMENT,
        "expected mid-segment cut in global segment 0, got t_c={t_c}"
    );
    let split = 64 * SEGMENT - t_c;
    assert_ne!(
        split % SEGMENT,
        0,
        "expected task 1 to start inside a 1,024-cycle segment, got split={split}"
    );
    let admitted = chunk1
        .constant_tail()
        .unwrap_or(chunk1.witness().cycle_count());
    assert!(
        admitted > split,
        "expected chunk 1 task 1 rows past split={split}, got admitted={admitted}"
    );
    (chunk1, split)
}

#[cfg(feature = "test-utils")]
fn native_len(witness: &BinaryJoltWitness) -> usize {
    witness.cycle_count() << witness.layout().log_sheets()
}

// keep: (c) single-pass scout emission matches pack.rs byte-for-byte across chunk-0 edge cases, growth sheets, and short suffixes
#[cfg(feature = "test-utils")]
#[test]
fn scout_precomputed_input_matches_pack_across_chunk0_growth_and_short_suffix() {
    let mut chunks = scout_edge_and_suffix_chunks();
    assert_eq!(
        chunks.len(),
        2,
        "expected full chunk 0 plus short final chunk 1"
    );
    let chunk1 = chunks.pop().unwrap();
    let chunk0 = chunks.pop().unwrap();
    let growth = scout_growth_chunk();
    let (cross_task, split) = scout_cross_task_chunk();

    // Verify chunk 0 hits all three edge cases (unused nonzero x14, word-0 store at 1,023, FMUL128 x9).
    let truth0 = Truth::of(chunk0.witness());
    let pre0 = chunk0.precomputed_expand_input().unwrap();
    assert!(pre0.suffix.is_none());
    assert_eq!(truth0.words[1023][3], 0x222);
    assert_eq!(truth0.words[1024][3], 0x333);
    assert_eq!(
        chunk0
            .witness()
            .layout()
            .ram_index(&chunk0.committed_bits()[1023]),
        0
    );
    assert_eq!(
        chunk0
            .witness()
            .layout()
            .ram_index(&chunk0.committed_bits()[1024]),
        0
    );
    let cp_seg1 = &pre0.checkpoints[CHECKPOINT_WORDS..2 * CHECKPOINT_WORDS];
    let cp_seg2 = &pre0.checkpoints[2 * CHECKPOINT_WORDS..3 * CHECKPOINT_WORDS];
    assert_eq!(
        cp_seg1[14], 0,
        "unused nonzero x14 must stay 0 at segment 1"
    );
    assert_eq!(
        cp_seg2[14], 0x555,
        "x14 must seed on first observation in segment 2"
    );
    assert_ne!(
        truth0.words[1026][0], 0x111,
        "FMUL128 must modify x9 before its first read in segment 1"
    );
    assert!(
        pre0.patch_count() > 0,
        "segment 2 FMUL128 read after prior x9 observation must patch"
    );

    // Verify chunk 1 is a short padded chunk where `reader.constant_tail()` is None.
    let pre1 = chunk1.precomputed_expand_input().unwrap();
    assert!(
        pre1.suffix.is_some(),
        "short chunk 1 must emit a constant suffix"
    );
    assert!(
        narrow(chunk1.witness()).reader().constant_tail().is_none(),
        "scout-expanded chunk 1 has no replay_constant_tail"
    );

    // Verify the growth chunk genuinely spills onto a growth sheet.
    assert!(
        growth.committed_bits().len() > native_len(growth.witness()),
        "growth fixture must have committed rows beyond native sheets"
    );

    // Verify the cross-task chunk exercises carry repair and x9 reconciliation across the split.
    let truth_ct = Truth::of(cross_task.witness());
    let pre_ct = cross_task.precomputed_expand_input().unwrap();
    let layout_ct = cross_task.witness().layout();
    let bits_ct = cross_task.committed_bits();
    assert_eq!(
        truth_ct.words[split - 3][0],
        0x111,
        "expected x9 observed as 0x111 before FMUL128 at split={split}"
    );
    assert_eq!(layout_ct.ram_index(&bits_ct[split - 1]), 0);
    assert_eq!(layout_ct.ram_index(&bits_ct[split]), 0);
    assert_eq!(
        truth_ct.words[split - 1][3],
        0x222,
        "expected word-0 store at split-1 to read pre-value 0x222 (split={split})"
    );
    assert_eq!(
        truth_ct.words[split][3], 0x333,
        "expected plain row at split to read stored word-0 value 0x333 (split={split})"
    );
    assert_ne!(
        truth_ct.words[split][0], 0x111,
        "expected x9 at split={split} to reflect FMUL128 high write"
    );
    assert_eq!(
        (pre_ct.explicit[split / 64] >> (split % 64)) & 1,
        1,
        "expected explicit RAM bit at split={split}"
    );
    let tape_index = pre_ct.explicit[..split / 64]
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum::<usize>()
        + (pre_ct.explicit[split / 64] & ((1_u64 << (split % 64)) - 1)).count_ones() as usize;
    assert_eq!(
        pre_ct.tape[tape_index], 0x333,
        "expected explicit RAM tape value 0x333 at split={split}"
    );
    let want_key = (split as u64) << 3;
    let patch_val = pre_ct
        .patches
        .as_chunks::<2>()
        .0
        .iter()
        .find_map(|&[key, val]| (key == want_key).then_some(val));
    assert_eq!(
        patch_val,
        Some(truth_ct.words[split][0]),
        "expected x9 patch at split={split}"
    );

    for (label, chunk) in [
        ("chunk0", &chunk0),
        ("chunk1", &chunk1),
        ("growth", &growth),
        ("cross_task", &cross_task),
    ] {
        let witness = chunk.witness();
        let committed = chunk.committed_bits();
        let native = native_len(witness);
        let pre = chunk.precomputed_expand_input().unwrap();
        let shape = shape_with(witness, committed.len(), ample(witness));
        let layout = shape.expand_layout().unwrap();
        let code = witness.bytecode().rows();
        let origin = TraceOrigin::new(witness.layout(), code);
        let inputs = StreamInputs::new(Arc::from(code), &origin);
        let upload_bytes = fits(&shape).unwrap().upload_bytes();

        inputs
            .install_scout_chunk(layout, upload_bytes, chunk)
            .unwrap();
        let prepared = inputs.take_prepared(committed).unwrap().unwrap();
        let _owner = inputs.bind_prebuilt(prepared);

        let trace = narrow(witness);
        let state = BinaryProofState::for_witness(trace).unwrap();
        let reader = state.cycle_reader(trace.plane_view()).unwrap();
        let mut geometry = Geometry::new(witness.layout(), witness.cycle_count(), native).unwrap();
        geometry.suffix = ConstantSuffix::of_reader(&reader, witness.cycle_count());
        let built = inputs
            .take_prebuilt(
                &committed[..native],
                &reader,
                &origin,
                &mut geometry,
                layout,
                code.len(),
                upload_bytes,
            )
            .unwrap()
            .unwrap();

        assert!(
            inputs.prebuilt_empty(),
            "{label}: expected prepared slot consumed"
        );
        assert!(
            ptr::eq(built.input.tape().as_ptr(), pre.tape.as_ptr()),
            "{label}: expected zero-copy tape reuse"
        );
        let expected_suffix = pre.suffix.map(ConstantSuffix::from);
        assert_eq!(geometry.suffix, expected_suffix, "{label}: suffix adoption");
        let (expected_input, _) =
            pack_for_shape(witness, committed, &reader, &shape, expected_suffix).unwrap();
        assert_eq!(
            built.input.checkpoints(),
            expected_input.checkpoints(),
            "{label}: checkpoints must match pack.rs"
        );
        assert_eq!(
            built.input.explicit(),
            expected_input.explicit(),
            "{label}: explicit bitmap must match pack.rs"
        );
        assert_eq!(
            built.input.tape(),
            expected_input.tape(),
            "{label}: tape must match pack.rs"
        );
        assert_eq!(
            built.input.patches(),
            expected_input.patches(),
            "{label}: patches must match pack.rs"
        );
        assert_eq!(
            built.input.last_next_pc(),
            expected_input.last_next_pc(),
            "{label}: final PC must match pack.rs"
        );
        assert_eq!(
            built.input, expected_input,
            "{label}: single-pass scout input must match pack.rs byte-for-byte"
        );
    }
}

// keep: (e) missing, malformed, or mismatched scout expansion inputs return typed errors instead of silently rebuilding
#[cfg(feature = "test-utils")]
#[test]
fn scout_precomputed_mismatch_returns_typed_error() {
    let mut chunks = scout_edge_and_suffix_chunks();
    let chunk1 = chunks.pop().unwrap();
    let chunk0 = chunks.pop().unwrap();
    let witness = chunk0.witness();
    let committed = chunk0.committed_bits();
    let native = native_len(witness);
    let shape = shape_with(witness, committed.len(), ample(witness));
    let layout = shape.expand_layout().unwrap();
    let code = witness.bytecode().rows();
    let origin = TraceOrigin::new(witness.layout(), code);
    let upload_bytes = fits(&shape).unwrap().upload_bytes();
    let reader = narrow(witness).reader();

    // 1. Missing precomputed input records a typed Missing error on install, commit, and expand.
    let no_pre = AssembledChunk::from(ChunkWitness {
        statement: chunk0.statement().clone(),
        witness: witness.clone(),
        snapshot_out: None,
        admission: None,
    });
    let inputs = StreamInputs::new(Arc::from(code), &origin);
    assert_eq!(
        inputs.install_scout_chunk(layout, upload_bytes, &no_pre),
        Err(ExpandInputError::Missing)
    );
    assert_eq!(
        inputs.take_prepared(no_pre.committed_bits()).unwrap_err(),
        ExpandInputError::Missing
    );
    assert_eq!(
        inputs.install_scout_chunk(layout, upload_bytes, &no_pre),
        Err(ExpandInputError::Missing)
    );
    let mut geom = Geometry::new(witness.layout(), witness.cycle_count(), native).unwrap();
    assert_eq!(
        inputs
            .take_prebuilt(
                &no_pre.committed_bits()[..native],
                &reader,
                &origin,
                &mut geom,
                layout,
                code.len(),
                upload_bytes,
            )
            .unwrap_err(),
        ExpandInputError::Missing
    );

    // 2. Malformed precomputed input (corrupted suffix on chunk 1) returns Invalid.
    let mut bad_pre = (**chunk1.precomputed_expand_input().unwrap()).clone();
    bad_pre.suffix = None;
    let w1 = chunk1.witness();
    let code1 = w1.bytecode().rows();
    let origin1 = TraceOrigin::new(w1.layout(), code1);
    let shape1 = shape_with(w1, chunk1.committed_bits().len(), ample(w1));
    let inputs1 = StreamInputs::new(Arc::from(code1), &origin1);
    assert!(matches!(
        inputs1.install_precomputed(
            shape1.expand_layout().unwrap(),
            fits(&shape1).unwrap().upload_bytes(),
            w1,
            chunk1.committed_bits(),
            chunk1.constant_tail(),
            Arc::new(bad_pre),
        ),
        Err(ExpandInputError::Invalid(_))
    ));

    // 3. Valid scout chunk bound at commit returns Mismatch on native-len or limit disagreement.
    let inputs = StreamInputs::new(Arc::from(code), &origin);
    inputs
        .install_scout_chunk(layout, upload_bytes, &chunk0)
        .unwrap();
    let prepared = inputs.take_prepared(committed).unwrap().unwrap();
    let _owner = inputs.bind_prebuilt(prepared);
    let mut geom = Geometry::new(witness.layout(), witness.cycle_count(), native).unwrap();
    assert!(matches!(
        inputs.take_prebuilt(
            &committed[..native],
            &reader,
            &origin,
            &mut geom,
            layout,
            code.len(),
            upload_bytes.saturating_sub(8),
        ),
        Err(ExpandInputError::Mismatch(_))
    ));
}

// keep: (b) equal row contents from another allocation cannot identify the reader
#[test]
fn prebuild_rejects_unpaired_rows() {
    let witness = fixture(Program::ByteCopy, mask_63(), 11);
    let shape = shape_for(&witness, ample(&witness));
    let layout = shape.expand_layout().unwrap();
    let code = witness.bytecode().rows();
    let inputs = StreamInputs::new(Arc::from(code), &TraceOrigin::new(witness.layout(), code));
    let reader = narrow(&witness).reader();
    let build = |rows| inputs.build_input(layout, layout.upload_bytes(), rows, &reader);
    let copy = Arc::from(witness.bits().as_ref());
    assert!(build(witness.bits()).is_some());
    assert!(build(&copy).is_none());
}

// keep: (b) both commit failure and oracle abandonment release input with live rows
#[test]
fn abandoned_commit_releases_prebuild() {
    let witness = fixture(Program::ByteCopy, mask_63(), 11);
    let shape = shape_for(&witness, ample(&witness));
    let layout = shape.expand_layout().unwrap();
    let code = witness.bytecode().rows();
    let inputs = StreamInputs::new(Arc::from(code), &TraceOrigin::new(witness.layout(), code));
    let rows = witness.bits();
    let before = Arc::weak_count(rows);
    for committed in [false, true] {
        inputs.prebuild(layout, layout.upload_bytes(), &witness);
        let built = inputs.take_prepared(rows).unwrap().unwrap();
        let owner = committed.then(|| inputs.bind_prebuilt(built));
        assert_eq!(Arc::weak_count(rows), before + usize::from(committed));
        drop(owner);
        assert_eq!(Arc::weak_count(rows), before);
        assert!(inputs.take_prepared(rows).unwrap().is_none());
    }
}

// keep: (c) the bulk row decode equals the layout's parity decode, for one-hot digits and for rows that store several indicators
#[test]
fn indices_decode_as_the_layout_does() {
    for (configuration, scramble) in [Configuration::RV64I, mask_63()]
        .into_iter()
        .flat_map(|configuration| [(configuration, 0), (configuration, 0x9e37_79b9_7f4a_7c15)])
    {
        let witness = fixture(Program::ByteCopy, configuration, 7);
        let layout = witness.layout();
        assert_eq!(layout.log_sheets(), 0);
        let cycles = witness.cycle_count();
        let mut rows = witness.bits().to_vec();
        for (at, word) in (1_u64..).zip(rows.as_flattened_mut()) {
            *word ^= at.wrapping_mul(scramble);
        }
        let geometry = Geometry::new(layout, cycles, rows.len()).unwrap();
        let decoded = |chunks: &[u32]| {
            let mut out = Vec::new();
            decode(chunks, HostRows(&rows, cycles), &(3..cycles), &mut out);
            out
        };
        let rows = &rows[3..];
        let defined = |index: &dyn Fn(&BitsRow) -> u64| rows.iter().map(index).collect::<Vec<_>>();
        assert_eq!(
            decoded(&geometry.bytecode),
            defined(&|row| layout.bytecode_index(row))
        );
        assert_eq!(
            decoded(&geometry.ram),
            defined(&|row| layout.ram_index(row))
        );
        assert_eq!(
            decoded(&geometry.pos),
            defined(&|row| layout.pos(row).into())
        );
    }
}

// keep: (c) over several parallel blocks, the tape holds exactly the RAM reads that differ from the latest index-0 read, segments without one included, and registers carry over without patches
#[test]
fn ram_carries_cross_segments_and_blocks() {
    let witness = fixture(Program::LongCountingLoop, Configuration::RV64I, 14);
    let mut truth = Truth::of(&witness);
    let mut rows = witness.bits().to_vec();
    let (mut tape, mut carry) = (Vec::new(), 0);
    for (cycle, words) in truth.words.iter_mut().enumerate() {
        let elsewhere = [0, 3, 8].contains(&(cycle / SEGMENT));
        let value = if cycle < 5000 { 7 } else { 22 };
        if elsewhere {
            witness
                .layout()
                .write_ram_index(&mut rows[cycle], 5)
                .unwrap();
        }
        let read = if elsewhere && cycle % 2 == 0 {
            cycle as u64
        } else {
            value
        };
        words[3] = read;
        carry = if cycle == SEGMENT { read } else { carry };
        if read != carry {
            tape.push(read);
        }
        carry = if elsewhere { carry } else { read };
    }
    let shape = shape_for(&witness, ample(&witness));
    for start in [None, Some(9 * SEGMENT + 64)] {
        let suffix = start.map(|start| ConstantSuffix {
            start,
            words: truth.words[start],
            index: truth.index[start],
        });
        let (input, _) =
            pack_for_shape(&witness, &rows, &|cycle| truth.get(cycle), &shape, suffix).unwrap();
        assert_eq!((input.tape(), input.patch_count()), (tape.as_slice(), 0));
        let checkpoints = input.checkpoints().as_chunks::<CHECKPOINT_WORDS>().0;
        let carries: Vec<_> = checkpoints[..10].iter().map(|words| words[32]).collect();
        assert_eq!(carries, [0, 7, 7, 7, 7, 22, 22, 22, 22, 22]);
    }
    rows[16000][0] ^= 1;
    let build = |tape, patches| {
        let geometry = Geometry::new(witness.layout(), witness.cycle_count(), rows.len()).unwrap();
        let statics = static_table(witness.bytecode().rows()).unwrap();
        let host = HostRows(&rows, geometry.cycles);
        let truth = |cycle| truth.get(cycle);
        ExpandInput::build(&geometry, host, statics, &truth, Limits { tape, patches }).err()
    };
    let limit = tape.len() - 1;
    assert_eq!(build(limit, usize::MAX), Some(Declined::Tape { limit }));
    assert_eq!(build(tape.len(), 0), Some(Declined::Patches { limit: 0 }));
}

// keep: (b) store-heavy continuation cuts fit expansion even above the ordinary tape limit.
#[test]
fn continuation_expands_store_heavy_cut() {
    let log_t = 8;
    let words = vec![
        asm::auipc(5, 0),
        asm::addi(5, 5, 64),
        asm::addi(3, 0, 80),
        asm::addi(4, 4, 1),
        asm::sd(5, 4, 0),
        asm::bne(4, 3, -8),
        asm::jolt_success(),
    ];
    let (_, _, witness, _) = program_words_fixture_with_facts::<WhirBits>(
        Program::ShiftXor,
        log_t,
        words,
        0,
        ProgramMode::Committed,
        Configuration::RV64I,
    );
    let bytecode_rows = witness.bytecode().rows().len();
    let expand = ExpandCapacity::for_trace(log_t.into(), false, bytecode_rows);
    let truth = Truth::of(&witness);
    let rows = witness.bits();
    let geometry = Geometry::new(witness.layout(), witness.cycle_count(), rows.len()).unwrap();
    assert!(matches!(
        ExpandInput::build(
            &geometry,
            HostRows(rows, geometry.cycles),
            static_table(witness.bytecode().rows()).unwrap(),
            &|cycle| truth.get(cycle),
            Limits {
                tape: expand.tape,
                patches: expand.patches,
            },
        ),
        Err(Declined::Tape { limit }) if limit == expand.tape
    ));
    let capacity = ExpandCapacity::for_continuation_fixture(log_t.into(), false, bytecode_rows);
    let shape = shape_for(&witness, capacity);
    let (input, _) =
        pack_for_shape(&witness, rows, &|cycle| truth.get(cycle), &shape, None).unwrap();
    assert!(input.tape().len() > expand.tape);
    assert_eq!(input.patch_count(), 0);
}

// keep: (e) the tape and patch capacities bound the item counts exactly, zero included: the builder stops before passing them and the launch ignores the padded allocations
#[test]
fn capacities_bound_the_tape_and_patches_exactly() {
    let witness = fixture(Program::ByteCopy, Configuration::RV64I, 9);
    let truth = Truth::of(&witness);
    let mut rows = witness.bits().to_vec();
    rows[5][0] ^= 1 << 7;
    let with = |tape, patches| ExpandCapacity {
        tape,
        patches,
        ..ample(&witness)
    };
    let run = |capacity| {
        pack_for_shape(
            &witness,
            &rows,
            &|cycle| truth.get(cycle),
            &shape_for(&witness, capacity),
            None,
        )
    };
    let (full, _) = run(ample(&witness)).unwrap();
    let (tape, patches) = (full.tape().len(), full.patch_count());
    assert!(tape > 0 && patches > 0);
    assert!(run(with(tape, patches)).is_some());
    assert!(run(with(tape - 1, patches)).is_none());
    assert!(run(with(tape, patches - 1)).is_none());

    let geometry = Geometry::new(witness.layout(), witness.cycle_count(), rows.len()).unwrap();
    let build = |tape, patches| {
        let statics = static_table(witness.bytecode().rows()).unwrap();
        let truth = |cycle| truth.get(cycle);
        let host = HostRows(&rows, geometry.cycles);
        ExpandInput::build(&geometry, host, statics, &truth, Limits { tape, patches })
    };
    assert_eq!(build(tape, patches).as_ref(), Ok(&full));
    let limit = tape - 1;
    assert_eq!(build(limit, patches), Err(Declined::Tape { limit }));
    let limit = patches - 1;
    assert_eq!(build(tape, limit), Err(Declined::Patches { limit }));

    let launches = |capacity, input: &ExpandInput| {
        let shape = shape_for(&witness, capacity);
        let plan = fits(&shape).unwrap();
        let at = whir::rows_offset(&plan, rows.len()).unwrap();
        let layout = shape.expand_layout().unwrap();
        layout.launch(&plan, at, geometry.clone(), input).is_some()
    };
    let one_word = full.with_tape_and_patches(full.tape()[..1].to_vec(), Vec::new());
    assert!(!launches(with(0, 0), &one_word) && launches(with(1, 0), &one_word));
    let one_patch = full.with_tape_and_patches(Vec::new(), full.patches()[..2].to_vec());
    assert!(!launches(with(0, 0), &one_patch) && launches(with(0, 1), &one_patch));
}

// keep: (e) the expanded trace is not Clone, so no handle to its tables outlives the session's lock into the opening, which may reuse their memory
#[test]
fn expanded_trace_handles_cannot_be_cloned() {
    trait Unique<Marker> {
        const UNIQUE: () = ();
    }
    impl<T> Unique<()> for T {}
    impl<T: Clone> Unique<u8> for T {}
    let () = <ExpandedTrace as Unique<_>>::UNIQUE;
}

// keep: (a) the kernel arguments carry the placed addresses, chunk tables and grid sizes
#[test]
fn arguments_carry_the_launch() {
    let witness = fixture(Program::CountingLoop, Configuration::RV64I, 11);
    let truth = Truth::of(&witness);
    let shape = shape_for(&witness, ample(&witness));
    let (_, launch) = pack_for_shape(
        &witness,
        witness.bits(),
        &|cycle| truth.get(cycle),
        &shape,
        None,
    )
    .unwrap();
    let base = 1 << 40;
    let args = launch.args(base).unwrap();
    let offsets = &launch.offsets;
    assert_eq!(args.rows, base + offsets.rows);
    assert_eq!(args.tape, base + offsets.tape);
    assert_eq!(args.index, base + offsets.index);
    let placed: Vec<u64> = offsets.words[..6]
        .iter()
        .map(|offset| base + offset)
        .collect();
    assert_eq!(args.words[..6], placed[..]);
    assert_eq!(args.words[6..], [0, 0]);
    assert_eq!(
        (args.cycles, args.segment, args.word_count),
        (2048, 1024, 6)
    );
    assert_eq!((args.blocks, args.patch_blocks), (1, 0));
    let geometry = &launch.geometry;
    assert_eq!(args.bytecode_chunks as usize, geometry.bytecode.len());
    assert_eq!(
        &args.bytecode[..geometry.bytecode.len()],
        &geometry.bytecode[..]
    );
    assert_eq!(&args.ram[..geometry.ram.len()], &geometry.ram[..]);
    assert!(geometry.bytecode.len() <= MAX_CHUNKS);
    assert_eq!(args.statics_rows as usize, witness.bytecode().rows().len());
    let patched = ExpandLaunch {
        patch_count: 257,
        ..launch
    };
    assert_eq!(patched.args(base).unwrap().patch_blocks, 2);
}

fn committed(log_t: u32, records: Option<u32>) -> Shape {
    let commit = CheckedCommitShape::trace(
        BitsGeometry {
            log_rows: log_t as usize,
        },
        ParameterSet::trace(1).unwrap(),
        TraceOpening::Public,
    )
    .unwrap();
    let domains = records.map_or(Vec::new(), |shift| vec![log_t - shift]);
    let mut shape = Shape::new(log_t, 1, domains);
    shape.commit(&commit).unwrap();
    shape.outer(1 << (log_t - 12)).unwrap();
    shape
}

fn region(plan: &ArenaPlan, name: &str) -> u64 {
    plan.regions()
        .iter()
        .find(|(region, _)| region.name == name)
        .unwrap()
        .0
        .bytes
}

// keep: (a) at log T 26 the declared expansion replaces its estimate and the RV64I and mask-63 plans fit the device
#[test]
fn declared_expansion_fits_at_log_t_26() {
    let log_t = 26;
    for (name, records, zicclsm, words) in [("rv64i", None, false, 6), ("mask63", Some(2), true, 8)]
    {
        let mut shape = committed(log_t, records);
        let estimated = fits(&shape).unwrap();
        assert_eq!(region(&estimated, "trace.expand"), 68 << log_t, "{name}");
        shape
            .expand(ExpandCapacity::for_trace(log_t, zicclsm, 1 << 16))
            .unwrap();
        let plan = fits(&shape).unwrap();
        let layout = shape.expand_layout().unwrap();
        assert_eq!(region(&plan, "trace.expand"), 0, "{name}");
        assert_eq!(
            layout.resident_bytes(),
            (words * 8 + 4) << log_t,
            "{name}: resident words and index"
        );
        assert!(plan.bytes() <= DEVICE_BYTES, "{name}: {}", plan.bytes());
        let inputs = layout.bytes() - layout.resident_bytes();
        assert!(inputs < 160 << 20, "{name}: {inputs}");
        assert!(plan.bytes() <= estimated.bytes() + inputs, "{name}");
        let lens = layout.capacity().input_lens(1 << log_t).unwrap();
        assert!(
            lens.iter().all(|&len| len * 8 <= plan.upload_bytes()),
            "{name}"
        );
    }
}

// keep: (b) widening an expansion input also widens the pinned upload slot
#[test]
fn larger_tape_fits_the_planned_upload_slot() {
    let log_t = 18;
    let capacity = ExpandCapacity {
        tape: 1 << (log_t - 1),
        ..ExpandCapacity::for_trace(log_t, false, 64)
    };
    let mut shape = bare(log_t);
    shape.expand(capacity).unwrap();
    let plan = fits(&shape).unwrap();
    assert_eq!(plan.upload_bytes(), capacity.tape * size_of::<u64>());
}

fn bare(log_t: u32) -> Shape {
    Shape::new(log_t, 1, Vec::new())
}

// keep: (e) a shape declares expansion once, and a failed declaration withdraws its tables
#[test]
fn expansion_declares_once_and_failures_withdraw() {
    let capacity = ExpandCapacity::for_trace(12, false, 64);
    let mut shape = bare(12);
    shape.expand(capacity).unwrap();
    let declared = fits(&shape).unwrap();
    assert_eq!(shape.expand(capacity), Err(ExpandRefusal::Declared));
    assert_eq!(fits(&shape).unwrap().tables, declared.tables);

    let mut shape = bare(12);
    let huge = ExpandCapacity {
        patches: usize::MAX / 4,
        ..capacity
    };
    assert!(matches!(shape.expand(huge), Err(ExpandRefusal::Plan(_))));
    assert!(shape.expand_layout().is_none());
    assert_eq!(
        fits(&shape).unwrap().tables,
        fits(&bare(12)).unwrap().tables
    );
    shape.expand(capacity).unwrap();
    assert_eq!(fits(&shape).unwrap().tables, declared.tables);
    assert_eq!(
        shape.expand_bytes(),
        Some(shape.expand_layout().unwrap().bytes())
    );
}

#[cfg(feature = "cuda")]
fn device_expansion(
    witness: &BinaryJoltWitness,
    rows: &[BitsRow],
    truth: &Truth,
    use_suffix: bool,
) -> (Vec<Vec<u64>>, Vec<u32>) {
    use crate::CudaBackend;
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

#[cfg(all(feature = "cuda", feature = "test-utils"))]
fn device_expansion_scout_chunk(chunk: &AssembledChunk) -> (Vec<Vec<u64>>, Vec<u32>) {
    use crate::CudaBackend;

    let witness = chunk.witness();
    let committed = chunk.committed_bits();
    let native = native_len(witness);
    let mut shape = shape_with(witness, committed.len(), ample(witness));
    let ram_trace = shape.declare_memory_trace().unwrap();
    let backend = CudaBackend::new(0, &shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let ctx = session.context();
    let layout = shape.expand_layout().unwrap();
    let code = witness.bytecode().rows();
    let origin = TraceOrigin::new(witness.layout(), code);
    let stream = Arc::new(StreamInputs::new(Arc::from(code), &origin));
    stream
        .install_scout_chunk(layout, ctx.device().plan.upload_bytes(), chunk)
        .unwrap();
    let prepared = stream.take_prepared(committed).unwrap().unwrap();
    let _owner = stream.bind_prebuilt(prepared);

    let offset = whir::rows_offset(&ctx.device().plan, committed.len()).unwrap();
    let claimed = whir::stage_rows(ctx, offset, committed.len(), committed.as_flattened()).unwrap();
    let trace = narrow(witness);
    let state = BinaryProofState::for_witness(trace).unwrap();
    let reader = state.cycle_reader(trace.plane_view()).unwrap();
    let pre = chunk.precomputed_expand_input().unwrap();
    if pre.suffix.is_some() {
        let poison = vec![F128::from_raw(u128::MAX); witness.cycle_count() / 2];
        drop(DeviceTable::from_host(ctx, ram_trace, &poison).unwrap());
    }
    let source = ExpandSource {
        layout: witness.layout(),
        bytecode: code,
        rows: &committed[..native],
        claim: claimed.share(),
        cycles: witness.cycle_count(),
        ram_trace: Some(ram_trace),
        truth: &reader,
        suffix: ConstantSuffix::of_reader(&reader, witness.cycle_count()),
    };
    let expanded = expand(ctx, layout, source, Some(&stream)).unwrap().unwrap();
    assert!(stream.prebuilt_empty(), "expected prepared scout input hit");
    assert_eq!(
        expanded.constant_suffix(),
        pre.suffix.map(|suffix| suffix.start)
    );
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

// keep: (a) device expansion matches CPU words, bytecode indices and RAM inputs for single-cut nodes and real scout chunks (edge cases, growth sheets, short suffixes)
#[cfg(feature = "cuda")]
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

    #[cfg(feature = "test-utils")]
    {
        let mut chunks = scout_edge_and_suffix_chunks();
        assert_eq!(chunks.len(), 2);
        let chunk1 = chunks.pop().unwrap();
        let chunk0 = chunks.pop().unwrap();
        let growth = scout_growth_chunk();
        let (cross_task, _) = scout_cross_task_chunk();
        for (label, chunk) in [
            ("scout.chunk0", &chunk0),
            ("scout.chunk1.suffix", &chunk1),
            ("scout.growth", &growth),
            ("scout.cross_task", &cross_task),
        ] {
            let truth = Truth::of(chunk.witness());
            let (words, index) = device_expansion_scout_chunk(chunk);
            assert_eq!(words.len(), MAX_WORDS, "{label}: expected 8 Zicclsm words");
            for (word, values) in words.iter().enumerate() {
                for (cycle, &value) in values.iter().enumerate() {
                    assert_eq!(
                        value, truth.words[cycle][word],
                        "{label}: word {word} cycle {cycle}"
                    );
                }
            }
            assert_eq!(index, truth.index, "{label}");
        }
    }
}

#[cfg(feature = "test-utils")]
struct ZicclsmLoopFixture {
    layout: Layout,
    bytecode: Bytecode,
    facts: Vec<CycleFacts>,
    bits: Vec<u64>,
    replay: Vec<u64>,
}

#[cfg(feature = "test-utils")]
fn zicclsm_looping(iterations: u64) -> ZicclsmLoopFixture {
    use binary_jolt_arith::BitsBuilder;
    use binary_jolt_isa::{decode_instruction, SecondWord, SourceTraceRow};
    use binary_jolt_prover::test_programs::{asm, interp::Machine};
    use binary_jolt_trace::adapt_with_second_words;
    use common::jolt_device::{MemoryConfig, MemoryLayout};
    use jolt_riscv::{
        RamAccess, RamRead, RamWrite, RegisterRead, RegisterState, RegisterWrite, JOLT_SUCCESS_WORD,
    };

    const BASE: u64 = 0x1000;
    let config = Configuration::RV64I.with(Addon::Zicclsm);
    let raw = vec![
        asm::ld(10, 5, 0),
        asm::sw(5, 6, 2),
        asm::lhu(11, 5, 5),
        asm::sd(5, 7, 9),
        asm::lw(6, 5, 11),
        asm::addi(5, 5, 3),
        asm::addi(9, 9, -1),
        asm::bne(9, 0, -28),
        JOLT_SUCCESS_WORD,
    ];
    let mut registers = [0u64; 32];
    for &(reg, val) in &[
        (5usize, 1u64),
        (6, 0xf0e1_d2c3_b4a5_9687),
        (7, 0x7869_5a4b_3c2d_1e0f),
        (9, iterations),
        (10, 0x0123_4567_89ab_cdef),
        (11, 0x1111_2222_3333_4444),
    ] {
        registers[reg] = val;
    }
    let layout = Layout::new_with_configuration(11, 8, 0, config).unwrap();
    let program: Vec<_> = raw
        .iter()
        .enumerate()
        .map(|(i, &word)| (BASE + 4 * i as u64, word))
        .collect();
    let sources: Vec<_> = program
        .iter()
        .map(|&(pc, w)| decode_instruction(w, pc, false, &config.source_profile()).unwrap())
        .collect();
    let bytecode = Bytecode::preprocess(&sources, &layout).unwrap();
    let initial_ram: Vec<_> = (0..8u64)
        .map(|i| {
            let word = u64::from_le_bytes(std::array::from_fn(|b| {
                (0x11 + 8 * (i % 28) + b as u64) as u8
            }));
            (i, word)
        })
        .collect();
    let mut machine = Machine::new(&program, BASE, 0, 8, 256)
        .unwrap()
        .with_misaligned_accesses();
    for (i, &v) in registers.iter().enumerate().skip(1) {
        machine.set_register(i as u8, v).unwrap();
    }
    for &(index, word) in &initial_ram {
        machine.set_ram_word(index, word).unwrap();
    }
    let mut rows = Vec::new();
    let mut second_words = Vec::new();
    loop {
        let pc = machine.pc();
        let index = ((pc - BASE) / 4) as usize;
        if raw[index] == JOLT_SUCCESS_WORD {
            break;
        }
        let before = *machine.registers();
        let row = &bytecode.decoded_rows()[index];
        let store = row.variant.unwrap().is_store();
        let (record, straddle) = machine.step_with_straddle().unwrap();
        let after = *machine.registers();
        let access = record.access.map_or(RamAccess::NoOp, |access| {
            if let Some(second) = straddle {
                second_words.push(SecondWord {
                    row: rows.len() as u64,
                    pre_value: second.before,
                    post_value: second.after,
                });
            }
            let address = 8 * access.word_index;
            if access.is_store {
                RamAccess::Write(RamWrite {
                    address,
                    pre_value: access.word_before,
                    post_value: access.word_after,
                })
            } else {
                RamAccess::Read(RamRead {
                    address,
                    value: access.word_before,
                })
            }
        });
        let read = |register: u8| RegisterRead {
            register,
            value: before[usize::from(register)],
        };
        let rd = usize::from(row.rd);
        rows.push(SourceTraceRow::new(
            index as u32,
            pc,
            record.next_pc,
            RegisterState {
                rs1: Some(read(row.rs1)),
                rs2: Some(read(row.rs2)),
                rd: Some(RegisterWrite {
                    register: row.rd,
                    pre_value: before[rd],
                    post_value: if store { before[rd] } else { after[rd] },
                }),
            },
            access,
        ));
    }
    let memory = MemoryLayout::try_new(&MemoryConfig {
        program_size: Some(0),
        ..MemoryConfig::default()
    })
    .unwrap();
    let execution =
        adapt_with_second_words(&bytecode, &initial_ram, &memory, BASE, &rows, &second_words)
            .unwrap();
    let t = execution.facts.len();
    let builder = BitsBuilder::new(&layout, &bytecode).unwrap();
    let mut x = registers;
    x[0] = 0;
    let mut ram = vec![0_u64; 1 << layout.log_K_ram()];
    for &(index, word) in &initial_ram {
        ram[index as usize] = word;
    }
    let mut replay = vec![0_u64; 6 * t];
    let mut bits = Vec::new();
    let mut straddles = execution.straddles.iter().peekable();
    for (i, fact) in execution.facts.iter().enumerate() {
        let row = &bytecode.rows()[fact.bytecode_index as usize];
        let variant = row.variant.unwrap();
        let (sheet, _) = builder.bits_row_with_parts(fact, 0).unwrap();
        let (rs1, rs2, rd) = (
            usize::from(row.rs1),
            usize::from(row.rs2),
            usize::from(row.rd),
        );
        let index = if variant.access().is_some() {
            fact.ram_word_index as usize
        } else {
            0
        };
        let inc = fact.increment(variant);
        for (k, &value) in [x[rs1], x[rs2], x[rd], ram[index], fact.next_pc, inc]
            .iter()
            .enumerate()
        {
            replay[k * t + i] = value;
        }
        if let Some(event) = straddles.next_if(|event| event.cycle == i) {
            if let Some(deltas) = &event.words.xor_deltas {
                for (word, delta) in ram[index..index + 2].iter_mut().zip(deltas) {
                    *word ^= delta;
                }
            } else if rd != 0 {
                x[rd] ^= inc;
            }
        } else if variant.is_store() {
            ram[index] ^= inc;
        } else if rd != 0 {
            x[rd] ^= inc;
        }
        bits.extend(sheet);
    }
    ZicclsmLoopFixture {
        layout,
        bytecode,
        facts: execution.facts,
        bits,
        replay,
    }
}

// keep: (b) zero patch capacity exposes faulty warp and segment lookback on the raw device path.
#[cfg(feature = "test-utils")]
#[test]
#[cfg_attr(
    feature = "cuda",
    ignore = "requires native CUDA; selected by the native inventory"
)]
fn zicclsm_raw_delays_need_no_patches() {
    let case = zicclsm_looping(400);
    let t = case.facts.len();
    let rows = case.bits.as_chunks::<4>().0;
    let mut shape = Shape::new(t.ilog2(), 1, Vec::new());
    shape
        .expand(ExpandCapacity {
            zicclsm: true,
            bytecode_rows: case.bytecode.rows().len(),
            tape: t,
            patches: 0,
        })
        .unwrap();
    let truth = |i: usize| {
        let address = i.checked_sub(1).map_or(0, |j| {
            (case.layout.ram_index(&rows[j]) << 3) ^ u64::from(case.layout.pos(&rows[j]) & 7)
        });
        let ft2 = i.checked_sub(2).map_or(0, |j| {
            case.bytecode.rows()[case.facts[j].bytecode_index as usize].fall_through_pc
        });
        Some(std::array::from_fn::<_, 8, _>(|k| match k {
            6 => address,
            7 => ft2,
            _ => case.replay[k * t + i],
        }))
    };
    {
        let geometry = Geometry::new(&case.layout, t, rows.len()).unwrap();
        let input = ExpandInput::build(
            &geometry,
            HostRows(rows, t),
            static_table(case.bytecode.rows()).unwrap(),
            &truth,
            Limits {
                tape: t,
                patches: 0,
            },
        )
        .unwrap();
        assert_eq!(input.patch_count(), 0);
    }
    #[cfg(feature = "cuda")]
    {
        use crate::CudaBackend;
        let backend = CudaBackend::new(0, &shape).unwrap();
        let session = backend.session(&shape).unwrap();
        let ctx = session.context();
        let offset = whir::rows_offset(&ctx.device().plan, t).unwrap();
        let claimed = whir::stage_rows(ctx, offset, t, &case.bits).unwrap();
        let trace = expand(
            ctx,
            shape.expand_layout().unwrap(),
            ExpandSource {
                layout: &case.layout,
                bytecode: case.bytecode.rows(),
                rows,
                claim: claimed.share(),
                cycles: t,
                ram_trace: None,
                truth: &truth,
                suffix: None,
            },
            None,
        )
        .unwrap()
        .unwrap();
        let columns: Vec<_> = trace
            .words
            .iter()
            .map(|table| table.to_host().unwrap())
            .collect();
        assert_eq!(columns.len(), 8);
        for (k, values) in columns.iter().enumerate() {
            assert_eq!(values.len(), t);
            for (i, &value) in values.iter().enumerate() {
                assert_eq!(value, truth(i).unwrap()[k], "cycle {i} word {k}");
            }
        }
    }
}

// keep: (a) descriptor-only stream expansion bounds cover full-cycle tapes, padding seams, and GfMultiply pair writes
#[test]
fn stream_descriptor_bound_covers_canonical_and_gf_cuts() {
    use binary_jolt_verifier::key::FamilyEntry;

    let configuration = mask_63();
    let layout = Layout::new_with_configuration(16, 20, 0, configuration).unwrap();
    let empty = FamilyDescriptor::new(&layout, 26, &[], &[]).unwrap();
    let stream = ExpandCapacity::for_stream_descriptors(26, true, 1 << 16, &[&empty]);
    assert_eq!(stream.tape, 1 << 26);
    assert_eq!(stream.patches, 1);
    for tape in [21_547_322, 24_560_759] {
        assert!(stream.holds(ExpandCapacity {
            zicclsm: true,
            bytecode_rows: 1 << 16,
            tape,
            patches: 0,
        }));
    }

    let entries = FamilyEntry::of(configuration);
    let exponents: Vec<u8> = FamilyEntry::exponent_slots(&entries)
        .map(|(entry, _)| {
            if entry.kind == FamilyKind::GfMultiply.code() {
                2
            } else {
                0
            }
        })
        .collect();
    let gf_cut = FamilyDescriptor::new(&layout, 12, &entries, &exponents).unwrap();
    let with_gf = ExpandCapacity::for_stream_descriptors(12, true, 64, &[&gf_cut]);
    assert_eq!(with_gf.tape, 1 << 12);
    assert_eq!(with_gf.patches, 1 + 2 * 3 * (SEGMENT - 1));
    assert_eq!(
        ExpandCapacity::for_trace(12, true, 64).covering(with_gf),
        with_gf
    );
}

#[cfg(feature = "test-utils")]
fn strict_release_fixture() -> (Shape, BinaryJoltWitness) {
    use binary_jolt_arith::integer::MOpcode;
    use binary_jolt_prover::prover::{admit_resident_statement, ResidentAdmissionSpec};
    use binary_jolt_trace::trace_adapt;
    use binary_jolt_verifier::bitz::bigint::BigintHeader;
    use binary_jolt_verifier::statement::CheckedInputs;
    use binary_jolt_verifier::HashSuite;

    use crate::capability::RELEASE_CONFIGURATION;
    use crate::device::StrictReleaseCapacities;

    let row = rows::scoped_eth_block_for(RELEASE_CONFIGURATION, HashSuite::Sha3_256).unwrap();
    let admission = Admission::admit(DescriptorPolicy::release(), &row.encode()).unwrap();
    let words = [asm::addi(10, 0, 7), asm::jolt_success()];
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let memory = MemoryConfig {
        max_input_size: 8,
        max_output_size: 8,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 8,
        stack_size: 4096,
        heap_size: 0x4000,
        program_size: Some(4096),
    };
    let (pre, admitted) = ProverPreprocessing::<WhirBits>::new_advice_descriptor(
        &elf,
        memory,
        DecodeMode::Strict,
        (),
        true,
        RELEASE_CONFIGURATION,
        &admission,
    )
    .unwrap();
    let entry_pc = admitted.image().entry_address;
    let mut out = trace_adapt(
        &elf,
        &[],
        &admitted.memory_config(),
        DecodeMode::Strict,
        pre.bytecode(),
        &pre.image(),
        entry_pc,
    )
    .unwrap();
    let stall = *out.trace.facts.last().unwrap();
    out.trace
        .facts
        .resize(out.trace.facts.len().max(256), stall);
    let statement = Statement {
        continuation: None,
        device: out.device,
    };
    let log_t = out.trace.log_T();
    let final_pc = out.trace.final_pc();
    let base_checked = CheckedInputs::of_statement(
        &pre,
        &statement,
        TraceExponent::try_from(u64::from(log_t)).unwrap(),
        out.trace.log_K_ram,
        final_pc,
    )
    .unwrap();
    let witness = BinaryJoltWitness::from_captured_facts(
        base_checked.layout().clone(),
        pre.statics().bytecode.clone(),
        &out.trace.facts,
        pre.initial_ram(&base_checked),
        &statement.device.memory_layout,
        &out.trace.ports,
        &out.trace.straddles,
        out.trace.precompile_records,
        None,
    )
    .unwrap();
    let checked = admit_resident_statement(
        &pre,
        ResidentAdmissionSpec {
            statement: &statement,
            log_T: TraceExponent::try_from(u64::from(log_t)).unwrap(),
            log_K_ram: out.trace.log_K_ram,
            exponents: &[0; 8],
            final_pc,
            integer_counts: None,
            bigint_header: Some(BigintHeader {
                integer_counts: [0; MOpcode::ALL.len()],
                counts: [0; 10],
            }),
            require_release_policy: true,
        },
    )
    .unwrap();
    let geometry = BitsGeometry {
        log_rows: checked.families().placement().log_rows(),
    };
    let commit =
        CheckedCommitShape::trace(geometry, ParameterSet::default(), checked.trace_opening())
            .unwrap()
            .with_hash_suite(pre.hash_suite());
    let capacities = StrictReleaseCapacities::from_checked(&checked).unwrap();
    let shape = Shape::strict_release(
        &pre,
        &checked,
        &commit,
        ample(&witness),
        64,
        capacities,
        true,
    )
    .unwrap();
    (shape, witness)
}

// keep: (e) strict-release ingress returns a typed stage error when compact ingress is unavailable rather than uploading verbatim rows
#[cfg(all(feature = "cuda", feature = "test-utils"))]
#[test]
#[ignore = "requires native CUDA; selected by the native inventory"]
fn strict_release_ingress_rejects_missing_compact_inputs() {
    use binary_jolt_prover::prover::TraceRows;

    use crate::CudaBackend;

    let (shape, witness) = strict_release_fixture();
    let backend = CudaBackend::new(0, &shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let err = session
        .stage_ingress_compact(TraceRows::Host(witness.bits()), None, &[])
        .err()
        .unwrap();
    assert!(
        matches!(
            err,
            BinaryJoltProverError::Device(ref inner)
                if inner.downcast_ref::<CapabilityMiss>()
                    == Some(&CapabilityMiss::Stage { stage: "ingress" })
        ),
        "unexpected error: {err}"
    );
}

// keep: (c) commit-staged expansion inputs stay disjoint from WHIR commit regions
#[cfg(feature = "test-utils")]
#[test]
fn commit_staged_expansion_inputs_stay_disjoint() {
    let (shape, _witness) = strict_release_fixture();
    let layout = shape.expand_layout().unwrap();
    assert!(layout.can_stage_at_commit());

    let plan = fits(&shape).unwrap();
    let commit_regions: Vec<_> = plan
        .regions()
        .iter()
        .filter(|(region, _)| region.bytes != 0 && region.first <= COMMIT && COMMIT <= region.last)
        .map(|&(region, offset)| (offset, offset + region.bytes))
        .collect();
    for id in layout.inputs.into_iter().skip(1) {
        let table = &plan.tables[id.index];
        let start = table.offset;
        let end = start + table.len as u64 * 8;
        for &(r_start, r_end) in &commit_regions {
            assert!(end <= r_start || r_end <= start);
        }
    }
}
