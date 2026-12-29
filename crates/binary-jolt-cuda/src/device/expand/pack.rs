//! Compact trace-expansion inputs for `cuda/device/expand.cu`: zero-copy
//! wrapping of single-pass [`PrecomputedExpandInput`] from continuation
//! expansion, and one host packer for single-cut witnesses.

use std::mem::MaybeUninit;
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use binary_jolt_arith::bytecode::BytecodeRow;
use binary_jolt_arith::{BitsRow, Chunk, Layout, SHEET_COLUMNS};
use binary_jolt_pcs::advise_large_buffer;
use binary_jolt_prover::continuation::{PrecomputedConstantSuffix, PrecomputedExpandInput};
use rayon::prelude::*;
use thiserror::Error;

/// Cycles one warp expands in order.
pub(crate) const SEGMENT: usize = 1024;
/// Architectural registers; every configuration selects 5-bit registers.
pub(crate) const REGISTERS: usize = 32;
/// A checkpoint: the registers, the word-0 carry and the tape offset.
pub(crate) const CHECKPOINT_WORDS: usize = REGISTERS + 2;
/// A static row: `pc`, the fall-through PC and `rs1 | rs2 << 8 | rd << 16 | store << 24`.
pub(crate) const STATIC_WORDS: usize = 3;
/// The trace words of a Zicclsm trace: six replay words and two delayed words.
pub(crate) const MAX_WORDS: usize = 8;
/// The trace words of every other configuration.
pub(crate) const BASE_WORDS: usize = 6;
/// The compact input tables.
pub(crate) const INPUTS: usize = 5;
/// The most chunks of one read-address index (`binary_jolt_arith::layout::MAX_CHUNKS`).
pub(crate) const MAX_CHUNKS: usize = 12;

const RAM_READ: usize = 3;
const NEXT_PC: usize = 4;
const INC: usize = 5;
const PREV_ADDRESS: usize = 6;
const PREV_FT2: usize = 7;

/// Segments that one parallel task packs in order.
const BLOCK_SEGMENTS: usize = 8;

/// Why the packer declines a trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub(crate) enum Declined {
    #[error("the rows hold {rows} rows, fewer than {cycles} cycles on {sheets} sheets")]
    Rows {
        rows: usize,
        cycles: usize,
        sheets: usize,
    },
    #[error("the layout has more read-address chunks than the kernel decodes")]
    Chunks,
    #[error("bytecode row {row} selects a register outside the 32 architectural ones")]
    Register { row: usize },
    #[error("the CPU trace has no words for cycle {cycle}")]
    Truth { cycle: usize },
    #[error("the trace reads more than {limit} RAM words off the tape")]
    Tape { limit: usize },
    #[error("the trace needs more than {limit} patches")]
    Patches { limit: usize },
}

/// Tape and patch bounds enforced while packing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Limits {
    pub tape: usize,
    pub patches: usize,
}

struct Budget {
    limits: Limits,
    tape: AtomicUsize,
    patches: AtomicUsize,
}

impl Budget {
    fn new(limits: Limits) -> Self {
        Self {
            limits,
            tape: AtomicUsize::new(0),
            patches: AtomicUsize::new(0),
        }
    }

    fn check(&self, tape: usize, patches: usize) -> Result<(), Declined> {
        if tape > self.limits.tape {
            Err(Declined::Tape {
                limit: self.limits.tape,
            })
        } else if patches > self.limits.patches {
            Err(Declined::Patches {
                limit: self.limits.patches,
            })
        } else {
            Ok(())
        }
    }

    fn spend(&self, tape: usize, patches: usize) -> Result<(), Declined> {
        let tape = self.tape.fetch_add(tape, Ordering::Relaxed) + tape;
        let patches = self.patches.fetch_add(patches, Ordering::Relaxed) + patches;
        self.check(tape, patches)
    }
}

/// The read-address geometry and trace extent of one expansion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Geometry {
    pub cycles: usize,
    pub sheets: usize,
    pub words: usize,
    /// Chunks packed as `start | bits << 16`, lowest digit first.
    pub bytecode: Vec<u32>,
    pub ram: Vec<u32>,
    pub pos: [u32; 2],
    pub suffix: Option<ConstantSuffix>,
}

/// A suffix whose bytecode index and expanded words repeat, including shifted reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ConstantSuffix {
    pub start: usize,
    pub index: u32,
    pub words: [u64; MAX_WORDS],
}

impl From<PrecomputedConstantSuffix> for ConstantSuffix {
    fn from(value: PrecomputedConstantSuffix) -> Self {
        Self {
            start: value.start,
            index: value.index,
            words: value.words,
        }
    }
}

fn packed(chunk: Chunk) -> u32 {
    u32::from(chunk.start()) | u32::from(chunk.bits()) << 16
}

impl Geometry {
    pub(crate) fn new(layout: &Layout, cycles: usize, rows: usize) -> Result<Self, Declined> {
        let sheets = 1_usize << layout.log_sheets();
        if cycles == 0
            || cycles
                .checked_mul(sheets)
                .is_none_or(|native| native > rows)
        {
            return Err(Declined::Rows {
                rows,
                cycles,
                sheets,
            });
        }
        let (bytecode, ram) = (layout.bytecode_ra(), layout.ram_ra());
        if bytecode.len() > MAX_CHUNKS || ram.len() > MAX_CHUNKS {
            return Err(Declined::Chunks);
        }
        let [low, high] = layout.pos_ra();
        Ok(Self {
            cycles,
            sheets,
            words: if layout.configuration().zicclsm() {
                MAX_WORDS
            } else {
                BASE_WORDS
            },
            bytecode: bytecode.iter().copied().map(packed).collect(),
            ram: ram.iter().copied().map(packed).collect(),
            pos: [packed(low), packed(high)],
            suffix: None,
        })
    }

    pub(crate) fn prefix(&self) -> usize {
        self.suffix.map_or(self.cycles, |suffix| suffix.start)
    }

    pub(crate) fn segment(&self) -> usize {
        SEGMENT.min(self.cycles)
    }

    pub(crate) fn segments(&self) -> usize {
        self.prefix().div_ceil(self.segment())
    }
}

/// Sheet-major committed rows and the trace's cycle count.
#[derive(Clone, Copy)]
pub(crate) struct HostRows<'a>(pub &'a [BitsRow], pub usize);

impl<'a> HostRows<'a> {
    fn sheet(self, sheet: usize, cycles: &Range<usize>) -> &'a [BitsRow] {
        let base = sheet * self.1;
        self.0
            .get(base + cycles.start..base + cycles.end)
            .unwrap_or_default()
    }
}

/// The CPU's trace words, in [`crate::device::expand`] word order.
pub(crate) trait CpuWords: Sync {
    fn canonical_rows(&self, _rows: &[BitsRow]) -> bool {
        false
    }

    fn fill(&self, first: usize, out: &mut [[u64; MAX_WORDS]]) -> Result<(), usize>;

    fn base_columns(
        &self,
        _first: usize,
        _len: usize,
    ) -> Option<Result<[&[u64]; BASE_WORDS], usize>> {
        None
    }

    fn replay_inputs(
        &self,
        _rows: HostRows<'_>,
        _near: &Range<usize>,
        _cycles: &Range<usize>,
        _out: &mut Indices,
        _delayed: bool,
    ) -> Option<&[u64]> {
        None
    }
}

#[cfg(test)]
impl<F: Fn(usize) -> Option<[u64; MAX_WORDS]> + Sync> CpuWords for F {
    fn fill(&self, first: usize, out: &mut [[u64; MAX_WORDS]]) -> Result<(), usize> {
        for (cycle, words) in (first..).zip(out) {
            *words = self(cycle).ok_or(cycle)?;
        }
        Ok(())
    }
}

fn digit(stored: u64) -> u64 {
    let (mut xor, mut rest) = (0, stored);
    while rest != 0 {
        xor ^= u64::from(rest.trailing_zeros()) + 1;
        rest &= rest - 1;
    }
    xor
}

fn add_digits<const PARITY: bool>(
    chunk: u32,
    from: u32,
    rows: &[BitsRow],
    out: &mut [u64],
) -> bool {
    let column = (chunk & 0xffff) as usize % SHEET_COLUMNS;
    let indicators = (1_u64 << ((1_u32 << (chunk >> 16)) - 1)) - 1;
    let (word, offset) = (column / 64, (column % 64) as u32);
    let spill = indicators.leading_zeros() < offset;
    let mut several = 0;
    let stored = |row: &BitsRow| {
        let low = row[word] >> offset;
        let high = if spill {
            row[word + 1] << (64 - offset)
        } else {
            0
        };
        (low | high) & indicators
    };
    for (out, stored) in out.iter_mut().zip(rows.iter().map(stored)) {
        several |= stored & stored.wrapping_sub(1);
        let value = if PARITY {
            digit(stored)
        } else {
            u64::from(stored.bit_width())
        };
        *out |= value << from;
    }
    several != 0
}

/// Decodes one read-address index of `cycles` into `out`.
pub(super) fn decode(
    chunks: &[u32],
    rows: HostRows<'_>,
    cycles: &Range<usize>,
    out: &mut Vec<u64>,
) {
    let mut read = |add: fn(u32, u32, &[BitsRow], &mut [u64]) -> bool| {
        out.clear();
        out.resize(cycles.len(), 0);
        let (mut from, mut several) = (0, false);
        for &chunk in chunks {
            let sheet = (chunk & 0xffff) as usize / SHEET_COLUMNS;
            several |= add(chunk, from, rows.sheet(sheet, cycles), out);
            from += chunk >> 16;
        }
        several
    };
    if read(add_digits::<false>) {
        let _ = read(add_digits::<true>);
    }
}

#[derive(Clone, Copy, Default)]
struct Static {
    pc: u64,
    fall_through: u64,
    rs1: usize,
    rs2: usize,
    rd: usize,
    store: bool,
}

/// The static table that `bjg_expand` gathers from, [`STATIC_WORDS`] words per bytecode row.
pub(crate) fn static_table(rows: &[BytecodeRow]) -> Result<Vec<u64>, Declined> {
    let encode = |(index, row): (usize, &BytecodeRow)| {
        if [row.rs1, row.rs2, row.rd]
            .iter()
            .any(|&r| usize::from(r) >= REGISTERS)
        {
            return Err(Declined::Register { row: index });
        }
        let store = row.variant.is_some_and(|variant| variant.is_store());
        let registers = u64::from(row.rs1)
            | u64::from(row.rs2) << 8
            | u64::from(row.rd) << 16
            | u64::from(store) << 24;
        Ok([row.pc, row.fall_through_pc, registers])
    };
    let table = rows
        .par_iter()
        .enumerate()
        .with_min_len(2048)
        .map(encode)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(table.into_flattened())
}

fn fetch(statics: &[u64], index: u64) -> Static {
    let at = usize::try_from(index)
        .ok()
        .and_then(|index| index.checked_mul(STATIC_WORDS));
    let Some(&[pc, fall_through, registers]) = at.and_then(|at| statics.get(at..at + 3)) else {
        return Static::default();
    };
    Static {
        pc,
        fall_through,
        rs1: (registers & 31) as usize,
        rs2: (registers >> 8 & 31) as usize,
        rd: (registers >> 16 & 31) as usize,
        store: registers >> 24 & 1 != 0,
    }
}

#[derive(Default)]
pub(crate) struct Indices {
    pub(super) bytecode: Vec<u64>,
    pub(super) ram: Vec<u64>,
    pub(super) pos: Vec<u64>,
}

struct Step {
    cycle: usize,
    ram_index: u64,
    inc: u64,
    fetched: Static,
    next_pc: u64,
    prev_address: u64,
    prev_ft2: u64,
}

#[derive(Clone, Debug)]
enum ExpandPayload {
    Owned {
        checkpoints: Vec<u64>,
        explicit: Vec<u64>,
        tape: Vec<u64>,
        patches: Vec<u64>,
        last_next_pc: u64,
    },
    Precomputed(Arc<PrecomputedExpandInput>),
}

impl Default for ExpandPayload {
    fn default() -> Self {
        Self::Owned {
            checkpoints: Vec::new(),
            explicit: Vec::new(),
            tape: Vec::new(),
            patches: Vec::new(),
            last_next_pc: 0,
        }
    }
}

impl PartialEq for ExpandPayload {
    fn eq(&self, other: &Self) -> bool {
        fn parts(payload: &ExpandPayload) -> (&[u64], &[u64], &[u64], &[u64], u64) {
            match payload {
                ExpandPayload::Owned {
                    checkpoints,
                    explicit,
                    tape,
                    patches,
                    last_next_pc,
                } => (
                    checkpoints.as_slice(),
                    explicit.as_slice(),
                    tape.as_slice(),
                    patches.as_slice(),
                    *last_next_pc,
                ),
                ExpandPayload::Precomputed(pre) => (
                    pre.checkpoints.as_slice(),
                    pre.explicit.as_slice(),
                    pre.tape.as_slice(),
                    pre.patches.as_slice(),
                    pre.last_next_pc,
                ),
            }
        }
        parts(self) == parts(other)
    }
}

impl Eq for ExpandPayload {}

/// Compact inputs of one expansion in the layout `bjg_expand` reads.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ExpandInput {
    pub statics: Vec<u64>,
    payload: ExpandPayload,
}

/// Reusable host buffers for single-cut [`ExpandInput::build_reusing`].
#[derive(Debug, Default)]
pub(crate) struct ExpandScratch {
    pub checkpoints: Vec<u64>,
    pub explicit: Vec<u64>,
    pub tape: Vec<u64>,
    pub patches: Vec<u64>,
}

fn reuse_zeroed_words(mut buf: Vec<u64>, len: usize) -> Vec<u64> {
    const ZERO_STRIPE_WORDS: usize = 1 << 18;
    if buf.capacity() >= len {
        buf.resize(len, 0);
        buf.par_chunks_mut(ZERO_STRIPE_WORDS)
            .for_each(|stripe| stripe.fill(0));
        buf
    } else {
        drop(buf);
        vec![0; len]
    }
}

#[derive(Clone, Copy, Default)]
struct Summary {
    first_zero: Option<u64>,
    last_zero: Option<u64>,
    head: usize,
    tape: usize,
    patches: usize,
}

#[derive(Default)]
struct Block {
    tape: Vec<u64>,
    patches: Vec<u64>,
    head: Vec<u64>,
}

impl ExpandInput {
    pub(crate) fn from_precomputed(statics: Vec<u64>, pre: Arc<PrecomputedExpandInput>) -> Self {
        Self {
            statics,
            payload: ExpandPayload::Precomputed(pre),
        }
    }

    pub(crate) fn precomputed(&self) -> Option<&Arc<PrecomputedExpandInput>> {
        match &self.payload {
            ExpandPayload::Precomputed(pre) => Some(pre),
            ExpandPayload::Owned { .. } => None,
        }
    }

    pub(crate) fn checkpoints(&self) -> &[u64] {
        match &self.payload {
            ExpandPayload::Owned { checkpoints, .. } => checkpoints,
            ExpandPayload::Precomputed(pre) => &pre.checkpoints,
        }
    }

    pub(crate) fn explicit(&self) -> &[u64] {
        match &self.payload {
            ExpandPayload::Owned { explicit, .. } => explicit,
            ExpandPayload::Precomputed(pre) => &pre.explicit,
        }
    }

    pub(crate) fn tape(&self) -> &[u64] {
        match &self.payload {
            ExpandPayload::Owned { tape, .. } => tape,
            ExpandPayload::Precomputed(pre) => &pre.tape,
        }
    }

    pub(crate) fn patches(&self) -> &[u64] {
        match &self.payload {
            ExpandPayload::Owned { patches, .. } => patches,
            ExpandPayload::Precomputed(pre) => &pre.patches,
        }
    }

    pub(crate) fn last_next_pc(&self) -> u64 {
        match &self.payload {
            ExpandPayload::Owned { last_next_pc, .. } => *last_next_pc,
            ExpandPayload::Precomputed(pre) => pre.last_next_pc,
        }
    }

    pub(crate) fn tables(&self) -> [&[u64]; INPUTS] {
        [
            &self.statics,
            self.checkpoints(),
            self.explicit(),
            self.tape(),
            self.patches(),
        ]
    }

    pub(crate) fn patch_count(&self) -> usize {
        self.patches().len() / 2
    }

    pub(crate) fn into_parts(self) -> (Vec<u64>, Option<ExpandScratch>) {
        match self.payload {
            ExpandPayload::Owned {
                checkpoints,
                explicit,
                tape,
                patches,
                ..
            } => (
                self.statics,
                Some(ExpandScratch {
                    checkpoints,
                    explicit,
                    tape,
                    patches,
                }),
            ),
            ExpandPayload::Precomputed(pre) => {
                drop(pre);
                (self.statics, None)
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn with_tape_and_patches(&self, tape: Vec<u64>, patches: Vec<u64>) -> Self {
        Self {
            statics: self.statics.clone(),
            payload: ExpandPayload::Owned {
                checkpoints: self.checkpoints().to_vec(),
                explicit: self.explicit().to_vec(),
                tape,
                patches,
                last_next_pc: self.last_next_pc(),
            },
        }
    }

    pub(crate) fn build(
        geometry: &Geometry,
        rows: HostRows<'_>,
        statics: Vec<u64>,
        truth: &impl CpuWords,
        limits: Limits,
    ) -> Result<Self, Declined> {
        Self::build_reusing(
            geometry,
            rows,
            statics,
            truth,
            limits,
            ExpandScratch::default(),
        )
    }

    pub(crate) fn build_reusing(
        geometry: &Geometry,
        rows: HostRows<'_>,
        statics: Vec<u64>,
        truth: &impl CpuWords,
        limits: Limits,
        scratch: ExpandScratch,
    ) -> Result<Self, Declined> {
        let ExpandScratch {
            checkpoints: spare_checkpoints,
            explicit: spare_explicit,
            mut tape,
            mut patches,
        } = scratch;
        let cycles = geometry.cycles;
        let mut last = [[0; MAX_WORDS]];
        truth
            .fill(cycles - 1, &mut last)
            .map_err(|cycle| Declined::Truth { cycle })?;
        let last_next_pc = last[0][NEXT_PC];
        let length = geometry.segment();
        let segments = geometry.segments();
        let prefix = geometry.prefix();
        let block_words = (BLOCK_SEGMENTS * length).div_ceil(64);
        let mut summaries = vec![Summary::default(); segments];
        let mut checkpoints = reuse_zeroed_words(spare_checkpoints, segments * CHECKPOINT_WORDS);
        let mut explicit = reuse_zeroed_words(spare_explicit, prefix.div_ceil(64));
        let budget = Budget::new(limits);
        let blocks = tracing::info_span!("cuda.trace.expand.pack", prefix).in_scope(|| {
            summaries
                .par_chunks_mut(BLOCK_SEGMENTS)
                .zip(checkpoints.par_chunks_mut(BLOCK_SEGMENTS * CHECKPOINT_WORDS))
                .zip(explicit.par_chunks_mut(block_words))
                .enumerate()
                .map_init(
                    || (Vec::new(), Indices::default()),
                    |(words, indices), (block_index, ((summaries, checkpoints), explicit))| {
                        let first = block_index * BLOCK_SEGMENTS * length;
                        let mut packer = Packer {
                            geometry,
                            rows,
                            statics: &statics,
                            last_next_pc,
                            truth,
                            indices,
                            explicit,
                            first,
                            block: Block::default(),
                        };
                        let pairs = summaries.iter_mut().zip(checkpoints.as_chunks_mut().0);
                        for (start, (summary, checkpoint)) in (first..).step_by(length).zip(pairs) {
                            let end = (start + length).min(prefix);
                            *summary = packer.segment(start..end, checkpoint, words)?;
                            budget.spend(summary.tape, summary.patches)?;
                        }
                        Ok(packer.block)
                    },
                )
                .collect::<Result<Vec<_>, Declined>>()
        })?;
        let carries: Vec<_> = summaries
            .chunks(BLOCK_SEGMENTS)
            .scan(None, |tail, summaries| {
                let incoming = *tail;
                *tail = summaries
                    .iter()
                    .rev()
                    .find_map(|summary| summary.last_zero)
                    .or(*tail);
                Some(incoming)
            })
            .collect();
        let block_tape: Vec<_> = blocks
            .par_iter()
            .zip(carries)
            .zip(summaries.par_chunks(BLOCK_SEGMENTS))
            .zip(checkpoints.par_chunks_mut(BLOCK_SEGMENTS * CHECKPOINT_WORDS))
            .map(|(((block, carry), summaries), checkpoints)| {
                block.plan_tape(carry, summaries, checkpoints)
            })
            .collect();
        let total: usize = block_tape.iter().sum();
        let patch_count: usize = blocks.iter().map(|block| block.patches.len() / 2).sum();
        budget.check(total, patch_count)?;

        tape.clear();
        let reused_tape = tape.capacity() >= total;
        if !reused_tape {
            tape.reserve_exact(total);
        }
        let mut rest = &mut tape.spare_capacity_mut()[..total];
        if !reused_tape {
            advise_large_buffer(rest);
        }
        let outs: Vec<_> = block_tape
            .into_iter()
            .scan(0, |offset, len| {
                let (out, tail) = std::mem::take(&mut rest).split_at_mut(len);
                rest = tail;
                let start = *offset;
                *offset += len;
                Some((start, out))
            })
            .collect();
        blocks
            .par_iter()
            .zip(outs)
            .zip(summaries.par_chunks(BLOCK_SEGMENTS))
            .zip(checkpoints.par_chunks_mut(BLOCK_SEGMENTS * CHECKPOINT_WORDS))
            .zip(explicit.par_chunks_mut(block_words))
            .for_each(|((((block, out), summaries), checkpoints), explicit)| {
                block.assemble(out, summaries, checkpoints, explicit, length);
            });
        // SAFETY: the disjoint slices partition the first `total` slots and
        // `Block::assemble` initializes every element before returning.
        unsafe { tape.set_len(total) };
        patches.clear();
        let needed_patches = patch_count * 2;
        if patches.capacity() < needed_patches {
            patches.reserve_exact(needed_patches);
        }
        for block in &blocks {
            patches.extend_from_slice(&block.patches);
        }
        Ok(Self {
            statics,
            payload: ExpandPayload::Owned {
                checkpoints,
                explicit,
                tape,
                patches,
                last_next_pc,
            },
        })
    }
}

struct Packer<'r, 'a, T> {
    geometry: &'r Geometry,
    rows: HostRows<'a>,
    statics: &'r [u64],
    last_next_pc: u64,
    truth: &'r T,
    indices: &'r mut Indices,
    explicit: &'r mut [u64],
    first: usize,
    block: Block,
}

impl<T: CpuWords> Packer<'_, '_, T> {
    fn segment(
        &mut self,
        cycles: Range<usize>,
        checkpoint: &mut [u64; CHECKPOINT_WORDS],
        scratch: &mut Vec<[u64; MAX_WORDS]>,
    ) -> Result<Summary, Declined> {
        let delayed = self.geometry.words == MAX_WORDS;
        if !delayed {
            if let Some(columns) = self.truth.base_columns(cycles.start, cycles.len()) {
                let [rs1, rs2, rd, ram, pc, inc] =
                    columns.map_err(|cycle| Declined::Truth { cycle })?;
                let words = (0..cycles.len())
                    .map(|at| [rs1[at], rs2[at], rd[at], ram[at], pc[at], inc[at], 0, 0]);
                return Ok(self.record_segment::<false>(cycles, checkpoint, words));
            }
        }
        scratch.resize(cycles.len(), [0; MAX_WORDS]);
        self.truth
            .fill(cycles.start, scratch)
            .map_err(|cycle| Declined::Truth { cycle })?;
        let expected = scratch.iter().copied();
        Ok(if delayed {
            self.record_segment::<true>(cycles, checkpoint, expected)
        } else {
            self.record_segment::<false>(cycles, checkpoint, expected)
        })
    }

    fn record_segment<const DELAYED: bool>(
        &mut self,
        cycles: Range<usize>,
        checkpoint: &mut [u64; CHECKPOINT_WORDS],
        expected: impl Iterator<Item = [u64; MAX_WORDS]>,
    ) -> Summary {
        let geometry = self.geometry;
        let back = if DELAYED { cycles.start.min(2) } else { 0 };
        let near = cycles.start - back..(cycles.end + 1).min(geometry.cycles);
        let packed_incs =
            self.truth
                .replay_inputs(self.rows, &near, &cycles, self.indices, DELAYED);
        let row_incs = if packed_incs.is_none() {
            decode(
                &geometry.bytecode,
                self.rows,
                &near,
                &mut self.indices.bytecode,
            );
            decode(&geometry.ram, self.rows, &near, &mut self.indices.ram);
            if DELAYED {
                decode(&geometry.pos, self.rows, &near, &mut self.indices.pos);
            }
            self.rows.sheet(0, &cycles)
        } else {
            &[]
        };
        let statics = self.statics;
        let fetched = |at: usize| {
            self.indices
                .bytecode
                .get(at)
                .map(|&index| fetch(statics, index))
        };
        let fall_through = |at: Option<usize>| {
            at.filter(|_| DELAYED)
                .and_then(fetched)
                .map_or(0, |row| row.fall_through)
        };
        let mut prev_ft1 = fall_through(back.checked_sub(1));
        let mut prev_ft2 = fall_through(back.checked_sub(2));
        let mut next = fetched(back);
        let Block {
            tape,
            patches,
            head,
        } = &mut self.block;
        let (tape_before, patches_before) = (tape.len(), patches.len());
        let word_count = if DELAYED { MAX_WORDS } else { BASE_WORDS };
        let mut summary = Summary::default();
        let mut registers = [0_u64; REGISTERS];
        let mut carry = 0_u64;
        let mut observed = 1_u32;

        for (((at, cycle), &ram_index), expected) in (back..)
            .zip(cycles)
            .zip(&self.indices.ram[back..])
            .zip(expected)
        {
            let inc = packed_incs.map_or_else(|| row_incs[at - back][0], |incs| incs[at - back]);
            let row = next.unwrap_or_default();
            next = fetched(at + 1);
            let step = Step {
                cycle,
                ram_index,
                inc,
                fetched: row,
                next_pc: next.map_or(self.last_next_pc, |next| next.pc),
                prev_address: if DELAYED && at != 0 {
                    (self.indices.ram[at - 1] << 3) ^ (self.indices.pos[at - 1] & 7)
                } else {
                    0
                },
                prev_ft2,
            };
            prev_ft2 = prev_ft1;
            prev_ft1 = if DELAYED { row.fall_through } else { 0 };

            let read = expected[RAM_READ];
            if summary.first_zero.is_none() {
                head.push(read);
                summary.head += 1;
            } else if read != carry {
                let bit = step.cycle - self.first;
                self.explicit[bit / 64] |= 1 << (bit % 64);
                tape.push(read);
            }
            if step.ram_index == 0 {
                let _ = summary.first_zero.get_or_insert(read);
                summary.last_zero = Some(read);
            }
            let Static {
                rs1,
                rs2,
                rd,
                store,
                ..
            } = step.fetched;
            let reads = 1_u32 << rs1 | 1 << rs2 | 1 << rd;
            if reads & !observed != 0 {
                for (register, value) in [(rs1, expected[0]), (rs2, expected[1]), (rd, expected[2])]
                {
                    if observed >> register & 1 == 0 {
                        observed |= 1 << register;
                        checkpoint[register] = value;
                        registers[register] = value;
                    }
                }
            }
            let mut got = [0; MAX_WORDS];
            got[0] = if rs1 == 0 { 0 } else { registers[rs1] };
            got[1] = if rs2 == 0 { 0 } else { registers[rs2] };
            got[2] = if rd == 0 { 0 } else { registers[rd] };
            got[RAM_READ] = read;
            got[NEXT_PC] = step.next_pc;
            got[INC] = step.inc;
            got[PREV_ADDRESS] = step.prev_address;
            got[PREV_FT2] = step.prev_ft2;
            if step.ram_index == 0 {
                carry = read;
            }
            if !store && rd != 0 {
                registers[rd] ^= step.inc;
            }
            if got != expected {
                for (word, (&got, want)) in got.iter().zip(expected).enumerate().take(word_count) {
                    if got != want {
                        patches.extend([(step.cycle as u64) << 3 | word as u64, want]);
                    }
                }
            }
        }
        summary.tape = tape.len() - tape_before;
        summary.patches = (patches.len() - patches_before) / 2;
        summary
    }
}

impl Block {
    fn plan_tape(
        &self,
        mut tail: Option<u64>,
        summaries: &[Summary],
        checkpoints: &mut [u64],
    ) -> usize {
        let mut head = self.head.as_slice();
        let mut count = self.tape.len();
        let segments = summaries
            .iter()
            .zip(checkpoints.as_chunks_mut::<CHECKPOINT_WORDS>().0);
        for (summary, checkpoint) in segments {
            let carry = tail.or(summary.first_zero).unwrap_or(0);
            checkpoint[REGISTERS] = carry;
            tail = summary.last_zero.or(tail);
            let (reads, rest) = head.split_at(summary.head);
            head = rest;
            count += reads.iter().filter(|&&read| read != carry).count();
        }
        count
    }

    fn assemble(
        &self,
        (start, out): (usize, &mut [MaybeUninit<u64>]),
        summaries: &[Summary],
        checkpoints: &mut [u64],
        explicit: &mut [u64],
        length: usize,
    ) {
        if out.is_empty() {
            for checkpoint in checkpoints.as_chunks_mut::<CHECKPOINT_WORDS>().0 {
                checkpoint[REGISTERS + 1] = start as u64;
            }
            return;
        }
        let (mut head, mut tape) = (self.head.as_slice(), self.tape.as_slice());
        let mut at = 0;
        let segments = summaries
            .iter()
            .zip(checkpoints.as_chunks_mut::<CHECKPOINT_WORDS>().0);
        for (segment, (summary, checkpoint)) in segments.enumerate() {
            checkpoint[REGISTERS + 1] = (start + at) as u64;
            let carry = checkpoint[REGISTERS];
            let (reads, rest) = head.split_at(summary.head);
            head = rest;
            for (bit, &read) in (segment * length..).zip(reads) {
                if read != carry {
                    explicit[bit / 64] |= 1 << (bit % 64);
                    let _ = out[at].write(read);
                    at += 1;
                }
            }
            let (words, rest) = tape.split_at(summary.tape);
            tape = rest;
            let _ = out[at..at + words.len()].write_copy_of_slice(words);
            at += words.len();
        }
        assert_eq!(at, out.len());
    }
}

/// The expansion's device inputs and outputs, as arena byte offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Offsets {
    pub rows: u64,
    pub statics: u64,
    pub checkpoints: u64,
    pub explicit: u64,
    pub tape: u64,
    pub patches: u64,
    pub words: [u64; MAX_WORDS],
    pub index: u64,
}

/// One launch of `bjg_expand`: where its tables are and how long each is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ExpandLaunch {
    pub offsets: Offsets,
    pub statics_rows: u64,
    pub tape_len: u64,
    pub patch_count: u64,
    pub last_next_pc: u64,
    pub geometry: Geometry,
}
