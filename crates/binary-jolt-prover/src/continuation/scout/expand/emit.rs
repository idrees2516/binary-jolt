use std::mem::size_of;
use std::ops::Range;
use std::sync::Arc;

use binary_jolt_arith::{Bytecode, Variant};
use binary_jolt_kernels::source::layout::{PackedFields, TraceLayout};
use binary_jolt_pcs::{advise_large_buffer, par_concat_into};

use crate::{
    continuation::{PrecomputedConstantSuffix, PrecomputedExpandInput},
    plane::DigitWord,
};

/// Cycles one GPU warp expands sequentially (`cuda/device/expand.cu::kSegment`).
pub(super) const SEGMENT: usize = 1024;
/// Architectural registers tracked by the device expansion kernel (`x0..x31`).
pub(super) const REGISTERS: usize = 32;
/// Words per segment checkpoint: `x0..x31`, initial word-0 carry, tape offset.
pub(super) const CHECKPOINT_WORDS: usize = REGISTERS + 2;
/// Expanded words without Zicclsm delayed columns.
pub(super) const BASE_WORDS: usize = 6;
/// Expanded words with Zicclsm delayed columns (`prev_address`, `prev_ft2`).
pub(super) const MAX_WORDS: usize = 8;

/// Recycled host allocations for single-pass [`PrecomputedExpandInput`] emission.
#[derive(Default)]
pub(in crate::continuation) struct ExpandInputScratch {
    pub(super) checkpoints: Vec<u64>,
    pub(super) explicit: Vec<u64>,
    pub(super) tape: Vec<u64>,
    pub(super) patches: Vec<u64>,
}

impl ExpandInputScratch {
    pub(in crate::continuation) fn from_precomputed(
        input: PrecomputedExpandInput,
        max_checkpoints: usize,
        max_explicit: usize,
        max_tape: usize,
        max_patches: usize,
    ) -> Self {
        let keep = |mut vec: Vec<u64>, limit: usize| {
            if vec.capacity() <= limit {
                vec.clear();
                vec
            } else {
                Vec::new()
            }
        };
        Self {
            checkpoints: keep(input.checkpoints, max_checkpoints),
            explicit: keep(input.explicit, max_explicit),
            tape: keep(input.tape, max_tape),
            patches: keep(input.patches, max_patches),
        }
    }
}

/// Static instruction fields needed by the single-pass expand-input emitter.
#[derive(Clone, Copy, Default)]
pub(super) struct EmitMeta {
    pub(super) pc: u64,
    pub(super) rs1: u8,
    pub(super) rs2: u8,
    pub(super) rd: u8,
    pub(super) is_store: bool,
}

/// Padding row metadata needed to finalize the constant tail and suffix.
#[derive(Clone, Copy)]
pub(super) struct PaddingEmitInfo {
    pub(super) bytecode_index: u32,
    pub(super) meta: EmitMeta,
    pub(super) ram_index: u64,
    pub(super) words: [u64; TraceLayout::TRACE_WORDS],
    pub(super) suffix_words: [u64; MAX_WORDS],
}

impl PaddingEmitInfo {
    fn is_trivial_constant(&self) -> bool {
        self.meta.rs1 == 0
            && self.meta.rs2 == 0
            && self.meta.rd == 0
            && !self.meta.is_store
            && self.ram_index == 0
            && self.words[0] == 0
            && self.words[1] == 0
            && self.words[2] == 0
            && self.words[4] == self.meta.pc
            && self.words[5] == 0
    }
}

struct SegmentHeader {
    segment_index: usize,
    regs: [u64; REGISTERS],
    observed: u32,
    assumed_carry: u64,
    first_zero: Option<u64>,
    last_zero: Option<u64>,
    local_tape_start: usize,
    local_tape_end: usize,
}

/// Per-task single-pass expand-input fragments produced inside `trace.expand`.
pub(super) struct TaskExpandOutput {
    start: usize,
    end: usize,
    explicit_word_start: usize,
    explicit_bits: Vec<u64>,
    leading_tape: Vec<u64>,
    leading_reg_patches: Vec<u64>,
    leading_assumed_carry: u64,
    leading_first_zero: Option<u64>,
    leading_last_zero: Option<u64>,
    leading_observed: u32,
    leading_cp_regs: [u64; REGISTERS],
    leading_end_model_regs: [u64; REGISTERS],
    tape: Vec<u64>,
    segments: Vec<SegmentHeader>,
    patches: Vec<u64>,
    first_pc: u64,
    last_next_pc: u64,
    end_model_regs: [u64; REGISTERS],
}

/// Stateful per-task emitter mirroring `cuda/device/expand.cu` in one pass,
/// seeding registers on first observation and carrying the last index-0 RAM read.
pub(super) struct TaskExpandEmitter {
    start: usize,
    next_cycle: usize,
    segment_mask: usize,
    segment_shift: u32,
    explicit_word_start: usize,
    explicit_bits: Vec<u64>,
    in_leading: bool,
    leading_assumed_carry: u64,
    leading_first_zero: Option<u64>,
    leading_last_zero: Option<u64>,
    leading_observed: u32,
    leading_cp_regs: [u64; REGISTERS],
    leading_end_model_regs: [u64; REGISTERS],
    leading_tape: Vec<u64>,
    leading_reg_patches: Vec<u64>,
    tape: Vec<u64>,
    segments: Vec<SegmentHeader>,
    patches: Vec<u64>,
    observed: u32,
    cp_regs: [u64; REGISTERS],
    model_regs: [u64; REGISTERS],
    seg_first_zero: Option<u64>,
    seg_last_zero: Option<u64>,
    carry: u64,
    last_zero: Option<u64>,
    hint_word_zero: Option<u64>,
    first_pc: u64,
    prev_next_pc: u64,
}

impl TaskExpandEmitter {
    pub(super) fn new(start: usize, count: usize, cycles: usize) -> Self {
        let segment = SEGMENT.min(cycles).max(1);
        debug_assert!(segment.is_power_of_two());
        let end = start + count;
        let explicit_word_start = start >> 6;
        let explicit_words = if count == 0 {
            0
        } else {
            end.div_ceil(64) - explicit_word_start
        };
        let segment_mask = segment - 1;
        let in_leading = (start & segment_mask) != 0;
        let seg_cap = count.div_ceil(segment) + 1;
        Self {
            start,
            next_cycle: start,
            segment_mask,
            segment_shift: segment.trailing_zeros(),
            explicit_word_start,
            explicit_bits: vec![0_u64; explicit_words],
            in_leading,
            leading_assumed_carry: 0,
            leading_first_zero: None,
            leading_last_zero: None,
            leading_observed: 1,
            leading_cp_regs: [0; REGISTERS],
            leading_end_model_regs: [0; REGISTERS],
            leading_tape: Vec::new(),
            leading_reg_patches: Vec::new(),
            tape: Vec::with_capacity(count / 4),
            segments: Vec::with_capacity(seg_cap),
            patches: Vec::new(),
            observed: 1,
            cp_regs: [0; REGISTERS],
            model_regs: [0; REGISTERS],
            seg_first_zero: None,
            seg_last_zero: None,
            carry: 0,
            last_zero: None,
            hint_word_zero: None,
            first_pc: 0,
            prev_next_pc: 0,
        }
    }

    #[inline]
    pub(super) fn hint_word_zero(&mut self, entry_word_zero: u64) {
        self.hint_word_zero = Some(entry_word_zero);
        if self.next_cycle == self.start && self.in_leading {
            self.carry = entry_word_zero;
            self.leading_assumed_carry = entry_word_zero;
        }
    }

    #[cold]
    #[inline(never)]
    fn observe_regs(&mut self, rs1: (usize, u64), rs2: (usize, u64), rd: (usize, u64)) {
        for (reg, value) in [rs1, rs2, rd] {
            if (self.observed >> reg) & 1 == 0 {
                self.observed |= 1_u32 << reg;
                self.cp_regs[reg] = value;
                self.model_regs[reg] = value;
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn record_reg_patches(
        &mut self,
        cycle: usize,
        rs1: (u64, u64),
        rs2: (u64, u64),
        rd: (u64, u64),
    ) {
        let dst = if self.in_leading {
            &mut self.leading_reg_patches
        } else {
            &mut self.patches
        };
        let key_base = (cycle as u64) << 3;
        if rs1.0 != rs1.1 {
            dst.push(key_base);
            dst.push(rs1.1);
        }
        if rs2.0 != rs2.1 {
            dst.push(key_base | 1);
            dst.push(rs2.1);
        }
        if rd.0 != rd.1 {
            dst.push(key_base | 2);
            dst.push(rd.1);
        }
    }

    fn close_active_segment(&mut self) {
        if self.in_leading {
            self.leading_observed = self.observed;
            self.leading_cp_regs = self.cp_regs;
            self.leading_end_model_regs = self.model_regs;
            self.in_leading = false;
        } else if let Some(last) = self.segments.last_mut() {
            last.regs = self.cp_regs;
            last.observed = self.observed;
            last.first_zero = self.seg_first_zero;
            last.last_zero = self.seg_last_zero;
            last.local_tape_end = self.tape.len();
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "hot single-pass step avoids constructing intermediate structs"
    )]
    #[inline(always)]
    pub(super) fn step(
        &mut self,
        cycle: usize,
        meta: EmitMeta,
        rs1_value: u64,
        rs2_value: u64,
        rd_pre_value: u64,
        ram_index: u64,
        ram_read: u64,
        inc: u64,
        next_pc: u64,
    ) {
        if cycle & self.segment_mask == 0 {
            self.close_active_segment();
            self.observed = 1;
            self.cp_regs = [0; REGISTERS];
            self.model_regs = [0; REGISTERS];
            self.seg_first_zero = None;
            self.seg_last_zero = None;
            let assumed_carry = self.last_zero.or(self.hint_word_zero).unwrap_or(0);
            self.carry = assumed_carry;
            self.segments.push(SegmentHeader {
                segment_index: cycle >> self.segment_shift,
                regs: [0; REGISTERS],
                observed: 1,
                assumed_carry,
                first_zero: None,
                last_zero: None,
                local_tape_start: self.tape.len(),
                local_tape_end: self.tape.len(),
            });
        }

        let rs1 = usize::from(meta.rs1);
        let rs2 = usize::from(meta.rs2);
        let rd = usize::from(meta.rd);
        let reads = (1_u32 << rs1) | (1_u32 << rs2) | (1_u32 << rd);
        if (reads & !self.observed) != 0 {
            self.observe_regs((rs1, rs1_value), (rs2, rs2_value), (rd, rd_pre_value));
        }
        let m_rs1 = self.model_regs[rs1];
        let m_rs2 = self.model_regs[rs2];
        let m_rd = self.model_regs[rd];
        if ((m_rs1 ^ rs1_value) | (m_rs2 ^ rs2_value) | (m_rd ^ rd_pre_value)) != 0 {
            self.record_reg_patches(
                cycle,
                (m_rs1, rs1_value),
                (m_rs2, rs2_value),
                (m_rd, rd_pre_value),
            );
        }

        if ram_read != self.carry {
            let word_idx = (cycle >> 6) - self.explicit_word_start;
            self.explicit_bits[word_idx] |= 1_u64 << (cycle & 63);
            if self.in_leading {
                self.leading_tape.push(ram_read);
            } else {
                self.tape.push(ram_read);
            }
        }
        if ram_index == 0 {
            self.carry = ram_read;
            self.last_zero = Some(ram_read);
            if self.in_leading {
                let _ = self.leading_first_zero.get_or_insert(ram_read);
                self.leading_last_zero = Some(ram_read);
            } else {
                let _ = self.seg_first_zero.get_or_insert(ram_read);
                self.seg_last_zero = Some(ram_read);
            }
        }

        if cycle == self.start {
            self.first_pc = meta.pc;
        } else if self.prev_next_pc != meta.pc {
            self.patches.push((((cycle - 1) as u64) << 3) | 4);
            self.patches.push(self.prev_next_pc);
        }
        self.prev_next_pc = next_pc;

        if !meta.is_store && rd != 0 {
            self.model_regs[rd] ^= inc;
        }
        self.next_cycle = cycle + 1;
    }

    pub(super) fn finish(mut self) -> TaskExpandOutput {
        self.close_active_segment();
        TaskExpandOutput {
            start: self.start,
            end: self.next_cycle,
            explicit_word_start: self.explicit_word_start,
            explicit_bits: self.explicit_bits,
            leading_tape: self.leading_tape,
            leading_reg_patches: self.leading_reg_patches,
            leading_assumed_carry: self.leading_assumed_carry,
            leading_first_zero: self.leading_first_zero,
            leading_last_zero: self.leading_last_zero,
            leading_observed: self.leading_observed,
            leading_cp_regs: self.leading_cp_regs,
            leading_end_model_regs: self.leading_end_model_regs,
            tape: self.tape,
            segments: self.segments,
            patches: self.patches,
            first_pc: self.first_pc,
            last_next_pc: self.prev_next_pc,
            end_model_regs: self.model_regs,
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "cold carry rebuild writes directly into caller explicit bitmap and tape"
)]
#[cold]
fn rebuild_carry_range<D: DigitWord>(
    range: Range<usize>,
    initial_carry: u64,
    explicit_bits: &mut [u64],
    explicit_word_start: usize,
    tape_out: &mut Vec<u64>,
    ram_reads: &[u64],
    digits: &[D],
    fields: PackedFields<'_, D>,
) -> Option<()> {
    let ram_field = fields.fields().ram_index();
    for cycle in range.clone() {
        let word_idx = (cycle >> 6) - explicit_word_start;
        explicit_bits[word_idx] &= !(1_u64 << (cycle & 63));
    }
    let mut carry = initial_carry;
    for cycle in range {
        let ram_read = *ram_reads.get(cycle)?;
        let ram_index = fields.read(ram_field, *digits.get(cycle)?);
        if ram_read != carry {
            let word_idx = (cycle >> 6) - explicit_word_start;
            explicit_bits[word_idx] |= 1_u64 << (cycle & 63);
            tape_out.push(ram_read);
        }
        if ram_index == 0 {
            carry = ram_read;
        }
    }
    Some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "cold register reconciliation updates open-segment first-observation state in place"
)]
#[cold]
fn fix_leading_registers<D: DigitWord>(
    task: &mut TaskExpandOutput,
    lead_end: usize,
    observed: &mut u32,
    cp_regs: &mut [u64; REGISTERS],
    model: &mut [u64; REGISTERS],
    words: &[Vec<u64>; TraceLayout::TRACE_WORDS],
    digits: &[D],
    fields: PackedFields<'_, D>,
    bytecode: &Bytecode,
) -> Option<()> {
    let bc_field = fields.fields().bytecode_index();
    let rows = bytecode.rows();
    task.leading_reg_patches.clear();
    for cycle in task.start..lead_end {
        let bc_index = usize::try_from(fields.read(bc_field, *digits.get(cycle)?)).ok()?;
        let row = rows.get(bc_index)?;
        let rs1 = usize::from(row.rs1);
        let rs2 = usize::from(row.rs2);
        let rd = usize::from(row.rd);
        if rs1 >= REGISTERS || rs2 >= REGISTERS || rd >= REGISTERS {
            return None;
        }
        let is_store = row.variant.is_some_and(Variant::is_store);
        let want_rs1 = *words[0].get(cycle)?;
        let want_rs2 = *words[1].get(cycle)?;
        let want_rd = *words[2].get(cycle)?;
        let reads = (1_u32 << rs1) | (1_u32 << rs2) | (1_u32 << rd);
        if (reads & !*observed) != 0 {
            for (reg, val) in [(rs1, want_rs1), (rs2, want_rs2), (rd, want_rd)] {
                if (*observed >> reg) & 1 == 0 {
                    *observed |= 1_u32 << reg;
                    cp_regs[reg] = val;
                    model[reg] = val;
                }
            }
        }
        let key_base = (cycle as u64) << 3;
        if model[rs1] != want_rs1 {
            task.leading_reg_patches.push(key_base);
            task.leading_reg_patches.push(want_rs1);
        }
        if model[rs2] != want_rs2 {
            task.leading_reg_patches.push(key_base | 1);
            task.leading_reg_patches.push(want_rs2);
        }
        if model[rd] != want_rd {
            task.leading_reg_patches.push(key_base | 2);
            task.leading_reg_patches.push(want_rd);
        }
        if !is_store && rd != 0 {
            model[rd] ^= *words[5].get(cycle)?;
        }
    }
    Some(())
}

/// Combines per-task expand fragments, reconciles cross-task partial segments
/// and padding tail with exact first-observation register seeding and last-zero
/// RAM carry, and assembles a [`PrecomputedExpandInput`] in recycled buffers.
#[expect(
    clippy::too_many_arguments,
    reason = "finalizes single-pass expand outputs directly from the completed chunk columns"
)]
pub(super) fn finalize_expand_input<D: DigitWord>(
    cycles: usize,
    admitted_rows: usize,
    zicclsm: bool,
    tasks: Vec<TaskExpandOutput>,
    padding: Option<&PaddingEmitInfo>,
    words: &[Vec<u64>; TraceLayout::TRACE_WORDS],
    digits: &[D],
    fields: PackedFields<'_, D>,
    bytecode: &Bytecode,
    scratch: ExpandInputScratch,
) -> Option<Arc<PrecomputedExpandInput>> {
    if cycles == 0 || !cycles.is_power_of_two() || admitted_rows > cycles {
        return None;
    }
    let segment = SEGMENT.min(cycles);
    let word_count = if zicclsm { MAX_WORDS } else { BASE_WORDS };
    let (prefix, suffix) = if admitted_rows < cycles {
        let pad = padding?;
        let start = (admitted_rows + 2).max(4).next_power_of_two();
        if start < cycles {
            (
                start,
                Some(PrecomputedConstantSuffix {
                    start,
                    index: pad.bytecode_index,
                    words: pad.suffix_words,
                }),
            )
        } else {
            (cycles, None)
        }
    } else {
        (cycles, None)
    };
    let segments = prefix.div_ceil(segment);
    let explicit_words = prefix.div_ceil(64);

    let tasks: Vec<TaskExpandOutput> = tasks.into_iter().filter(|t| t.start < t.end).collect();
    let mut expected_cycle = 0_usize;
    for task in &tasks {
        if task.start != expected_cycle || task.end > admitted_rows {
            return None;
        }
        expected_cycle = task.end;
    }
    if expected_cycle != admitted_rows {
        return None;
    }

    // Compute exact per-segment first/last index-0 RAM reads across tasks and padding.
    let mut seg_first_zero = vec![None::<u64>; segments];
    let mut seg_last_zero = vec![None::<u64>; segments];
    for task in &tasks {
        if !task.start.is_multiple_of(segment) {
            let lead_seg = task.start / segment;
            if seg_first_zero[lead_seg].is_none() {
                seg_first_zero[lead_seg] = task.leading_first_zero;
            }
            if task.leading_last_zero.is_some() {
                seg_last_zero[lead_seg] = task.leading_last_zero;
            }
        }
        for header in &task.segments {
            let seg = header.segment_index;
            if seg_first_zero[seg].is_none() {
                seg_first_zero[seg] = header.first_zero;
            }
            if header.last_zero.is_some() {
                seg_last_zero[seg] = header.last_zero;
            }
        }
    }
    if admitted_rows < prefix {
        let pad = padding?;
        if pad.ram_index == 0 {
            let pad_read = Some(pad.words[3]);
            if !admitted_rows.is_multiple_of(segment) {
                let seg = admitted_rows / segment;
                if seg_first_zero[seg].is_none() {
                    seg_first_zero[seg] = pad_read;
                }
                seg_last_zero[seg] = pad_read;
            }
            for seg in admitted_rows.div_ceil(segment)..segments {
                seg_first_zero[seg] = pad_read;
                seg_last_zero[seg] = pad_read;
            }
        }
    }
    let mut seg_initial_carry = vec![0_u64; segments];
    let mut carry_tail = None;
    for seg in 0..segments {
        let carry = carry_tail.or(seg_first_zero[seg]).unwrap_or(0);
        seg_initial_carry[seg] = carry;
        carry_tail = seg_last_zero[seg].or(carry_tail);
    }

    let ExpandInputScratch {
        mut checkpoints,
        mut explicit,
        mut tape,
        mut patches,
    } = scratch;
    let checkpoint_words = segments * CHECKPOINT_WORDS;
    checkpoints.clear();
    if checkpoints.capacity() < checkpoint_words {
        checkpoints.reserve_exact(checkpoint_words);
        advise_large_buffer(checkpoints.spare_capacity_mut());
    }
    checkpoints.resize(checkpoint_words, 0);
    explicit.clear();
    if explicit.capacity() < explicit_words {
        explicit.reserve_exact(explicit_words);
        advise_large_buffer(explicit.spare_capacity_mut());
    }
    explicit.resize(explicit_words, 0);
    patches.clear();
    let known_patches = tasks
        .iter()
        .map(|task| task.leading_reg_patches.len() + task.patches.len())
        .sum::<usize>()
        .saturating_add(tasks.len().saturating_mul(2).saturating_add(2));
    if patches.capacity() < known_patches {
        patches.reserve_exact(known_patches);
        advise_large_buffer(patches.spare_capacity_mut());
    }

    let mut tape_parts: Vec<Vec<u64>> = Vec::with_capacity(tasks.len() * 2 + 1);
    let mut total_tape = 0_usize;
    let mut prev_end_next_pc: Option<(usize, u64)> = None;
    let mut cur_seg = 0_usize;
    let mut seg_observed = 1_u32;
    let mut seg_cp_regs = [0_u64; REGISTERS];
    let mut seg_model_regs = [0_u64; REGISTERS];
    let mut running_carry = seg_initial_carry.first().copied().unwrap_or(0);

    for mut task in tasks {
        if let Some((prev_last, prev_next_pc)) = prev_end_next_pc {
            if prev_next_pc != task.first_pc {
                patches.push(((prev_last as u64) << 3) | 4);
                patches.push(prev_next_pc);
            }
        }
        prev_end_next_pc = Some((task.end - 1, task.last_next_pc));

        if !task.start.is_multiple_of(segment) {
            let lead_seg = task.start / segment;
            debug_assert_eq!(lead_seg, cur_seg);
            let lead_end = task.end.min((lead_seg + 1) * segment);
            if task.leading_assumed_carry != running_carry {
                task.leading_tape.clear();
                rebuild_carry_range(
                    task.start..lead_end,
                    running_carry,
                    &mut task.explicit_bits,
                    task.explicit_word_start,
                    &mut task.leading_tape,
                    &words[3],
                    digits,
                    fields,
                )?;
            }
            running_carry = task.leading_last_zero.unwrap_or(running_carry);

            let mut overlap = (seg_observed & task.leading_observed) & !1_u32;
            let mut reg_conflict = false;
            while overlap != 0 {
                let reg = overlap.trailing_zeros() as usize;
                overlap &= overlap - 1;
                if seg_model_regs[reg] != task.leading_cp_regs[reg] {
                    reg_conflict = true;
                    break;
                }
            }
            if reg_conflict {
                fix_leading_registers(
                    &mut task,
                    lead_end,
                    &mut seg_observed,
                    &mut seg_cp_regs,
                    &mut seg_model_regs,
                    words,
                    digits,
                    fields,
                    bytecode,
                )?;
            } else {
                let mut touched = task.leading_observed & !1_u32;
                while touched != 0 {
                    let reg = touched.trailing_zeros() as usize;
                    touched &= touched - 1;
                    if (seg_observed >> reg) & 1 == 0 {
                        seg_observed |= 1_u32 << reg;
                        seg_cp_regs[reg] = task.leading_cp_regs[reg];
                    }
                    seg_model_regs[reg] = task.leading_end_model_regs[reg];
                }
            }
            let lead_base = lead_seg * CHECKPOINT_WORDS;
            let lead_slot = checkpoints.get_mut(lead_base..lead_base + CHECKPOINT_WORDS)?;
            lead_slot[..REGISTERS].copy_from_slice(&seg_cp_regs);
            lead_slot[0] = 0;
        }

        let leading_len = task.leading_tape.len();
        if leading_len != 0 {
            tape_parts.push(task.leading_tape);
            total_tape += leading_len;
        }

        let owned_base = total_tape;
        let any_carry_fix = task
            .segments
            .iter()
            .any(|header| header.assumed_carry != seg_initial_carry[header.segment_index]);
        if !any_carry_fix {
            for header in &task.segments {
                let seg = header.segment_index;
                let base = seg * CHECKPOINT_WORDS;
                let slot = checkpoints.get_mut(base..base + CHECKPOINT_WORDS)?;
                slot[..REGISTERS].copy_from_slice(&header.regs);
                slot[0] = 0;
                slot[REGISTERS] = seg_initial_carry[seg];
                slot[REGISTERS + 1] = (owned_base + header.local_tape_start) as u64;
            }
            let owned_len = task.tape.len();
            if owned_len != 0 {
                tape_parts.push(task.tape);
                total_tape += owned_len;
            }
        } else {
            let mut rebuilt = Vec::with_capacity(task.tape.len());
            for header in &task.segments {
                let seg = header.segment_index;
                let want_carry = seg_initial_carry[seg];
                let seg_tape_off = owned_base + rebuilt.len();
                if header.assumed_carry == want_carry {
                    rebuilt.extend_from_slice(
                        &task.tape[header.local_tape_start..header.local_tape_end],
                    );
                } else {
                    let seg_start = seg * segment;
                    let seg_end = (seg_start + segment).min(task.end);
                    rebuild_carry_range(
                        seg_start..seg_end,
                        want_carry,
                        &mut task.explicit_bits,
                        task.explicit_word_start,
                        &mut rebuilt,
                        &words[3],
                        digits,
                        fields,
                    )?;
                }
                let base = seg * CHECKPOINT_WORDS;
                let slot = checkpoints.get_mut(base..base + CHECKPOINT_WORDS)?;
                slot[..REGISTERS].copy_from_slice(&header.regs);
                slot[0] = 0;
                slot[REGISTERS] = want_carry;
                slot[REGISTERS + 1] = seg_tape_off as u64;
            }
            if !rebuilt.is_empty() {
                total_tape += rebuilt.len();
                tape_parts.push(rebuilt);
            }
        }
        if let Some(last) = task.segments.last() {
            cur_seg = last.segment_index;
            seg_observed = last.observed;
            seg_cp_regs = last.regs;
            seg_model_regs = task.end_model_regs;
            running_carry = last.last_zero.unwrap_or(seg_initial_carry[cur_seg]);
        }

        let dst = &mut explicit
            [task.explicit_word_start..task.explicit_word_start + task.explicit_bits.len()];
        for (d, &s) in dst.iter_mut().zip(&task.explicit_bits) {
            *d |= s;
        }
        patches.extend_from_slice(&task.leading_reg_patches);
        patches.extend_from_slice(&task.patches);
    }

    let last_next_pc = if admitted_rows < cycles {
        let pad = padding?;
        if let Some((prev_last, prev_next_pc)) = prev_end_next_pc {
            if prev_next_pc != pad.meta.pc {
                patches.push(((prev_last as u64) << 3) | 4);
                patches.push(prev_next_pc);
            }
        }
        let mut pad_tape = Vec::new();
        let pad_seg_align = (admitted_rows.div_ceil(segment) * segment).min(prefix);
        let pad_step_end = if pad.is_trivial_constant() {
            if pad_seg_align < prefix && seg_initial_carry[pad_seg_align / segment] != pad.words[3]
            {
                (pad_seg_align + segment).min(prefix)
            } else {
                pad_seg_align
            }
        } else {
            prefix
        };
        let pad_tape_base = total_tape;
        let rs1 = usize::from(pad.meta.rs1);
        let rs2 = usize::from(pad.meta.rs2);
        let rd = usize::from(pad.meta.rd);
        let reads = (1_u32 << rs1) | (1_u32 << rs2) | (1_u32 << rd);
        for cycle in admitted_rows..pad_step_end {
            if cycle.is_multiple_of(segment) {
                if cycle > admitted_rows {
                    let prev_base = cur_seg * CHECKPOINT_WORDS;
                    let prev_slot = checkpoints.get_mut(prev_base..prev_base + CHECKPOINT_WORDS)?;
                    prev_slot[..REGISTERS].copy_from_slice(&seg_cp_regs);
                    prev_slot[0] = 0;
                }
                let seg = cycle / segment;
                cur_seg = seg;
                seg_observed = 1;
                seg_cp_regs = [0; REGISTERS];
                seg_model_regs = [0; REGISTERS];
                running_carry = seg_initial_carry[seg];
                let base = seg * CHECKPOINT_WORDS;
                let slot = checkpoints.get_mut(base..base + CHECKPOINT_WORDS)?;
                slot[..REGISTERS].fill(0);
                slot[REGISTERS] = running_carry;
                slot[REGISTERS + 1] = (pad_tape_base + pad_tape.len()) as u64;
            }
            if (reads & !seg_observed) != 0 {
                for (reg, val) in [(rs1, pad.words[0]), (rs2, pad.words[1]), (rd, pad.words[2])] {
                    if (seg_observed >> reg) & 1 == 0 {
                        seg_observed |= 1_u32 << reg;
                        seg_cp_regs[reg] = val;
                        seg_model_regs[reg] = val;
                    }
                }
            }
            let key_base = (cycle as u64) << 3;
            if seg_model_regs[rs1] != pad.words[0] {
                patches.push(key_base);
                patches.push(pad.words[0]);
            }
            if seg_model_regs[rs2] != pad.words[1] {
                patches.push(key_base | 1);
                patches.push(pad.words[1]);
            }
            if seg_model_regs[rd] != pad.words[2] {
                patches.push(key_base | 2);
                patches.push(pad.words[2]);
            }
            if pad.words[3] != running_carry {
                explicit[cycle >> 6] |= 1_u64 << (cycle & 63);
                pad_tape.push(pad.words[3]);
            }
            if pad.ram_index == 0 {
                running_carry = pad.words[3];
            }
            if cycle + 1 < cycles && pad.words[4] != pad.meta.pc {
                patches.push(key_base | 4);
                patches.push(pad.words[4]);
            }
            if !pad.meta.is_store && rd != 0 {
                seg_model_regs[rd] ^= pad.words[5];
            }
        }
        if admitted_rows < pad_step_end {
            let base = cur_seg * CHECKPOINT_WORDS;
            let slot = checkpoints.get_mut(base..base + CHECKPOINT_WORDS)?;
            slot[..REGISTERS].copy_from_slice(&seg_cp_regs);
            slot[0] = 0;
        }
        if !pad_tape.is_empty() {
            total_tape += pad_tape.len();
            tape_parts.push(pad_tape);
        }
        if pad_step_end < prefix {
            let first_full_seg = pad_step_end / segment;
            for (seg, &carry) in seg_initial_carry
                .iter()
                .enumerate()
                .take(segments)
                .skip(first_full_seg)
            {
                let base = seg * CHECKPOINT_WORDS;
                let slot = checkpoints.get_mut(base..base + CHECKPOINT_WORDS)?;
                slot[..REGISTERS].fill(0);
                slot[REGISTERS] = carry;
                slot[REGISTERS + 1] = total_tape as u64;
            }
        }
        pad.words[4]
    } else {
        prev_end_next_pc?.1
    };

    let patch_pairs = patches.as_chunks_mut::<2>().0;
    if patch_pairs.windows(2).any(|w| w[0][0] > w[1][0]) {
        patch_pairs.sort_unstable_by_key(|pair| pair[0]);
    }

    if tape.capacity() < total_tape {
        let target = total_tape.saturating_add(total_tape / 8);
        tape.clear();
        tape.reserve_exact(target);
        advise_large_buffer(tape.spare_capacity_mut());
    }
    par_concat_into(&tape_parts, &mut tape);
    debug_assert_eq!(tape.len(), total_tape);
    debug_assert_eq!(checkpoints.len(), segments * CHECKPOINT_WORDS);
    debug_assert_eq!(explicit.len(), explicit_words);
    debug_assert!(patches.len().is_multiple_of(2));

    Some(Arc::new(PrecomputedExpandInput {
        checkpoints,
        explicit,
        tape,
        patches,
        last_next_pc,
        suffix,
        cycles,
        prefix,
        word_count,
    }))
}

pub(in crate::continuation) const MAX_RECYCLE_EXPAND_CHECKPOINTS: usize =
    (64 << 20) / size_of::<u64>();
pub(in crate::continuation) const MAX_RECYCLE_EXPAND_EXPLICIT: usize =
    (32 << 20) / size_of::<u64>();
pub(in crate::continuation) const MAX_RECYCLE_EXPAND_TAPE: usize = (640 << 20) / size_of::<u64>();
pub(in crate::continuation) const MAX_RECYCLE_EXPAND_PATCHES: usize = (64 << 20) / size_of::<u64>();
