//! On-card expansion of native `BitsRow`s and sparse family-rectangle overlays
//! during trace ingress, using the last native tile as zero-extra-VRAM scratch.

#![cfg(feature = "cuda")]

use std::cell::Cell;
use std::mem::{size_of, size_of_val};
use std::sync::atomic::{AtomicBool, Ordering};
#[cfg(feature = "cuda")]
use std::sync::{Arc, Condvar, Mutex, OnceLock, PoisonError, Weak};
#[cfg(feature = "cuda")]
use std::thread::{self, Builder, JoinHandle};
#[cfg(feature = "cuda")]
use std::time::{Duration, Instant};

use binary_jolt_arith::family::segments::Rect;
use binary_jolt_arith::{BitsRow, Chunk, MAX_CHUNKS, SHEET_COLUMNS};
#[cfg(feature = "cuda")]
use binary_jolt_prover::continuation::{CompactIngressSource, PrecomputedExpandInput};
use binary_jolt_prover::plane::CompactIngressInputs;
use rayon::prelude::*;
#[cfg(feature = "cuda")]
use rayon::{ThreadPool, ThreadPoolBuilder};
#[cfg(feature = "cuda")]
use tracing::field::Empty;

use super::tile_rows_for;
#[cfg(feature = "cuda")]
use super::{rows_offset, ClaimedRows, FoldedWhirError};
#[cfg(all(feature = "test-utils", feature = "cuda"))]
use crate::device::ffi::vram;
#[cfg(feature = "cuda")]
use crate::device::ffi::{
    cuda_event_record, cuda_event_synchronize, cuda_memcpy_async, cuda_set_device,
    cuda_stream_synchronize, cuda_stream_wait_event, Handle, Status, MEMCPY_DEVICE_TO_DEVICE,
    MEMCPY_HOST_TO_DEVICE, SUCCESS,
};
#[cfg(feature = "cuda")]
use crate::device::plan::ALIGN;
#[cfg(feature = "cuda")]
use crate::device::telemetry;
#[cfg(feature = "cuda")]
use crate::device::{DeviceInner, DeviceTable, GpuError, ProofContext, TableId};

const MAX_INGRESS_CHUNKS: usize = MAX_CHUNKS * 2;
/// Cap rows per family-rectangle overlay strip so launch grids stay modest.
const MAX_OVERLAY_STRIP_ROWS: usize = 1 << 22;
const HOST_COPY_CHUNK: usize = 1 << 20;
const PACK_BLOCK_ROWS: usize = 256;
const PACK_BLOCKS_PER_TASK: usize = 64;
const STAGED_PAYLOAD_ALIGN: usize = 256;
#[cfg(feature = "cuda")]
const _: () = assert!(STAGED_PAYLOAD_ALIGN as u64 == ALIGN);
#[cfg(feature = "cuda")]
const STAGING_PACK_THREADS: usize = 4;
/// Chunk cap for paced staged H2D transfers while the preceding proof runs so
/// `staging.stream` yields the copy engine without starving small H2D copies.
#[cfg(feature = "cuda")]
const STAGING_STREAM_CHUNK_BYTES: usize = 8 << 20;

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct IngressChunk {
    col_start: u16,
    digit_shift: u8,
    digit_mask: u8,
}

const _: () = assert!(size_of::<IngressChunk>() == 4);

#[cfg(feature = "cuda")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct IngressExpandArgs {
    inc: u64,
    digits: u64,
    dst: u64,
    count: u64,
    chunks: [IngressChunk; MAX_INGRESS_CHUNKS],
    chunk_count: u8,
    sheet: u8,
    pos_shift: u8,
    keys_differ_shift: u8,
    should_branch_shift: u8,
    jalr_low_bit_shift: u8,
    pad: u16,
}

#[cfg(feature = "cuda")]
const _: () = assert!(size_of::<IngressExpandArgs>() == 136);

#[cfg(feature = "cuda")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct IngressFillArgs {
    dst: u64,
    count: u64,
    row: [u64; 4],
}

#[cfg(feature = "cuda")]
const _: () = assert!(size_of::<IngressFillArgs>() == 48);

#[cfg(feature = "cuda")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct IngressOverlayArgs {
    dst: u64,
    src: u64,
    count: u64,
    column: u32,
    width: u32,
}

#[cfg(feature = "cuda")]
const _: () = assert!(size_of::<IngressOverlayArgs>() == 32);

#[cfg(feature = "cuda")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct IngressExpandPackedArgs {
    packed: u64,
    dst: u64,
    count: u64,
    chunks: [IngressChunk; MAX_INGRESS_CHUNKS],
    chunk_count: u8,
    sheet: u8,
    pos_shift: u8,
    keys_differ_shift: u8,
    should_branch_shift: u8,
    jalr_low_bit_shift: u8,
    ram_shift: u8,
    ram_bits: u8,
}

#[cfg(feature = "cuda")]
const _: () = assert!(size_of::<IngressExpandPackedArgs>() == 128);

#[cfg(feature = "cuda")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct IngressOverlaySparseArgs {
    dst: u64,
    packed: u64,
    count: u64,
    active_blocks: u32,
    word_mask: u32,
}

#[cfg(feature = "cuda")]
const _: () = assert!(size_of::<IngressOverlaySparseArgs>() == 32);

/// Per-sheet native `BitsRow` expansion parameters derived from a layout and
/// packed 64-bit digit field shifts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CompactBitsSpec {
    sheets: usize,
    chunks: [[IngressChunk; MAX_INGRESS_CHUNKS]; 2],
    chunk_counts: [u8; 2],
    pos_shift: u8,
    keys_differ_shift: u8,
    should_branch_shift: u8,
    jalr_low_bit_shift: u8,
    ram_shift: u8,
    ram_bits: u8,
    can_pack_digits: bool,
}

impl CompactBitsSpec {
    fn from_inputs(inputs: &CompactIngressInputs<'_>) -> Option<Self> {
        let log_sheets = inputs.layout.log_sheets();
        if log_sheets > 1 {
            return None;
        }
        let sheets = 1_usize << log_sheets;
        let mut chunks = [[IngressChunk::default(); MAX_INGRESS_CHUNKS]; 2];
        let mut counts = [0_usize; 2];
        let mut push_group = |start_shift: u8, group: &[Chunk]| -> Option<()> {
            let mut shift = usize::from(start_shift);
            for &chunk in group {
                let bits = usize::from(chunk.bits());
                if bits == 0 || bits > 6 || shift + bits > 64 {
                    return None;
                }
                let start = usize::from(chunk.start());
                let sheet = start / SHEET_COLUMNS;
                if sheet >= sheets || counts[sheet] >= MAX_INGRESS_CHUNKS {
                    return None;
                }
                let entry = IngressChunk {
                    col_start: (start % SHEET_COLUMNS) as u16,
                    digit_shift: shift as u8,
                    digit_mask: ((1_usize << bits) - 1) as u8,
                };
                chunks[sheet][counts[sheet]] = entry;
                counts[sheet] += 1;
                shift += bits;
            }
            Some(())
        };
        push_group(inputs.bytecode_shift, inputs.layout.bytecode_ra())?;
        push_group(inputs.ram_shift, inputs.layout.ram_ra())?;
        let ram_bits: usize = inputs
            .layout
            .ram_ra()
            .iter()
            .map(|c| usize::from(c.bits()))
            .sum();
        let ram_shift = usize::from(inputs.ram_shift);
        let mut can_pack_digits = ram_bits <= 32 && ram_shift + ram_bits <= 64;
        if can_pack_digits {
            let fits_non_ram = |start: usize, len: usize| -> bool {
                (start..start + len).all(|bit| {
                    if bit >= ram_shift && bit < ram_shift + ram_bits {
                        return false;
                    }
                    let mapped = if bit < ram_shift { bit } else { bit - ram_bits };
                    mapped < 32
                })
            };
            let bc_bits: usize = inputs
                .layout
                .bytecode_ra()
                .iter()
                .map(|c| usize::from(c.bits()))
                .sum();
            can_pack_digits = fits_non_ram(usize::from(inputs.bytecode_shift), bc_bits)
                && fits_non_ram(usize::from(inputs.pos_shift), 6)
                && fits_non_ram(usize::from(inputs.keys_differ_shift), 1)
                && fits_non_ram(usize::from(inputs.should_branch_shift), 1)
                && fits_non_ram(usize::from(inputs.jalr_low_bit_shift), 1);
        }
        Some(Self {
            sheets,
            chunks,
            chunk_counts: [counts[0] as u8, counts[1] as u8],
            pos_shift: inputs.pos_shift,
            keys_differ_shift: inputs.keys_differ_shift,
            should_branch_shift: inputs.should_branch_shift,
            jalr_low_bit_shift: inputs.jalr_low_bit_shift,
            ram_shift: inputs.ram_shift,
            ram_bits: ram_bits as u8,
            can_pack_digits,
        })
    }

    fn expand_row(&self, sheet: usize, inc: u64, digit: u64) -> BitsRow {
        let mut row = [0_u64; 4];
        if sheet == 0 {
            row[0] = inc;
            let pos = ((digit >> self.pos_shift) & 0x3f) as u32;
            let pos_lo = pos & 0x7;
            let pos_hi = pos >> 3;
            if (digit >> self.should_branch_shift) & 0x1 != 0 {
                row[1] |= 0x1;
            }
            if (digit >> self.jalr_low_bit_shift) & 0x1 != 0 {
                row[1] |= 0x1 << 1;
            }
            if pos_lo != 0 {
                row[1] |= 0x1_u64 << (pos_lo + 1);
            }
            if pos_hi != 0 {
                row[1] |= 0x1_u64 << (pos_hi + 8);
            }
            if (digit >> self.keys_differ_shift) & 0x1 != 0 {
                row[1] |= 0x1_u64 << 16;
            }
        }
        let count = usize::from(self.chunk_counts[sheet]);
        for &c in &self.chunks[sheet][..count] {
            let d = ((digit >> c.digit_shift) & u64::from(c.digit_mask)) as usize;
            if d != 0 {
                let col = usize::from(c.col_start) + d - 1;
                row[col >> 6] |= 0x1_u64 << (col & 0x3f);
            }
        }
        row
    }
}

fn valid_rects(rects: &[Rect], total_rows: usize) -> bool {
    rects.iter().all(|rect| {
        if rect.log_columns > 8 {
            return false;
        }
        let width = 1_usize << rect.log_columns;
        let Some(rect_rows) = 1_usize.checked_shl(rect.log_rows) else {
            return false;
        };
        let Ok(row_start) = usize::try_from(rect.row) else {
            return false;
        };
        rect.column < SHEET_COLUMNS
            && rect.column.is_multiple_of(width)
            && row_start
                .checked_add(rect_rows)
                .is_some_and(|end| end <= total_rows)
    })
}

/// Phase-2 strip range for `rect` excluding the sheet-0 scratch tile
/// `[scratch_start .. cycles)`. Because `rect` is dyadic, at most one
/// contiguous subrange remains outside `[scratch_start .. cycles)`.
fn phase2_rect_range(rect: &Rect, scratch_start: usize, cycles: usize) -> Option<(usize, usize)> {
    let start = usize::try_from(rect.row).ok()?;
    let end = start.checked_add(1_usize.checked_shl(rect.log_rows)?)?;
    if end <= scratch_start || start >= cycles {
        Some((start, end))
    } else if start < scratch_start {
        Some((start, scratch_start))
    } else {
        None
    }
}

fn rect_intersects_scratch(rect: &Rect, scratch_start: usize, cycles: usize) -> bool {
    let Ok(start) = usize::try_from(rect.row) else {
        return true;
    };
    let Some(end) = 1_usize
        .checked_shl(rect.log_rows)
        .and_then(|len| start.checked_add(len))
    else {
        return true;
    };
    start < cycles && end > scratch_start
}

fn overlay_strip_capacity(width: usize, slot_bytes: usize) -> usize {
    let slot_words = slot_bytes / 8;
    if width <= 64 {
        let rows_per_word = 64 / width;
        let max_rows = slot_words
            .saturating_mul(rows_per_word)
            .min(MAX_OVERLAY_STRIP_ROWS);
        (max_rows / rows_per_word).max(1) * rows_per_word
    } else {
        let words_per_row = width / 64;
        (slot_words / words_per_row).max(1)
    }
}

fn overlay_packed_bytes(width: usize, count: usize) -> usize {
    if width <= 64 {
        let rows_per_word = 64 / width;
        count.div_ceil(rows_per_word) * 8
    } else {
        count * (width / 64) * 8
    }
}

/// Packs `strip` rows of `rect` into `dst` (little-endian `u64` words) and
/// reports whether any bit was non-zero.
fn pack_rect_strip(strip: &[BitsRow], rect: &Rect, dst: &mut [u8]) -> bool {
    const WORDS_PER_TASK: usize = 4096;
    let width = 1_usize << rect.log_columns;
    let nonzero = AtomicBool::new(false);
    if width <= 64 {
        let word_idx = rect.column / 64;
        let bit_off = rect.column % 64;
        let mask = u64::MAX >> (64 - width);
        let rows_per_word = 64 / width;
        let packed_words = strip.len().div_ceil(rows_per_word);
        let out = &mut dst[..packed_words * 8];
        out.par_chunks_mut(WORDS_PER_TASK * 8)
            .enumerate()
            .for_each(|(chunk_idx, bytes)| {
                let first_word = chunk_idx * WORDS_PER_TASK;
                let mut chunk_or = 0_u64;
                for (offset, slot) in bytes.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    let w = first_word + offset;
                    let base = w * rows_per_word;
                    let end = (base + rows_per_word).min(strip.len());
                    let mut acc = 0_u64;
                    for (slot_i, row) in strip[base..end].iter().enumerate() {
                        let bits = (row[word_idx] >> bit_off) & mask;
                        acc |= bits << (slot_i * width);
                    }
                    chunk_or |= acc;
                    slot.copy_from_slice(&acc.to_le_bytes());
                }
                if chunk_or != 0 {
                    nonzero.store(true, Ordering::Relaxed);
                }
            });
    } else if width == 128 {
        let word_idx = rect.column / 64;
        let out = &mut dst[..strip.len() * 16];
        out.par_chunks_mut(WORDS_PER_TASK * 16)
            .zip(strip.par_chunks(WORDS_PER_TASK))
            .for_each(|(bytes, rows)| {
                let mut chunk_or = 0_u64;
                for (slot, row) in bytes.as_chunks_mut::<16>().0.iter_mut().zip(rows) {
                    let v0 = row[word_idx];
                    let v1 = row[word_idx + 1];
                    chunk_or |= v0 | v1;
                    slot[..8].copy_from_slice(&v0.to_le_bytes());
                    slot[8..16].copy_from_slice(&v1.to_le_bytes());
                }
                if chunk_or != 0 {
                    nonzero.store(true, Ordering::Relaxed);
                }
            });
    } else {
        let out = &mut dst[..strip.len() * 32];
        out.par_chunks_mut(WORDS_PER_TASK * 32)
            .zip(strip.par_chunks(WORDS_PER_TASK))
            .for_each(|(bytes, rows)| {
                let mut chunk_or = 0_u64;
                for (slot, row) in bytes.as_chunks_mut::<32>().0.iter_mut().zip(rows) {
                    chunk_or |= row[0] | row[1] | row[2] | row[3];
                    slot[..8].copy_from_slice(&row[0].to_le_bytes());
                    slot[8..16].copy_from_slice(&row[1].to_le_bytes());
                    slot[16..24].copy_from_slice(&row[2].to_le_bytes());
                    slot[24..32].copy_from_slice(&row[3].to_le_bytes());
                }
                if chunk_or != 0 {
                    nonzero.store(true, Ordering::Relaxed);
                }
            });
    }
    nonzero.load(Ordering::Relaxed)
}

#[inline]
fn pack_non_ram(digit: u64, ram_shift: u8, ram_bits: u8) -> u32 {
    let rs = u32::from(ram_shift);
    let rb = u32::from(ram_bits);
    let lo_mask = if rs == 0 { 0 } else { (1_u64 << rs) - 1 };
    let hi_shift = rs + rb;
    let hi = if hi_shift >= 64 {
        0
    } else {
        (digit >> hi_shift) << rs
    };
    ((digit & lo_mask) | hi) as u32
}

/// Packs `(inc, digits)` for a sheet-0 tile into 256-row zero-skip blocks.
/// Returns `Some(packed_bytes)` when strictly smaller than raw `count * 16` and
/// within `dst.len()`, else `None` so the caller falls back to raw transfer.
fn pack_native_tile(
    inc: &[u64],
    digits: &[u64],
    ram_shift: u8,
    ram_bits: u8,
    dst: &mut [u8],
) -> Option<usize> {
    let count = inc.len();
    if count == 0 || digits.len() != count {
        return None;
    }
    let num_blocks = count.div_ceil(PACK_BLOCK_ROWS);
    let ram_mask = if ram_bits == 32 {
        u64::from(u32::MAX)
    } else {
        (1_u64 << ram_bits) - 1
    };
    let mut block_words = vec![0_u32; num_blocks];
    block_words
        .par_chunks_mut(PACK_BLOCKS_PER_TASK)
        .enumerate()
        .for_each(|(task_idx, words_out)| {
            let b_start = task_idx * PACK_BLOCKS_PER_TASK;
            for (local_b, slot) in words_out.iter_mut().enumerate() {
                let start = (b_start + local_b) * PACK_BLOCK_ROWS;
                let rows = PACK_BLOCK_ROWS.min(count - start);
                let mut n_ram = 0_usize;
                let mut n_lo = 0_usize;
                let mut n_hi = 0_usize;
                for (&d, &v) in digits[start..start + rows]
                    .iter()
                    .zip(&inc[start..start + rows])
                {
                    if ((d >> ram_shift) & ram_mask) != 0 {
                        n_ram += 1;
                    }
                    if (v as u32) != 0 {
                        n_lo += 1;
                    }
                    if (v >> 32) != 0 {
                        n_hi += 1;
                    }
                }
                *slot = (rows + 24 + n_ram + n_lo + n_hi) as u32;
            }
        });
    let header_words = num_blocks + 1;
    let mut offsets = Vec::with_capacity(header_words);
    let mut cur = u32::try_from(header_words).ok()?;
    for &w in &block_words {
        offsets.push(cur);
        cur = cur.checked_add(w)?;
    }
    offsets.push(cur);
    let total_bytes = (cur as usize).checked_mul(4)?;
    if total_bytes >= count * 16 || total_bytes > dst.len() {
        return None;
    }
    let (hdr_bytes, mut body) = dst[..total_bytes].split_at_mut(header_words * 4);
    for (slot, &off) in hdr_bytes.as_chunks_mut::<4>().0.iter_mut().zip(&offsets) {
        slot.copy_from_slice(&off.to_le_bytes());
    }
    let num_tasks = num_blocks.div_ceil(PACK_BLOCKS_PER_TASK);
    let mut task_slices = Vec::with_capacity(num_tasks);
    for task_idx in 0..num_tasks {
        let b0 = task_idx * PACK_BLOCKS_PER_TASK;
        let b1 = (b0 + PACK_BLOCKS_PER_TASK).min(num_blocks);
        let bytes = ((offsets[b1] - offsets[b0]) as usize) * 4;
        let (head, tail) = body.split_at_mut(bytes);
        task_slices.push(head);
        body = tail;
    }
    task_slices
        .into_par_iter()
        .enumerate()
        .for_each(|(task_idx, mut slice)| {
            let b0 = task_idx * PACK_BLOCKS_PER_TASK;
            let b1 = (b0 + PACK_BLOCKS_PER_TASK).min(num_blocks);
            let mut ram_vals = [0_u32; PACK_BLOCK_ROWS];
            let mut lo_vals = [0_u32; PACK_BLOCK_ROWS];
            let mut hi_vals = [0_u32; PACK_BLOCK_ROWS];
            for (local_b, &blk_words) in block_words[b0..b1].iter().enumerate() {
                let start = (b0 + local_b) * PACK_BLOCK_ROWS;
                let rows = PACK_BLOCK_ROWS.min(count - start);
                let blk_bytes = (blk_words as usize) * 4;
                let (blk, rest) = slice.split_at_mut(blk_bytes);
                slice = rest;
                let words = blk.as_chunks_mut::<4>().0;
                let mut m_ram = [0_u32; 8];
                let mut m_lo = [0_u32; 8];
                let mut m_hi = [0_u32; 8];
                let mut n_ram = 0_usize;
                let mut n_lo = 0_usize;
                let mut n_hi = 0_usize;
                for (local, word) in words[..rows].iter_mut().enumerate() {
                    let i = start + local;
                    let d = digits[i];
                    word.copy_from_slice(&pack_non_ram(d, ram_shift, ram_bits).to_le_bytes());
                    let rv = ((d >> ram_shift) & ram_mask) as u32;
                    let warp = local >> 5;
                    let bit = 1_u32 << (local & 31);
                    if rv != 0 {
                        m_ram[warp] |= bit;
                        ram_vals[n_ram] = rv;
                        n_ram += 1;
                    }
                    let v = inc[i];
                    let lv = v as u32;
                    let hv = (v >> 32) as u32;
                    if lv != 0 {
                        m_lo[warp] |= bit;
                        lo_vals[n_lo] = lv;
                        n_lo += 1;
                    }
                    if hv != 0 {
                        m_hi[warp] |= bit;
                        hi_vals[n_hi] = hv;
                        n_hi += 1;
                    }
                }
                let mut at = rows;
                for &m in &m_ram {
                    words[at].copy_from_slice(&m.to_le_bytes());
                    at += 1;
                }
                for &m in &m_lo {
                    words[at].copy_from_slice(&m.to_le_bytes());
                    at += 1;
                }
                for &m in &m_hi {
                    words[at].copy_from_slice(&m.to_le_bytes());
                    at += 1;
                }
                for &rv in &ram_vals[..n_ram] {
                    words[at].copy_from_slice(&rv.to_le_bytes());
                    at += 1;
                }
                for &lv in &lo_vals[..n_lo] {
                    words[at].copy_from_slice(&lv.to_le_bytes());
                    at += 1;
                }
                for &hv in &hi_vals[..n_hi] {
                    words[at].copy_from_slice(&hv.to_le_bytes());
                    at += 1;
                }
            }
        });
    Some(total_bytes)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OverlayPlan {
    NarrowRect {
        column: usize,
        log_columns: u32,
        start: usize,
        end: usize,
    },
    Masked {
        start: usize,
        end: usize,
        mask: [u64; 4],
    },
}

fn rect_word_mask(rect: &Rect) -> [u64; 4] {
    let width = 1_usize << rect.log_columns;
    let mut mask = [0_u64; 4];
    if width <= 64 {
        let word = rect.column / 64;
        let off = rect.column % 64;
        let m = u64::MAX >> (64 - width);
        mask[word] = m << off;
    } else if width == 128 {
        let word = rect.column / 64;
        mask[word] = u64::MAX;
        mask[word + 1] = u64::MAX;
    } else {
        mask = [u64::MAX; 4];
    }
    mask
}

/// Coalesces Phase-2 rectangles into disjoint row segments so co-located family
/// rectangles scan `host_rows` once instead of once per rectangle.
fn coalesce_phase2_segments(
    rects: &[Rect],
    scratch_start: usize,
    cycles: usize,
) -> Vec<OverlayPlan> {
    let mut active = Vec::with_capacity(rects.len());
    let mut pts = Vec::with_capacity(rects.len() * 2);
    for rect in rects {
        if let Some((r_start, r_end)) = phase2_rect_range(rect, scratch_start, cycles) {
            if r_start < r_end {
                active.push((r_start, r_end, *rect));
                pts.push(r_start);
                pts.push(r_end);
            }
        }
    }
    if pts.is_empty() {
        return Vec::new();
    }
    pts.sort_unstable();
    pts.dedup();
    let mut out: Vec<OverlayPlan> = Vec::new();
    for pair in pts.windows(2) {
        let a = pair[0];
        let b = pair[1];
        let mut count = 0_usize;
        let mut single = None;
        let mut mask = [0_u64; 4];
        for &(r_start, r_end, rect) in &active {
            if r_start <= a && b <= r_end {
                count += 1;
                single = Some(rect);
                let rm = rect_word_mask(&rect);
                for (dst, src) in mask.iter_mut().zip(rm) {
                    *dst |= src;
                }
            }
        }
        if count == 0 {
            continue;
        }
        let plan = match single {
            Some(rect) if count == 1 && rect.log_columns <= 4 => OverlayPlan::NarrowRect {
                column: rect.column,
                log_columns: rect.log_columns,
                start: a,
                end: b,
            },
            _ => OverlayPlan::Masked {
                start: a,
                end: b,
                mask,
            },
        };
        match (out.last_mut(), plan) {
            (
                Some(OverlayPlan::Masked {
                    end: prev_end,
                    mask: prev_mask,
                    ..
                }),
                OverlayPlan::Masked {
                    start,
                    end,
                    mask: next_mask,
                },
            ) if *prev_end == start && *prev_mask == next_mask => {
                *prev_end = end;
            }
            (
                Some(OverlayPlan::NarrowRect {
                    column: pc,
                    log_columns: pl,
                    end: prev_end,
                    ..
                }),
                OverlayPlan::NarrowRect {
                    column,
                    log_columns,
                    start,
                    end,
                },
            ) if *prev_end == start && *pc == column && *pl == log_columns => {
                *prev_end = end;
            }
            _ => out.push(plan),
        }
    }
    out
}

/// Packs a narrow (`width <= 16`) rect strip and trims leading/trailing all-zero
/// `u64` words so padded tails are neither DMA'd nor overlaid.
fn pack_narrow_rect_trimmed(
    strip: &[BitsRow],
    column: usize,
    log_columns: u32,
    dst: &mut [u8],
) -> Option<(usize, usize, usize)> {
    let rect = Rect {
        column,
        row: 0,
        log_columns,
        log_rows: 0,
    };
    let width = 1_usize << log_columns;
    let rows_per_word = 64 / width;
    let packed_words = strip.len().div_ceil(rows_per_word);
    if !pack_rect_strip(strip, &rect, dst) {
        return None;
    }
    let chunks = dst[..packed_words * 8].as_chunks::<8>().0;
    let first_w = chunks.iter().position(|c| *c != [0; 8])?;
    let last_w = chunks.iter().rposition(|c| *c != [0; 8])?;
    let trimmed_bytes = (last_w + 1 - first_w) * 8;
    if first_w != 0 {
        dst.copy_within(first_w * 8..(last_w + 1) * 8, 0);
    }
    let first_row = first_w * rows_per_word;
    let end_row = ((last_w + 1) * rows_per_word).min(strip.len());
    Some((first_row, end_row - first_row, trimmed_bytes))
}

fn active_word_indices(mask: [u64; 4]) -> (u32, [usize; 4], usize) {
    let mut word_mask = 0_u32;
    let mut words = [0_usize; 4];
    let mut k = 0_usize;
    for (w, &m) in mask.iter().enumerate() {
        if m != 0 {
            word_mask |= 1_u32 << w;
            words[k] = w;
            k += 1;
        }
    }
    (word_mask, words, k)
}

/// Counts per-256-row-block packed word sizes across `strip`, returning only
/// nonzero `(block_idx, words)` entries.
fn plan_sparse_overlay_window(
    strip: &[BitsRow],
    mask: [u64; 4],
    words: &[usize],
) -> Vec<(u32, u32)> {
    let count = strip.len();
    let num_blocks = count.div_ceil(PACK_BLOCK_ROWS);
    let k = words.len();
    let mut block_words = vec![0_u32; num_blocks];
    block_words
        .par_chunks_mut(PACK_BLOCKS_PER_TASK)
        .enumerate()
        .for_each(|(task_idx, out)| {
            let b0 = task_idx * PACK_BLOCKS_PER_TASK;
            for (local_b, slot) in out.iter_mut().enumerate() {
                let start = (b0 + local_b) * PACK_BLOCK_ROWS;
                let end = (start + PACK_BLOCK_ROWS).min(count);
                let mut nz = 0_usize;
                for row in &strip[start..end] {
                    for &w in words {
                        let v = row[w] & mask[w];
                        if (v as u32) != 0 {
                            nz += 1;
                        }
                        if (v >> 32) != 0 {
                            nz += 1;
                        }
                    }
                }
                if nz != 0 {
                    *slot = (1 + 16 * k + nz) as u32;
                }
            }
        });
    block_words
        .into_iter()
        .enumerate()
        .filter_map(|(b, w)| (w != 0).then_some((b as u32, w)))
        .collect()
}

/// Packs a batch of nonzero 256-row blocks into `dst` for `bjg_ingress_overlay_sparse`.
fn pack_sparse_overlay_batch(
    strip: &[BitsRow],
    mask: [u64; 4],
    words: &[usize],
    batch: &[(u32, u32)],
    dst: &mut [u8],
) -> usize {
    let count = strip.len();
    let k = words.len();
    let header_words = batch.len();
    let mut offsets = Vec::with_capacity(header_words + 1);
    let mut cur = header_words as u32;
    for &(_, w) in batch {
        offsets.push(cur);
        cur += w;
    }
    offsets.push(cur);
    let total_bytes = (cur as usize) * 4;
    let (hdr_bytes, mut body) = dst[..total_bytes].split_at_mut(header_words * 4);
    for (slot, &off) in hdr_bytes
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(&offsets[..header_words])
    {
        slot.copy_from_slice(&off.to_le_bytes());
    }
    let num_tasks = batch.len().div_ceil(PACK_BLOCKS_PER_TASK);
    let mut task_slices = Vec::with_capacity(num_tasks);
    for task_idx in 0..num_tasks {
        let i0 = task_idx * PACK_BLOCKS_PER_TASK;
        let i1 = (i0 + PACK_BLOCKS_PER_TASK).min(batch.len());
        let bytes = ((offsets[i1] - offsets[i0]) as usize) * 4;
        let (head, tail) = body.split_at_mut(bytes);
        task_slices.push(head);
        body = tail;
    }
    task_slices
        .into_par_iter()
        .enumerate()
        .for_each(|(task_idx, mut slice)| {
            let i0 = task_idx * PACK_BLOCKS_PER_TASK;
            let i1 = (i0 + PACK_BLOCKS_PER_TASK).min(batch.len());
            let mut lo_vals = [[0_u32; PACK_BLOCK_ROWS]; 4];
            let mut hi_vals = [[0_u32; PACK_BLOCK_ROWS]; 4];
            for &(block_idx, bw) in &batch[i0..i1] {
                let blk_bytes = (bw as usize) * 4;
                let (blk, rest) = slice.split_at_mut(blk_bytes);
                slice = rest;
                let out_w = blk.as_chunks_mut::<4>().0;
                out_w[0].copy_from_slice(&block_idx.to_le_bytes());
                let start = (block_idx as usize) * PACK_BLOCK_ROWS;
                let rows = PACK_BLOCK_ROWS.min(count - start);
                let mut m_lo = [[0_u32; 8]; 4];
                let mut m_hi = [[0_u32; 8]; 4];
                let mut n_lo = [0_usize; 4];
                let mut n_hi = [0_usize; 4];
                for local in 0..rows {
                    let row = &strip[start + local];
                    let warp = local >> 5;
                    let bit = 1_u32 << (local & 31);
                    for (j, &w) in words.iter().enumerate() {
                        let v = row[w] & mask[w];
                        let lv = v as u32;
                        let hv = (v >> 32) as u32;
                        if lv != 0 {
                            m_lo[j][warp] |= bit;
                            lo_vals[j][n_lo[j]] = lv;
                            n_lo[j] += 1;
                        }
                        if hv != 0 {
                            m_hi[j][warp] |= bit;
                            hi_vals[j][n_hi[j]] = hv;
                            n_hi[j] += 1;
                        }
                    }
                }
                let mut at = 1_usize;
                for ml in &m_lo[..k] {
                    for &m in ml {
                        out_w[at].copy_from_slice(&m.to_le_bytes());
                        at += 1;
                    }
                }
                for mh in &m_hi[..k] {
                    for &m in mh {
                        out_w[at].copy_from_slice(&m.to_le_bytes());
                        at += 1;
                    }
                }
                for j in 0..k {
                    for &lv in &lo_vals[j][..n_lo[j]] {
                        out_w[at].copy_from_slice(&lv.to_le_bytes());
                        at += 1;
                    }
                    for &hv in &hi_vals[j][..n_hi[j]] {
                        out_w[at].copy_from_slice(&hv.to_le_bytes());
                        at += 1;
                    }
                }
            }
        });
    total_bytes
}

fn copy_u64_slice_par(src: &[u64], dst: &mut [u8]) {
    let byte_len = size_of_val(src);
    // SAFETY: `u64` is plain data with no padding; reading its bytes is valid.
    let src_bytes = unsafe { std::slice::from_raw_parts(src.as_ptr().cast::<u8>(), byte_len) };
    dst.par_chunks_mut(HOST_COPY_CHUNK)
        .zip(src_bytes.par_chunks(HOST_COPY_CHUNK))
        .for_each(|(d, s)| d.copy_from_slice(s));
}

fn align_up_usize(value: usize, align: usize) -> Option<usize> {
    let rem = value % align;
    if rem == 0 {
        Some(value)
    } else {
        value.checked_add(align - rem)
    }
}

fn reserve_top_down(
    top: &mut usize,
    floor: usize,
    actual_bytes: usize,
) -> Result<usize, StageAbort> {
    let padded = align_up_usize(actual_bytes, STAGED_PAYLOAD_ALIGN).ok_or(StageAbort::Failed(
        "staged ingress payload alignment overflow",
    ))?;
    let Some(dst) = top.checked_sub(padded) else {
        return Err(StageAbort::Failed(
            "staged ingress top-down reservation underflow",
        ));
    };
    if dst < floor {
        return Err(StageAbort::Failed(
            "staged ingress payload exceeded arena tail",
        ));
    }
    *top = dst;
    Ok(dst)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StageAbort {
    Cancelled,
    #[cfg(feature = "cuda")]
    Cuda,
    Failed(&'static str),
}

#[derive(Clone, Debug)]
enum StagedIngressOp {
    Fill {
        dst_row: usize,
        count: usize,
        row: BitsRow,
    },
    ExpandPacked {
        dst_row: usize,
        count: usize,
        payload_offset: usize,
    },
    ExpandRaw {
        sheet: u8,
        dst_row: usize,
        count: usize,
        payload_offset: usize,
    },
    OverlayRect {
        dst_row: usize,
        count: usize,
        column: u32,
        width: u32,
        payload_offset: usize,
    },
    OverlaySparse {
        dst_row: usize,
        count: usize,
        active_blocks: u32,
        word_mask: u32,
        payload_offset: usize,
    },
    CopyTail {
        dst_row: usize,
        count: usize,
        payload_offset: usize,
    },
}

impl StagedIngressOp {
    fn payload_offset_mut(&mut self) -> Option<&mut usize> {
        match self {
            Self::Fill { .. } => None,
            Self::ExpandPacked { payload_offset, .. }
            | Self::ExpandRaw { payload_offset, .. }
            | Self::OverlayRect { payload_offset, .. }
            | Self::OverlaySparse { payload_offset, .. }
            | Self::CopyTail { payload_offset, .. } => Some(payload_offset),
        }
    }
}

fn rebase_op_offsets(ops: &mut [StagedIngressOp], base: usize) -> Option<()> {
    for op in ops {
        if let Some(off) = op.payload_offset_mut() {
            *off = off.checked_sub(base)?;
        }
    }
    Some(())
}

struct PackedIngressMeta {
    spec: CompactBitsSpec,
    total_rows: usize,
    cycles: usize,
    expand_end: usize,
    ops: Vec<StagedIngressOp>,
}

trait IngressPayloadSink {
    fn max_chunk_bytes(&self) -> usize;

    fn run_parallel<R: Send>(&self, work: impl FnOnce() -> R + Send) -> R {
        work()
    }

    fn write_op<M: Send>(
        &mut self,
        max_bytes: usize,
        fill: impl FnOnce(&mut [u8]) -> Result<Option<(usize, M)>, StageAbort> + Send,
    ) -> Result<Option<(usize, M)>, StageAbort>;

    fn write_verbatim(&mut self, bytes: &[u8]) -> Result<usize, StageAbort>;
}

fn pack_compact_ingress_into<S: IngressPayloadSink>(
    host_rows: &[BitsRow],
    compact: &CompactIngressInputs<'_>,
    rects: &[Rect],
    upload_bytes: usize,
    sink: &mut S,
) -> Result<Option<PackedIngressMeta>, StageAbort> {
    let total_rows = host_rows.len();
    let cycles = compact.inc.len();
    if compact.digits.len() != cycles || !total_rows.is_multiple_of(cycles) {
        return Ok(None);
    }
    let Some(spec) = CompactBitsSpec::from_inputs(compact) else {
        return Ok(None);
    };
    let Some(native_rows) = spec.sheets.checked_mul(cycles) else {
        return Ok(None);
    };
    if total_rows < native_rows || !valid_rects(rects, total_rows) {
        return Ok(None);
    }
    let max_slot = upload_bytes.min(sink.max_chunk_bytes());
    let Some(tile_rows) = tile_rows_for(cycles, max_slot) else {
        return Ok(None);
    };
    let scratch_start = cycles - tile_rows;
    let slot_bytes = tile_rows * 16;
    let expand_end = compact
        .constant_tail
        .filter(|&tail| tail < cycles)
        .unwrap_or(cycles);

    let mut ops = Vec::new();

    if total_rows > native_rows {
        ops.push(StagedIngressOp::Fill {
            dst_row: native_rows,
            count: total_rows - native_rows,
            row: [0; 4],
        });
    }

    for sheet in 0..spec.sheets {
        let sheet_limit = if sheet == 0 { scratch_start } else { cycles };
        let active = expand_end.min(sheet_limit);
        let mut row = 0;
        while row < active {
            let count = tile_rows.min(active - row);
            let dst_row = sheet * cycles + row;
            let inc_slice = &compact.inc[row..row + count];
            let digit_slice = &compact.digits[row..row + count];
            if sheet == 0 && spec.can_pack_digits {
                if let Some((payload_offset, packed)) = sink.write_op(slot_bytes, |slot| {
                    if let Some(packed_bytes) = pack_native_tile(
                        inc_slice,
                        digit_slice,
                        spec.ram_shift,
                        spec.ram_bits,
                        slot,
                    ) {
                        return Ok(Some((packed_bytes, true)));
                    }
                    let raw_bytes = count * 16;
                    let (inc_dst, digit_dst) = slot[..raw_bytes].split_at_mut(count * 8);
                    copy_u64_slice_par(inc_slice, inc_dst);
                    copy_u64_slice_par(digit_slice, digit_dst);
                    Ok(Some((raw_bytes, false)))
                })? {
                    if packed {
                        ops.push(StagedIngressOp::ExpandPacked {
                            dst_row,
                            count,
                            payload_offset,
                        });
                    } else {
                        ops.push(StagedIngressOp::ExpandRaw {
                            sheet: 0,
                            dst_row,
                            count,
                            payload_offset,
                        });
                    }
                }
            } else {
                let bytes = if sheet == 0 { count * 16 } else { count * 8 };
                if let Some((payload_offset, ())) = sink.write_op(bytes, |slot| {
                    if sheet == 0 {
                        let (inc_dst, digit_dst) = slot.split_at_mut(count * 8);
                        copy_u64_slice_par(inc_slice, inc_dst);
                        copy_u64_slice_par(digit_slice, digit_dst);
                    } else {
                        copy_u64_slice_par(digit_slice, slot);
                    }
                    Ok(Some((bytes, ())))
                })? {
                    ops.push(StagedIngressOp::ExpandRaw {
                        sheet: sheet as u8,
                        dst_row,
                        count,
                        payload_offset,
                    });
                }
            }
            row += count;
        }
        if expand_end < sheet_limit {
            let pad_row =
                spec.expand_row(sheet, compact.inc[expand_end], compact.digits[expand_end]);
            ops.push(StagedIngressOp::Fill {
                dst_row: sheet * cycles + expand_end,
                count: sheet_limit - expand_end,
                row: pad_row,
            });
        }
    }

    for plan in coalesce_phase2_segments(rects, scratch_start, cycles) {
        match plan {
            OverlayPlan::NarrowRect {
                column,
                log_columns,
                start,
                end,
            } => {
                let width = 1_usize << log_columns;
                let max_strip = overlay_strip_capacity(width, slot_bytes);
                let mut cur = start;
                while cur < end {
                    let count = max_strip.min(end - cur);
                    let bytes = overlay_packed_bytes(width, count);
                    let strip = &host_rows[cur..cur + count];
                    if let Some((payload_offset, (first_row, trimmed_count))) =
                        sink.write_op(bytes, |slot| {
                            Ok(
                                pack_narrow_rect_trimmed(strip, column, log_columns, slot).map(
                                    |(first_row, trimmed_count, trimmed_bytes)| {
                                        (trimmed_bytes, (first_row, trimmed_count))
                                    },
                                ),
                            )
                        })?
                    {
                        ops.push(StagedIngressOp::OverlayRect {
                            dst_row: cur + first_row,
                            count: trimmed_count,
                            column: column as u32,
                            width: width as u32,
                            payload_offset,
                        });
                    }
                    cur += count;
                }
            }
            OverlayPlan::Masked { start, end, mask } => {
                let (word_mask, words_arr, k) = active_word_indices(mask);
                let words = &words_arr[..k];
                let slot_words = slot_bytes / 4;
                let mut cur = start;
                while cur < end {
                    let win = MAX_OVERLAY_STRIP_ROWS.min(end - cur);
                    let strip = &host_rows[cur..cur + win];
                    let active_blocks =
                        sink.run_parallel(|| plan_sparse_overlay_window(strip, mask, words));
                    let mut idx = 0;
                    while idx < active_blocks.len() {
                        let mut end_idx = idx;
                        let mut sum_words = 0_usize;
                        while end_idx < active_blocks.len() {
                            let next_words = sum_words + (active_blocks[end_idx].1 as usize) + 1;
                            if next_words > slot_words {
                                break;
                            }
                            sum_words = next_words;
                            end_idx += 1;
                        }
                        let batch = &active_blocks[idx..end_idx];
                        if let Some((payload_offset, n_blocks)) =
                            sink.write_op(slot_bytes, |slot| {
                                let bytes =
                                    pack_sparse_overlay_batch(strip, mask, words, batch, slot);
                                Ok(Some((bytes, batch.len() as u32)))
                            })?
                        {
                            ops.push(StagedIngressOp::OverlaySparse {
                                dst_row: cur,
                                count: win,
                                active_blocks: n_blocks,
                                word_mask,
                                payload_offset,
                            });
                        }
                        idx = end_idx;
                    }
                    cur += win;
                }
            }
        }
    }

    let scratch_has_family = rects
        .iter()
        .any(|rect| rect_intersects_scratch(rect, scratch_start, cycles));
    if expand_end <= scratch_start && !scratch_has_family {
        let pad_row = spec.expand_row(0, compact.inc[expand_end], compact.digits[expand_end]);
        ops.push(StagedIngressOp::Fill {
            dst_row: scratch_start,
            count: tile_rows,
            row: pad_row,
        });
    } else {
        let tail = &host_rows[scratch_start..cycles];
        let byte_len = size_of_val(tail);
        // SAFETY: `BitsRow = [u64; 4]` has no padding; viewing its bytes is valid.
        let tail_bytes =
            unsafe { std::slice::from_raw_parts(tail.as_ptr().cast::<u8>(), byte_len) };
        let payload_offset = sink.write_verbatim(tail_bytes)?;
        ops.push(StagedIngressOp::CopyTail {
            dst_row: scratch_start,
            count: tile_rows,
            payload_offset,
        });
    }

    Ok(Some(PackedIngressMeta {
        spec,
        total_rows,
        cycles,
        expand_end,
        ops,
    }))
}

/// Gate coordinating post-`REDUCE_CYCLES` entry into the arena tail and
/// uncontended full-rate completion for cross-chunk ingress staging.
#[cfg(feature = "cuda")]
#[derive(Debug, Default)]
pub(crate) struct ReduceGate {
    state: Mutex<ReduceGateState>,
    ready: Condvar,
    cancelled: AtomicBool,
    host_quiet: AtomicBool,
    uncontended: AtomicBool,
}

#[cfg(feature = "cuda")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum ReduceGateState {
    #[default]
    Waiting,
    Ready,
    Cancelled,
}

#[cfg(feature = "cuda")]
impl ReduceGate {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn signal_ready(&self) {
        let mut guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if *guard == ReduceGateState::Waiting {
            *guard = ReduceGateState::Ready;
            self.ready.notify_all();
        }
    }

    /// Marks the active cut past its host-heavy stages (entering card-bound
    /// `reduce.cycles`) so background packing may widen without hurting it.
    pub(crate) fn mark_host_quiet(&self) {
        self.host_quiet.store(true, Ordering::Release);
    }

    /// Marks the active cut's GPU work finished so background staging switches
    /// from paced transfers to full-rate uncontended transfers.
    pub(crate) fn mark_uncontended(&self) {
        self.uncontended.store(true, Ordering::Release);
    }

    /// Cancels only if `signal_ready` has not yet fired, preventing deadlock on
    /// a healthy cut that completes without invoking `reduce_cycles_stream`.
    pub(crate) fn cancel_if_waiting(&self) {
        let mut guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if *guard == ReduceGateState::Waiting {
            *guard = ReduceGateState::Cancelled;
            self.cancelled.store(true, Ordering::Release);
            self.ready.notify_all();
        }
    }

    /// Unconditionally cancels any waiting or in-progress staging transfer.
    pub(crate) fn cancel(&self) {
        let mut guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        *guard = ReduceGateState::Cancelled;
        self.cancelled.store(true, Ordering::Release);
        self.ready.notify_all();
    }

    fn wait_ready(&self) -> bool {
        let mut guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        while *guard == ReduceGateState::Waiting {
            guard = self
                .ready
                .wait(guard)
                .unwrap_or_else(PoisonError::into_inner);
        }
        *guard == ReduceGateState::Ready
    }

    fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }

    fn is_host_quiet(&self) -> bool {
        self.host_quiet.load(Ordering::Acquire)
    }

    fn is_uncontended(&self) -> bool {
        self.uncontended.load(Ordering::Acquire)
    }
}

/// Precomputed `ExpandInput` slices staged in the arena tail alongside compact
/// ingress, ready for async D2D copy into `ExpandLayout::inputs[1..5]`.
#[cfg(feature = "cuda")]
#[derive(Debug)]
struct StagedExpandTail {
    pre: Weak<PrecomputedExpandInput>,
    offsets: [usize; 4],
    word_lens: [usize; 4],
}

/// Compact ingress (and optional `ExpandInput`) payload already staged in the
/// dead tail of the working arena for the next chunk cut.
#[cfg(feature = "cuda")]
#[derive(Debug)]
pub(crate) struct StagedIngress {
    arena_addr: usize,
    arena_generation: u64,
    stage_offset: usize,
    stage_len: usize,
    h2d_bytes: u64,
    rows: Weak<[BitsRow]>,
    total_rows: usize,
    cycles: usize,
    expand_end: usize,
    spec: CompactBitsSpec,
    rects: Vec<Rect>,
    ops: Vec<StagedIngressOp>,
    expand: Option<StagedExpandTail>,
}

/// Outcome of staged or on-demand compact ingress.
#[cfg(feature = "cuda")]
pub(crate) struct StagedIngressResult {
    pub claimed: ClaimedRows,
    pub expand_tables: Option<[DeviceTable<u64>; 4]>,
}

#[cfg(feature = "cuda")]
const STAGED_INGRESS_PANIC: &str = "staged ingress worker panicked";

/// In-flight background staging worker for the next chunk's compact ingress.
/// Joining or dropping always waits for the worker to exit so neither the
/// witness nor the device handle outlives the request.
#[cfg(feature = "cuda")]
#[derive(Debug)]
pub(crate) struct PendingIngress {
    gate: Arc<ReduceGate>,
    prior_expand: Option<Arc<ReduceGate>>,
    worker: Option<JoinHandle<Option<StagedIngress>>>,
}

#[cfg(feature = "cuda")]
impl PendingIngress {
    pub(crate) fn join(mut self) -> Result<Option<StagedIngress>, &'static str> {
        let Some(handle) = self.worker.take() else {
            return Ok(None);
        };
        handle.join().map_err(|_| STAGED_INGRESS_PANIC)
    }
}

#[cfg(feature = "cuda")]
impl Drop for PendingIngress {
    fn drop(&mut self) {
        if let Some(handle) = self.worker.take() {
            self.gate.cancel();
            if let Some(expand) = &self.prior_expand {
                expand.cancel();
            }
            let _ = handle.join();
        }
    }
}

#[cfg(feature = "cuda")]
fn check_staging_cuda_status(device: &DeviceInner, op: &'static str, status: Status) -> bool {
    if status == SUCCESS {
        return true;
    }
    device.record_fault(GpuError::from_status(op, status));
    false
}

#[cfg(feature = "cuda")]
fn drain_staging_abort(device: &DeviceInner) {
    // SAFETY: drain partial staging transfers before dropping `device`.
    let status = unsafe { cuda_stream_synchronize(device.staging.stream) };
    let _ = check_staging_cuda_status(device, "cudaStreamSynchronize", status);
}

#[cfg(feature = "cuda")]
pub(crate) struct StagedIngressTarget {
    pub chunk: usize,
    pub device: Arc<DeviceInner>,
    pub plan_bytes: u64,
    pub open_high_water: u64,
    pub gate: Arc<ReduceGate>,
    pub prior_expand: Option<Arc<ReduceGate>>,
}

#[cfg(feature = "cuda")]
static STAGING_PACK_POOL: OnceLock<Option<ThreadPool>> = OnceLock::new();

#[cfg(feature = "cuda")]
fn build_pack_pool(threads: usize, prefix: &'static str) -> Option<ThreadPool> {
    let max_threads = rayon::current_num_threads().max(1);
    let count = threads.clamp(1, max_threads);
    ThreadPoolBuilder::new()
        .num_threads(count)
        .thread_name(move |idx| format!("{prefix}-{idx}"))
        .build()
        .ok()
}

#[cfg(feature = "cuda")]
fn staging_pack_pool() -> Option<&'static ThreadPool> {
    let init = || build_pack_pool(STAGING_PACK_THREADS, "bj-ingress-pack");
    STAGING_PACK_POOL.get_or_init(init).as_ref()
}

#[cfg(feature = "cuda")]
fn run_pack<R: Send>(pool: &ThreadPool, gate: &ReduceGate, work: impl FnOnce() -> R + Send) -> R {
    if gate.is_uncontended() || gate.is_host_quiet() {
        work()
    } else {
        pool.install(work)
    }
}

#[cfg(feature = "cuda")]
struct StagingStreamEngine<'a> {
    device: &'a DeviceInner,
    gate: &'a ReduceGate,
    pool: &'a ThreadPool,
    unwind_armed: Option<&'a Cell<bool>>,
    slot_idx: usize,
    slot_in_flight: [bool; 2],
    h2d_bytes_paced: u64,
    h2d_bytes_uncontended: u64,
}

#[cfg(feature = "cuda")]
impl<'a> StagingStreamEngine<'a> {
    fn new(
        device: &'a DeviceInner,
        gate: &'a ReduceGate,
        pool: &'a ThreadPool,
        unwind_armed: Option<&'a Cell<bool>>,
    ) -> Self {
        Self {
            device,
            gate,
            pool,
            unwind_armed,
            slot_idx: 0,
            slot_in_flight: [false; 2],
            h2d_bytes_paced: 0,
            h2d_bytes_uncontended: 0,
        }
    }

    fn total_h2d_bytes(&self) -> u64 {
        self.h2d_bytes_paced
            .saturating_add(self.h2d_bytes_uncontended)
    }

    fn wait_slot(&mut self, slot: usize) -> Result<(), StageAbort> {
        if !self.slot_in_flight[slot] {
            return Ok(());
        }
        // SAFETY: `slots[slot].done` was recorded on `staging.stream` for this device.
        let status = unsafe { cuda_event_synchronize(self.device.staging.slots[slot].done) };
        if !check_staging_cuda_status(self.device, "cudaEventSynchronize", status) {
            return Err(StageAbort::Cuda);
        }
        self.slot_in_flight[slot] = false;
        Ok(())
    }

    fn fill_and_enqueue<M: Send>(
        &mut self,
        max_bytes: usize,
        fill: impl FnOnce(&mut [u8]) -> Result<Option<(usize, M)>, StageAbort> + Send,
        reserve_dst: impl FnOnce(usize) -> Result<usize, StageAbort>,
    ) -> Result<Option<(usize, M)>, StageAbort> {
        if self.gate.is_cancelled() {
            return Err(StageAbort::Cancelled);
        }
        if max_bytes == 0 || max_bytes > self.device.staging.slot_bytes {
            return Err(StageAbort::Failed(
                "staged ingress chunk exceeded staging slot",
            ));
        }
        let s = self.slot_idx;
        self.wait_slot(s)?;
        // SAFETY: the caller already synchronized `device.staging.stream` via
        // `TailCursor::bind_cuda()` before this worker's first slot borrow,
        // `wait_slot(s)` confirmed this worker's prior DMA on `slots[s]` ended,
        // only this worker accesses `device.staging.slots`, and `max_bytes <= slot_bytes`.
        let host = unsafe {
            std::slice::from_raw_parts_mut(
                self.device.staging.slots[s].host.cast::<u8>(),
                max_bytes,
            )
        };
        let Some((actual_bytes, meta)) = run_pack(self.pool, self.gate, || fill(host))? else {
            return Ok(None);
        };
        if actual_bytes == 0 {
            return Ok(None);
        }
        if actual_bytes > max_bytes {
            return Err(StageAbort::Failed(
                "staged ingress packed size exceeded slot bound",
            ));
        }
        let arena_offset = reserve_dst(actual_bytes)?;
        self.enqueue_slot(s, arena_offset, actual_bytes)?;
        Ok(Some((arena_offset, meta)))
    }

    fn enqueue_slot(
        &mut self,
        slot: usize,
        arena_offset: usize,
        bytes: usize,
    ) -> Result<(), StageAbort> {
        let uncontended = self.gate.is_uncontended();
        if !uncontended {
            // Drain the preceding copy so `staging.stream` empties between slots and
            // lets higher-priority main-stream H2D copies claim the copy engine.
            self.wait_slot(slot ^ 1)?;
        }
        if self.gate.is_cancelled() {
            return Err(StageAbort::Cancelled);
        }
        let dst = self.device.arena.wrapping_byte_add(arena_offset);
        let src = self.device.staging.slots[slot].host.cast_const();
        // SAFETY: `[arena_offset .. arena_offset + bytes)` lies inside the validated dead
        // arena tail and `slots[slot].host` is an idle pinned buffer of at least `bytes`.
        let status = unsafe {
            cuda_memcpy_async(
                dst,
                src,
                bytes,
                MEMCPY_HOST_TO_DEVICE,
                self.device.staging.stream,
            )
        };
        if !check_staging_cuda_status(self.device, "cudaMemcpyAsync", status) {
            return Err(StageAbort::Cuda);
        }
        if let Some(armed) = self.unwind_armed {
            armed.set(true);
        }
        if uncontended {
            self.h2d_bytes_uncontended = self.h2d_bytes_uncontended.saturating_add(bytes as u64);
        } else {
            self.h2d_bytes_paced = self.h2d_bytes_paced.saturating_add(bytes as u64);
        }
        // SAFETY: `slots[slot].done` and `staging.stream` belong to `device`.
        let status = unsafe {
            cuda_event_record(
                self.device.staging.slots[slot].done,
                self.device.staging.stream,
            )
        };
        if !check_staging_cuda_status(self.device, "cudaEventRecord", status) {
            return Err(StageAbort::Cuda);
        }
        self.slot_in_flight[slot] = true;
        self.slot_idx ^= 1;
        Ok(())
    }

    fn stream_host_bytes(&mut self, arena_offset: usize, bytes: &[u8]) -> Result<(), StageAbort> {
        let mut at = 0;
        while at < bytes.len() {
            if self.gate.is_cancelled() {
                return Err(StageAbort::Cancelled);
            }
            let chunk_cap = if self.gate.is_uncontended() {
                self.device.staging.slot_bytes
            } else {
                STAGING_STREAM_CHUNK_BYTES.min(self.device.staging.slot_bytes)
            };
            let len = chunk_cap.min(bytes.len() - at);
            let s = self.slot_idx;
            self.wait_slot(s)?;
            // SAFETY: `wait_slot(s)` confirmed `slots[s].host` is idle and `len <= slot_bytes`.
            let host = unsafe {
                std::slice::from_raw_parts_mut(self.device.staging.slots[s].host.cast::<u8>(), len)
            };
            let src = &bytes[at..at + len];
            run_pack(self.pool, self.gate, || {
                host.par_chunks_mut(HOST_COPY_CHUNK)
                    .zip(src.par_chunks(HOST_COPY_CHUNK))
                    .for_each(|(d, s)| d.copy_from_slice(s));
            });
            self.enqueue_slot(s, arena_offset + at, len)?;
            at += len;
        }
        Ok(())
    }

    fn record_done(&self) -> Result<(), StageAbort> {
        // SAFETY: `staging.done` and `staging.stream` belong to `device`.
        let status =
            unsafe { cuda_event_record(self.device.staging.done, self.device.staging.stream) };
        if !check_staging_cuda_status(self.device, "cudaEventRecord", status) {
            return Err(StageAbort::Cuda);
        }
        Ok(())
    }
}

#[cfg(feature = "cuda")]
struct StagingUnwindDrain<'a> {
    device: &'a DeviceInner,
    armed: Cell<bool>,
}

#[cfg(feature = "cuda")]
impl Drop for StagingUnwindDrain<'_> {
    fn drop(&mut self) {
        if self.armed.get() && thread::panicking() {
            drain_staging_abort(self.device);
        }
    }
}

#[cfg(feature = "cuda")]
struct TailCursor<'a> {
    device: &'a DeviceInner,
    gate: &'a ReduceGate,
    prior_expand: Option<&'a ReduceGate>,
    open_end: usize,
    floor: usize,
    initial_top: usize,
    top: usize,
    cuda_bound: bool,
    waited_reduce: bool,
    gate_wait_time: Duration,
}

#[cfg(feature = "cuda")]
impl TailCursor<'_> {
    fn bind_cuda(&mut self) -> Result<(), StageAbort> {
        if self.cuda_bound {
            return Ok(());
        }
        if let Some(expand_gate) = self.prior_expand {
            let started = Instant::now();
            let ready = expand_gate.wait_ready();
            self.gate_wait_time += started.elapsed();
            if !ready {
                return Err(StageAbort::Cancelled);
            }
        }
        if self.gate.is_cancelled() {
            return Err(StageAbort::Cancelled);
        }
        // SAFETY: bind this worker to `device.ordinal`, drain any prior staging copy,
        // and order after the active cut's staged expansion when present.
        unsafe {
            if !check_staging_cuda_status(
                self.device,
                "cudaSetDevice",
                cuda_set_device(self.device.ordinal),
            ) {
                return Err(StageAbort::Cuda);
            }
            if !check_staging_cuda_status(
                self.device,
                "cudaStreamSynchronize",
                cuda_stream_synchronize(self.device.staging.stream),
            ) {
                return Err(StageAbort::Cuda);
            }
            if self.prior_expand.is_some()
                && !check_staging_cuda_status(
                    self.device,
                    "cudaStreamWaitEvent",
                    cuda_stream_wait_event(
                        self.device.staging.stream,
                        self.device.staging.after_expand,
                        0,
                    ),
                )
            {
                return Err(StageAbort::Cuda);
            }
        }
        self.cuda_bound = true;
        Ok(())
    }

    fn reserve(&mut self, actual_bytes: usize) -> Result<usize, StageAbort> {
        let mut candidate = self.top;
        let dst = reserve_top_down(&mut candidate, self.open_end, actual_bytes)?;
        if dst < self.floor {
            let started = Instant::now();
            let ready = self.gate.wait_ready();
            self.gate_wait_time += started.elapsed();
            if !ready {
                return Err(StageAbort::Cancelled);
            }
            self.bind_cuda()?;
            if !self.waited_reduce {
                // SAFETY: `after_reduce` and `staging.stream` belong to `device`.
                let status = unsafe {
                    cuda_stream_wait_event(
                        self.device.staging.stream,
                        self.device.staging.after_reduce,
                        0,
                    )
                };
                if !check_staging_cuda_status(self.device, "cudaStreamWaitEvent", status) {
                    return Err(StageAbort::Cuda);
                }
                self.waited_reduce = true;
            }
            self.floor = self.open_end;
        } else {
            self.bind_cuda()?;
        }
        self.top = dst;
        Ok(dst)
    }
}

/// Unified top-down arena-tail sink: streams directly into `[plan_end .. capacity)`
/// on `device.staging.stream` and seamlessly crosses into `[open_end .. plan_end)`
/// after `after_reduce` if a payload exceeds `tail_above_plan`.
#[cfg(feature = "cuda")]
struct ArenaTailSink<'a> {
    engine: StagingStreamEngine<'a>,
    cursor: TailCursor<'a>,
}

#[cfg(feature = "cuda")]
impl<'a> ArenaTailSink<'a> {
    fn new(
        device: &'a DeviceInner,
        gate: &'a ReduceGate,
        prior_expand: Option<&'a ReduceGate>,
        pool: &'a ThreadPool,
        (plan_end, open_end, capacity): (usize, usize, usize),
        unwind_armed: Option<&'a Cell<bool>>,
    ) -> Self {
        let initial_top = capacity & !(STAGED_PAYLOAD_ALIGN - 1);
        Self {
            engine: StagingStreamEngine::new(device, gate, pool, unwind_armed),
            cursor: TailCursor {
                device,
                gate,
                prior_expand,
                open_end,
                floor: plan_end.max(open_end),
                initial_top,
                top: initial_top,
                cuda_bound: false,
                waited_reduce: false,
                gate_wait_time: Duration::ZERO,
            },
        }
    }

    fn stage_offset(&self) -> usize {
        self.cursor.top
    }

    fn stage_len(&self) -> usize {
        self.cursor.initial_top.saturating_sub(self.cursor.top)
    }

    fn write_expand(
        &mut self,
        pre: &Arc<PrecomputedExpandInput>,
    ) -> Result<StagedExpandTail, StageAbort> {
        let slices = [
            pre.checkpoints.as_slice(),
            pre.explicit.as_slice(),
            pre.tape.as_slice(),
            pre.patches.as_slice(),
        ];
        let mut offsets = [0_usize; 4];
        let mut word_lens = [0_usize; 4];
        for (idx, words) in slices.into_iter().enumerate() {
            word_lens[idx] = words.len();
            if words.is_empty() {
                offsets[idx] = self.cursor.top;
                continue;
            }
            let byte_len = size_of_val(words);
            // SAFETY: `u64` has no padding; viewing its bytes is valid.
            let bytes =
                unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), byte_len) };
            offsets[idx] = self.write_verbatim(bytes)?;
        }
        Ok(StagedExpandTail {
            pre: Arc::downgrade(pre),
            offsets,
            word_lens,
        })
    }

    fn finish(&mut self) -> Result<(), StageAbort> {
        if self.cursor.cuda_bound {
            self.engine.record_done()?;
        }
        Ok(())
    }
}

#[cfg(feature = "cuda")]
impl IngressPayloadSink for ArenaTailSink<'_> {
    fn max_chunk_bytes(&self) -> usize {
        self.engine.device.staging.slot_bytes
    }

    fn run_parallel<R: Send>(&self, work: impl FnOnce() -> R + Send) -> R {
        run_pack(self.engine.pool, self.engine.gate, work)
    }

    fn write_op<M: Send>(
        &mut self,
        max_bytes: usize,
        fill: impl FnOnce(&mut [u8]) -> Result<Option<(usize, M)>, StageAbort> + Send,
    ) -> Result<Option<(usize, M)>, StageAbort> {
        // Synchronize `device.staging.stream` (and order after any prior staged
        // expansion) before borrowing a pinned slot that a previous worker's DMA
        // could still be reading.
        self.cursor.bind_cuda()?;
        let cursor = &mut self.cursor;
        self.engine
            .fill_and_enqueue(max_bytes, fill, |actual_bytes| cursor.reserve(actual_bytes))
    }

    fn write_verbatim(&mut self, bytes: &[u8]) -> Result<usize, StageAbort> {
        let arena_offset = self.cursor.reserve(bytes.len())?;
        self.engine.stream_host_bytes(arena_offset, bytes)?;
        Ok(arena_offset)
    }
}

#[cfg(feature = "cuda")]
fn expand_tail_bytes(pre: &PrecomputedExpandInput) -> Option<usize> {
    let mut total = 0_usize;
    for words in [
        pre.checkpoints.as_slice(),
        pre.explicit.as_slice(),
        pre.tape.as_slice(),
        pre.patches.as_slice(),
    ] {
        let bytes = words.len().checked_mul(size_of::<u64>())?;
        let aligned = align_up_usize(bytes, STAGED_PAYLOAD_ALIGN)?;
        total = total.checked_add(aligned)?;
    }
    Some(total)
}

/// Spawns a background worker to pack and DMA `source`'s compact ingress (and
/// optional precomputed `ExpandInput`) into the dead tail of `target.device`'s
/// arena.
#[cfg(feature = "cuda")]
pub(crate) fn spawn_staged_ingress(
    target: StagedIngressTarget,
    source: CompactIngressSource,
    expand: Option<Arc<PrecomputedExpandInput>>,
    rects: Vec<Rect>,
    upload_bytes: usize,
) -> Option<PendingIngress> {
    if !target.device.staging.is_ready()
        || target.device.arena.is_null()
        || target.device.arena_generation() == 0
    {
        return None;
    }
    let capacity = target.device.arena_capacity();
    let plan_end = usize::try_from(target.plan_bytes)
        .ok()
        .and_then(|v| align_up_usize(v, STAGED_PAYLOAD_ALIGN))?;
    let open_end = usize::try_from(target.open_high_water)
        .ok()
        .and_then(|v| align_up_usize(v, STAGED_PAYLOAD_ALIGN))?;
    if plan_end > capacity || open_end > capacity {
        return None;
    }
    let tail_above_plan = capacity - plan_end;
    let tail_above_open = capacity - open_end;
    if tail_above_open < (1 << 20) {
        return None;
    }
    let gate_handle = Arc::clone(&target.gate);
    let prior_expand_handle = target.prior_expand.clone();
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    let worker = match Builder::new()
        .name("bj-ingress-stage".into())
        .spawn(move || {
            tracing::dispatcher::with_default(&dispatch, || {
                let started = Instant::now();
                let span = tracing::info_span!(
                    "cuda.whir.staged_ingress_worker",
                    chunk = target.chunk,
                    tail_above_plan,
                    tail_above_open,
                    h2d_bytes_paced = Empty,
                    h2d_bytes_uncontended = Empty,
                    expand_bytes = Empty,
                    waited_reduce = Empty,
                    gate_wait_ms = Empty,
                    total_ms = Empty,
                );
                let _entered = span.enter();
                let StagedIngressTarget {
                    device,
                    gate,
                    prior_expand,
                    ..
                } = target;
                let arena_addr = device.arena.addr();
                let arena_generation = device.arena_generation();
                let rows_weak = Arc::downgrade(source.rows());
                let unwind_drain = StagingUnwindDrain {
                    device: &device,
                    armed: Cell::new(false),
                };
                let unwind_armed = Some(&unwind_drain.armed);
                // Initialize on this OS thread (outside any caller expansion pool)
                // so `rayon::current_num_threads()` sees the global pool size.
                let Some(pool) = staging_pack_pool() else {
                    tracing::debug!("CUDA staged ingress packing pool unavailable");
                    return None;
                };
                let mut sink = ArenaTailSink::new(
                    &device,
                    &gate,
                    prior_expand.as_deref(),
                    pool,
                    (plan_end, open_end, capacity),
                    unwind_armed,
                );
                let packed = {
                    let compact = source.compact_inputs()?;
                    pack_compact_ingress_into(
                        source.rows(),
                        &compact,
                        &rects,
                        upload_bytes,
                        &mut sink,
                    )
                };
                drop(source);
                let mut meta = match packed {
                    Ok(Some(meta)) => meta,
                    Ok(None) => {
                        if sink.cursor.cuda_bound {
                            drain_staging_abort(&device);
                        }
                        return None;
                    }
                    Err(abort) => {
                        if let StageAbort::Failed(reason) = abort {
                            tracing::debug!(reason, "staged ingress aborted");
                        }
                        if sink.cursor.cuda_bound {
                            drain_staging_abort(&device);
                        }
                        return None;
                    }
                };
                let remaining_tail = sink.cursor.top.saturating_sub(open_end);
                let expand_bytes = expand
                    .as_ref()
                    .and_then(|pre| expand_tail_bytes(pre))
                    .filter(|&bytes| bytes <= remaining_tail);
                let staged_expand = match (expand, expand_bytes) {
                    (Some(pre), Some(_)) => {
                        let res = sink.write_expand(&pre);
                        drop(pre);
                        match res {
                            Ok(tail) => Some(tail),
                            Err(StageAbort::Cancelled) => {
                                // Compact ingress is already staged above `cursor.top`;
                                // finish without expand so ingress still hits.
                                None
                            }
                            Err(abort) => {
                                if let StageAbort::Failed(reason) = abort {
                                    tracing::debug!(reason, "staged expand input aborted");
                                }
                                if sink.cursor.cuda_bound {
                                    drain_staging_abort(&device);
                                }
                                return None;
                            }
                        }
                    }
                    _ => None,
                };
                if let Err(abort) = sink.finish() {
                    if let StageAbort::Failed(reason) = abort {
                        tracing::debug!(reason, "staged ingress finish aborted");
                    }
                    if sink.cursor.cuda_bound {
                        drain_staging_abort(&device);
                    }
                    return None;
                }
                let stage_offset = sink.stage_offset();
                let stage_len = sink.stage_len();
                let h2d_bytes_paced = sink.engine.h2d_bytes_paced;
                let h2d_bytes_uncontended = sink.engine.h2d_bytes_uncontended;
                let h2d_bytes = sink.engine.total_h2d_bytes();
                let waited_reduce = sink.cursor.waited_reduce;
                let gate_wait_ms = sink.cursor.gate_wait_time.as_secs_f64() * 1e3;
                let cuda_bound = sink.cursor.cuda_bound;
                let rebase_failed = stage_len != 0
                    && h2d_bytes != 0
                    && rebase_op_offsets(&mut meta.ops, stage_offset).is_none();
                if stage_len == 0 || h2d_bytes == 0 || rebase_failed {
                    if rebase_failed {
                        tracing::debug!("CUDA staged ingress offset rebase underflow");
                    }
                    if cuda_bound {
                        drain_staging_abort(&device);
                    }
                    return None;
                }
                let total_ms = started.elapsed().as_secs_f64() * 1e3;
                let _ = span.record("h2d_bytes_paced", h2d_bytes_paced);
                let _ = span.record("h2d_bytes_uncontended", h2d_bytes_uncontended);
                let _ = span.record(
                    "expand_bytes",
                    staged_expand.as_ref().and(expand_bytes).unwrap_or(0) as u64,
                );
                let _ = span.record("waited_reduce", waited_reduce);
                let _ = span.record("gate_wait_ms", gate_wait_ms);
                let _ = span.record("total_ms", total_ms);
                drop(unwind_drain);
                drop(device);
                Some(StagedIngress {
                    arena_addr,
                    arena_generation,
                    stage_offset,
                    stage_len,
                    h2d_bytes,
                    rows: rows_weak,
                    total_rows: meta.total_rows,
                    cycles: meta.cycles,
                    expand_end: meta.expand_end,
                    spec: meta.spec,
                    rects,
                    ops: meta.ops,
                    expand: staged_expand,
                })
            })
        }) {
        Ok(worker) => worker,
        Err(error) => {
            tracing::debug!(%error, "failed to spawn CUDA staged ingress worker");
            return None;
        }
    };
    Some(PendingIngress {
        gate: gate_handle,
        prior_expand: prior_expand_handle,
        worker: Some(worker),
    })
}

/// Expands a pre-staged compact ingress from the dead arena tail when `staged`
/// matches this cut's arena and inputs (and async-D2D-copies any staged
/// `ExpandInput` into `layout.inputs[1..5]`), otherwise falls back to on-demand
/// [`stage_rows_compact`].
#[cfg(feature = "cuda")]
pub(crate) fn stage_rows_compact_or_staged(
    ctx: &ProofContext,
    offset: u64,
    host_rows: &Arc<[BitsRow]>,
    compact: CompactIngressInputs<'_>,
    rects: &[Rect],
    staged: Option<StagedIngress>,
    d2d_expand: Option<([TableId<u64>; 4], &Arc<PrecomputedExpandInput>)>,
) -> Result<Option<StagedIngressResult>, FoldedWhirError> {
    if let Some(staged) = staged {
        if let Some(result) =
            try_expand_staged_ingress(ctx, offset, host_rows, &compact, rects, staged, d2d_expand)?
        {
            return Ok(Some(result));
        }
        ctx.drain_staged_ingress()?;
    }
    Ok(
        stage_rows_compact(ctx, offset, host_rows, compact, rects)?.map(|claimed| {
            StagedIngressResult {
                claimed,
                expand_tables: None,
            }
        }),
    )
}

#[cfg(feature = "cuda")]
fn try_expand_staged_ingress(
    ctx: &ProofContext,
    offset: u64,
    host_rows: &Arc<[BitsRow]>,
    compact: &CompactIngressInputs<'_>,
    rects: &[Rect],
    staged: StagedIngress,
    d2d_expand: Option<([TableId<u64>; 4], &Arc<PrecomputedExpandInput>)>,
) -> Result<Option<StagedIngressResult>, FoldedWhirError> {
    let device = ctx.device();
    let total_rows = host_rows.len();
    if rows_offset(&device.plan, total_rows) != Some(offset) {
        return Err(FoldedWhirError::Binding);
    }
    let cycles = compact.inc.len();
    if compact.digits.len() != cycles || !total_rows.is_multiple_of(cycles) {
        return Ok(None);
    }
    let Some(spec) = CompactBitsSpec::from_inputs(compact) else {
        return Ok(None);
    };
    let expand_end = compact
        .constant_tail
        .filter(|&tail| tail < cycles)
        .unwrap_or(cycles);
    let total_bytes = total_rows
        .checked_mul(size_of::<BitsRow>())
        .ok_or(FoldedWhirError::Geometry)?;
    let committed_end = offset
        .checked_add(total_bytes as u64)
        .ok_or(FoldedWhirError::Geometry)?;
    let stage_start = staged.stage_offset as u64;
    let Some(stage_end) = stage_start.checked_add(staged.stage_len as u64) else {
        return Ok(None);
    };
    let rows_match = staged
        .rows
        .upgrade()
        .is_some_and(|rows| Arc::ptr_eq(&rows, host_rows));
    let disjoint = committed_end <= stage_start || stage_end <= offset;
    if staged.arena_addr != device.arena.addr()
        || staged.arena_generation != device.arena_generation()
        || staged.h2d_bytes == 0
        || !rows_match
        || staged.total_rows != total_rows
        || staged.cycles != cycles
        || staged.expand_end != expand_end
        || staged.spec != spec
        || staged.rects.as_slice() != rects
        || stage_end > device.arena_capacity() as u64
        || committed_end > device.plan.bytes()
        || !disjoint
    {
        return Ok(None);
    }

    let _span = tracing::info_span!(
        "cuda.whir.staged_ingress_expand",
        rows = total_rows,
        staged_bytes = staged.stage_len,
        ops = staged.ops.len(),
    )
    .entered();

    let mut claimed = ClaimedRows::claim(ctx.whir_workspace(), total_rows)?;
    #[cfg(feature = "test-utils")]
    vram::mark(
        "ingress",
        device.compute.addr(),
        ctx.scratch().addr(),
        claimed.claim.generation,
    );

    let d2d = d2d_expand.and_then(|(ids, pre)| {
        let tail = staged.expand.as_ref()?;
        if !tail.pre.upgrade().is_some_and(|p| Arc::ptr_eq(&p, pre)) {
            return None;
        }
        let expected_lens = [
            pre.checkpoints.len(),
            pre.explicit.len(),
            pre.tape.len(),
            pre.patches.len(),
        ];
        if tail.word_lens != expected_lens {
            return None;
        }
        let mut reserved = Vec::with_capacity(4);
        let mut copies = Vec::with_capacity(4);
        for (idx, &id) in ids.iter().enumerate() {
            let src_start = tail.offsets[idx] as u64;
            let bytes = (tail.word_lens[idx] as u64).checked_mul(size_of::<u64>() as u64)?;
            let src_end = src_start.checked_add(bytes)?;
            if src_start < stage_start || src_end > stage_end {
                return None;
            }
            let table = ctx.reserve(id, tail.word_lens[idx]).ok()?;
            if bytes > 0 {
                let dst_start = table.device().addr().checked_sub(device.arena.addr())? as u64;
                let dst_end = dst_start.checked_add(bytes)?;
                let disjoint_stage = dst_end <= stage_start || stage_end <= dst_start;
                let disjoint_rows = dst_end <= offset || committed_end <= dst_start;
                if !disjoint_stage || !disjoint_rows {
                    return None;
                }
            }
            copies.push(tail.offsets[idx]);
            reserved.push(table);
        }
        let tables: [DeviceTable<u64>; 4] = reserved.try_into().ok()?;
        let offsets: [usize; 4] = copies.try_into().ok()?;
        Some((offsets, tables))
    });
    let copy_refs: Vec<(usize, &DeviceTable<u64>)> = d2d
        .as_ref()
        .map(|(offsets, tables)| offsets.iter().copied().zip(tables.iter()).collect())
        .unwrap_or_default();

    let base_start = usize::try_from(offset).map_err(|_| FoldedWhirError::Geometry)?;
    let base_addr = device.arena.wrapping_byte_add(base_start).addr() as u64;
    let stage_base = device.arena.wrapping_byte_add(staged.stage_offset);
    let stage_base_addr = stage_base.addr() as u64;

    let order_copy = stage_start < device.plan.bytes();
    ctx.expand_staged_ingress(order_copy, &copy_refs, |stream, check| {
        for op in &staged.ops {
            match *op {
                StagedIngressOp::Fill {
                    dst_row,
                    count,
                    row,
                } => {
                    let args = IngressFillArgs {
                        dst: base_addr + (dst_row as u64) * 32,
                        count: count as u64,
                        row,
                    };
                    // SAFETY: `args.dst` spans `count` rows inside `committed rows`.
                    let status = unsafe { bjg_ingress_fill_row(&raw const args, stream) };
                    check("bjg_ingress_fill_row", status)?;
                }
                StagedIngressOp::ExpandPacked {
                    dst_row,
                    count,
                    payload_offset,
                } => {
                    let args = IngressExpandPackedArgs {
                        packed: stage_base_addr + payload_offset as u64,
                        dst: base_addr + (dst_row as u64) * 32,
                        count: count as u64,
                        chunks: spec.chunks[0],
                        chunk_count: spec.chunk_counts[0],
                        sheet: 0,
                        pos_shift: spec.pos_shift,
                        keys_differ_shift: spec.keys_differ_shift,
                        should_branch_shift: spec.should_branch_shift,
                        jalr_low_bit_shift: spec.jalr_low_bit_shift,
                        ram_shift: spec.ram_shift,
                        ram_bits: spec.ram_bits,
                    };
                    // SAFETY: `args.packed` is in staged tail and `args.dst` in `committed rows`.
                    let status = unsafe { bjg_ingress_expand_tile_packed(&raw const args, stream) };
                    check("bjg_ingress_expand_tile_packed", status)?;
                }
                StagedIngressOp::ExpandRaw {
                    sheet,
                    dst_row,
                    count,
                    payload_offset,
                } => {
                    let src = stage_base_addr + payload_offset as u64;
                    let sheet_idx = usize::from(sheet);
                    let args = IngressExpandArgs {
                        inc: if sheet == 0 { src } else { 0 },
                        digits: if sheet == 0 {
                            src + (count as u64) * 8
                        } else {
                            src
                        },
                        dst: base_addr + (dst_row as u64) * 32,
                        count: count as u64,
                        chunks: spec.chunks[sheet_idx],
                        chunk_count: spec.chunk_counts[sheet_idx],
                        sheet,
                        pos_shift: spec.pos_shift,
                        keys_differ_shift: spec.keys_differ_shift,
                        should_branch_shift: spec.should_branch_shift,
                        jalr_low_bit_shift: spec.jalr_low_bit_shift,
                        pad: 0,
                    };
                    // SAFETY: `src` lies in the staged tail and `args.dst` in `committed rows`.
                    let status = unsafe { bjg_ingress_expand_tile(&raw const args, stream) };
                    check("bjg_ingress_expand_tile", status)?;
                }
                StagedIngressOp::OverlayRect {
                    dst_row,
                    count,
                    column,
                    width,
                    payload_offset,
                } => {
                    let args = IngressOverlayArgs {
                        dst: base_addr + (dst_row as u64) * 32,
                        src: stage_base_addr + payload_offset as u64,
                        count: count as u64,
                        column,
                        width,
                    };
                    // SAFETY: `args.src` lies in the staged tail and `args.dst` spans `count` rows.
                    let status = unsafe { bjg_ingress_overlay_rect(&raw const args, stream) };
                    check("bjg_ingress_overlay_rect", status)?;
                }
                StagedIngressOp::OverlaySparse {
                    dst_row,
                    count,
                    active_blocks,
                    word_mask,
                    payload_offset,
                } => {
                    let args = IngressOverlaySparseArgs {
                        dst: base_addr + (dst_row as u64) * 32,
                        packed: stage_base_addr + payload_offset as u64,
                        count: count as u64,
                        active_blocks,
                        word_mask,
                    };
                    // SAFETY: `args.packed` is in staged tail and `args.dst` spans `count` rows.
                    let status = unsafe { bjg_ingress_overlay_sparse(&raw const args, stream) };
                    check("bjg_ingress_overlay_sparse", status)?;
                }
                StagedIngressOp::CopyTail {
                    dst_row,
                    count,
                    payload_offset,
                } => {
                    let dst_ptr = device
                        .arena
                        .wrapping_byte_add(base_start + dst_row * size_of::<BitsRow>());
                    let src_ptr = stage_base.wrapping_byte_add(payload_offset).cast_const();
                    let bytes = count * size_of::<BitsRow>();
                    // SAFETY: staged tail and `committed rows` are disjoint inside `device.arena`.
                    let status = unsafe {
                        cuda_memcpy_async(dst_ptr, src_ptr, bytes, MEMCPY_DEVICE_TO_DEVICE, stream)
                    };
                    check("cudaMemcpyAsync", status)?;
                }
            }
        }
        Ok(())
    })?;
    let expand_tables = d2d.map(|(_, tables)| tables);

    telemetry::attribute_local_h2d(staged.h2d_bytes);
    Arc::get_mut(&mut claimed.claim)
        .ok_or(FoldedWhirError::Binding)?
        .staged = true;
    Ok(Some(StagedIngressResult {
        claimed,
        expand_tables,
    }))
}

/// Claims `ctx`'s WHIR workspace and stages `host_rows` by uploading compact
/// `(inc, digit)` tiles plus non-zero family-rectangle strips and expanding
/// `BitsRow`s on the device using the last native tile as scratch (zero extra
/// VRAM). Returns `Ok(None)` before claiming if compact ingress does not apply.
#[cfg(feature = "cuda")]
fn stage_rows_compact(
    ctx: &ProofContext,
    offset: u64,
    host_rows: &[BitsRow],
    compact: CompactIngressInputs<'_>,
    rects: &[Rect],
) -> Result<Option<ClaimedRows>, FoldedWhirError> {
    let total_rows = host_rows.len();
    if rows_offset(&ctx.device().plan, total_rows) != Some(offset) {
        return Err(FoldedWhirError::Binding);
    }
    let cycles = compact.inc.len();
    if compact.digits.len() != cycles || !total_rows.is_multiple_of(cycles) {
        return Ok(None);
    }
    let Some(spec) = CompactBitsSpec::from_inputs(&compact) else {
        return Ok(None);
    };
    let native_rows = spec
        .sheets
        .checked_mul(cycles)
        .ok_or(FoldedWhirError::Geometry)?;
    if total_rows < native_rows || !valid_rects(rects, total_rows) {
        return Ok(None);
    }
    let Some(tile_rows) = tile_rows_for(cycles, ctx.device().upload_slot_bytes()) else {
        return Ok(None);
    };
    let scratch_start = cycles - tile_rows;
    let slot_bytes = tile_rows * 16;
    let total_bytes = total_rows
        .checked_mul(size_of::<BitsRow>())
        .ok_or(FoldedWhirError::Geometry)?;
    let scratch_offset = offset
        .checked_add((scratch_start as u64) * 32)
        .ok_or(FoldedWhirError::Geometry)?;

    let mut claimed = ClaimedRows::claim(ctx.whir_workspace(), total_rows)?;
    #[cfg(feature = "test-utils")]
    vram::mark(
        "ingress",
        ctx.device().copy.addr(),
        ctx.scratch().addr(),
        claimed.claim.generation,
    );

    let mut pipe = ctx.begin_compact_ingress(offset, total_bytes, scratch_offset, slot_bytes)?;

    // Phase 0: zero any growth sheets above the native trace sheets.
    if total_rows > native_rows {
        let fill_args = IngressFillArgs {
            dst: pipe.row_addr(native_rows)?,
            count: (total_rows - native_rows) as u64,
            row: [0; 4],
        };
        pipe.launch_compute("bjg_ingress_fill_row", |stream| {
            // SAFETY: `fill_args.dst` spans `total_rows - native_rows` rows in the arena.
            unsafe { bjg_ingress_fill_row(&raw const fill_args, stream) }
        })?;
    }

    // Phase 1: expand native sheets except sheet 0's last tile (scratch).
    let expand_end = compact
        .constant_tail
        .filter(|&tail| tail < cycles)
        .unwrap_or(cycles);
    for sheet in 0..spec.sheets {
        let sheet_limit = if sheet == 0 { scratch_start } else { cycles };
        let active = expand_end.min(sheet_limit);
        let mut row = 0;
        while row < active {
            let count = tile_rows.min(active - row);
            let dst = pipe.row_addr(sheet * cycles + row)?;
            let inc_slice = &compact.inc[row..row + count];
            let digit_slice = &compact.digits[row..row + count];
            if sheet == 0 && spec.can_pack_digits {
                pipe.send_packed_and_compute(
                    |slot| {
                        if let Some(packed_bytes) = pack_native_tile(
                            inc_slice,
                            digit_slice,
                            spec.ram_shift,
                            spec.ram_bits,
                            slot,
                        ) {
                            return Ok(Some((packed_bytes, true)));
                        }
                        let raw_bytes = count * 16;
                        let (inc_dst, digit_dst) = slot[..raw_bytes].split_at_mut(count * 8);
                        copy_u64_slice_par(inc_slice, inc_dst);
                        copy_u64_slice_par(digit_slice, digit_dst);
                        Ok(Some((raw_bytes, false)))
                    },
                    "bjg_ingress_expand_tile",
                    |dev_slot, packed, stream| {
                        if packed {
                            let args = IngressExpandPackedArgs {
                                packed: dev_slot,
                                dst,
                                count: count as u64,
                                chunks: spec.chunks[0],
                                chunk_count: spec.chunk_counts[0],
                                sheet: 0,
                                pos_shift: spec.pos_shift,
                                keys_differ_shift: spec.keys_differ_shift,
                                should_branch_shift: spec.should_branch_shift,
                                jalr_low_bit_shift: spec.jalr_low_bit_shift,
                                ram_shift: spec.ram_shift,
                                ram_bits: spec.ram_bits,
                            };
                            // SAFETY: `dev_slot` holds the packed tile and `dst` lies in the arena.
                            unsafe { bjg_ingress_expand_tile_packed(&raw const args, stream) }
                        } else {
                            let args = IngressExpandArgs {
                                inc: dev_slot,
                                digits: dev_slot + (count as u64) * 8,
                                dst,
                                count: count as u64,
                                chunks: spec.chunks[0],
                                chunk_count: spec.chunk_counts[0],
                                sheet: 0,
                                pos_shift: spec.pos_shift,
                                keys_differ_shift: spec.keys_differ_shift,
                                should_branch_shift: spec.should_branch_shift,
                                jalr_low_bit_shift: spec.jalr_low_bit_shift,
                                pad: 0,
                            };
                            // SAFETY: `dev_slot` holds the raw tile and `dst` lies in the arena.
                            unsafe { bjg_ingress_expand_tile(&raw const args, stream) }
                        }
                    },
                )?;
            } else {
                let bytes = if sheet == 0 { count * 16 } else { count * 8 };
                pipe.send_and_compute(
                    bytes,
                    |slot| {
                        if sheet == 0 {
                            let (inc_dst, digit_dst) = slot.split_at_mut(count * 8);
                            copy_u64_slice_par(inc_slice, inc_dst);
                            copy_u64_slice_par(digit_slice, digit_dst);
                        } else {
                            copy_u64_slice_par(digit_slice, slot);
                        }
                        Ok(true)
                    },
                    "bjg_ingress_expand_tile",
                    |dev_slot, stream| {
                        let args = IngressExpandArgs {
                            inc: if sheet == 0 { dev_slot } else { 0 },
                            digits: if sheet == 0 {
                                dev_slot + (count as u64) * 8
                            } else {
                                dev_slot
                            },
                            dst,
                            count: count as u64,
                            chunks: spec.chunks[sheet],
                            chunk_count: spec.chunk_counts[sheet],
                            sheet: sheet as u8,
                            pos_shift: spec.pos_shift,
                            keys_differ_shift: spec.keys_differ_shift,
                            should_branch_shift: spec.should_branch_shift,
                            jalr_low_bit_shift: spec.jalr_low_bit_shift,
                            pad: 0,
                        };
                        // SAFETY: `dev_slot` holds the uploaded tile and `dst` lies in the arena.
                        unsafe { bjg_ingress_expand_tile(&raw const args, stream) }
                    },
                )?;
            }
            row += count;
        }
        if expand_end < sheet_limit {
            let pad_row =
                spec.expand_row(sheet, compact.inc[expand_end], compact.digits[expand_end]);
            let fill_args = IngressFillArgs {
                dst: pipe.row_addr(sheet * cycles + expand_end)?,
                count: (sheet_limit - expand_end) as u64,
                row: pad_row,
            };
            pipe.launch_compute("bjg_ingress_fill_row", |stream| {
                // SAFETY: `fill_args.dst` spans `[expand_end .. sheet_limit)` on `sheet`.
                unsafe { bjg_ingress_fill_row(&raw const fill_args, stream) }
            })?;
        }
    }

    // Phase 2: overlay non-zero family-rectangle strips outside the scratch tile,
    // coalesced per disjoint row interval with zero-block skipping.
    for plan in coalesce_phase2_segments(rects, scratch_start, cycles) {
        match plan {
            OverlayPlan::NarrowRect {
                column,
                log_columns,
                start,
                end,
            } => {
                let width = 1_usize << log_columns;
                let max_strip = overlay_strip_capacity(width, slot_bytes);
                let mut cur = start;
                while cur < end {
                    let count = max_strip.min(end - cur);
                    let bytes = overlay_packed_bytes(width, count);
                    let strip = &host_rows[cur..cur + count];
                    let base_dst = pipe.row_addr(cur)?;
                    pipe.send_packed_and_compute(
                        |slot| {
                            Ok(pack_narrow_rect_trimmed(
                                strip,
                                column,
                                log_columns,
                                &mut slot[..bytes],
                            )
                            .map(
                                |(first_row, trimmed_count, trimmed_bytes)| {
                                    (trimmed_bytes, (first_row, trimmed_count))
                                },
                            ))
                        },
                        "bjg_ingress_overlay_rect",
                        |dev_slot, (first_row, trimmed_count), stream| {
                            let args = IngressOverlayArgs {
                                dst: base_dst + (first_row as u64) * 32,
                                src: dev_slot,
                                count: trimmed_count as u64,
                                column: column as u32,
                                width: width as u32,
                            };
                            // SAFETY: `dev_slot` holds trimmed rect words and `dst` spans `trimmed_count` rows.
                            unsafe { bjg_ingress_overlay_rect(&raw const args, stream) }
                        },
                    )?;
                    cur += count;
                }
            }
            OverlayPlan::Masked { start, end, mask } => {
                let (word_mask, words_arr, k) = active_word_indices(mask);
                let words = &words_arr[..k];
                let slot_words = slot_bytes / 4;
                let mut cur = start;
                while cur < end {
                    let win = MAX_OVERLAY_STRIP_ROWS.min(end - cur);
                    let strip = &host_rows[cur..cur + win];
                    let active_blocks = plan_sparse_overlay_window(strip, mask, words);
                    let dst = pipe.row_addr(cur)?;
                    let mut idx = 0;
                    while idx < active_blocks.len() {
                        let mut end_idx = idx;
                        let mut sum_words = 0_usize;
                        while end_idx < active_blocks.len() {
                            let next_words = sum_words + (active_blocks[end_idx].1 as usize) + 1;
                            if next_words > slot_words {
                                break;
                            }
                            sum_words = next_words;
                            end_idx += 1;
                        }
                        let batch = &active_blocks[idx..end_idx];
                        pipe.send_packed_and_compute(
                            |slot| {
                                let bytes =
                                    pack_sparse_overlay_batch(strip, mask, words, batch, slot);
                                Ok(Some((bytes, batch.len() as u32)))
                            },
                            "bjg_ingress_overlay_sparse",
                            |dev_slot, n_blocks, stream| {
                                let args = IngressOverlaySparseArgs {
                                    dst,
                                    packed: dev_slot,
                                    count: win as u64,
                                    active_blocks: n_blocks,
                                    word_mask,
                                };
                                // SAFETY: `dev_slot` holds sparse block payload and `dst` spans `win` rows.
                                unsafe { bjg_ingress_overlay_sparse(&raw const args, stream) }
                            },
                        )?;
                        idx = end_idx;
                    }
                    cur += win;
                }
            }
        }
    }

    // Phase 3: finalize sheet 0's last tile `[scratch_start .. cycles)`.
    let scratch_has_family = rects
        .iter()
        .any(|rect| rect_intersects_scratch(rect, scratch_start, cycles));
    if expand_end <= scratch_start && !scratch_has_family {
        let pad_row = spec.expand_row(0, compact.inc[expand_end], compact.digits[expand_end]);
        let fill_args = IngressFillArgs {
            dst: pipe.row_addr(scratch_start)?,
            count: tile_rows as u64,
            row: pad_row,
        };
        pipe.launch_compute("bjg_ingress_fill_row", |stream| {
            // SAFETY: compute stream order places this fill after all scratch consumers.
            unsafe { bjg_ingress_fill_row(&raw const fill_args, stream) }
        })?;
    } else {
        let tail = &host_rows[scratch_start..cycles];
        let byte_len = size_of_val(tail);
        // SAFETY: `BitsRow = [u64; 4]` has no padding; viewing its bytes is valid.
        let tail_bytes =
            unsafe { std::slice::from_raw_parts(tail.as_ptr().cast::<u8>(), byte_len) };
        pipe.stream_verbatim(scratch_offset, tail_bytes)?;
    }

    drop(pipe);
    Arc::get_mut(&mut claimed.claim)
        .ok_or(FoldedWhirError::Binding)?
        .staged = true;
    Ok(Some(claimed))
}

#[cfg(feature = "cuda")]
mod raw {
    use super::{
        Handle, IngressExpandArgs, IngressExpandPackedArgs, IngressFillArgs, IngressOverlayArgs,
        IngressOverlaySparseArgs, Status,
    };
    extern "C" {
        // `cuda/device/ingress_expand.cu`.
        #[link_name = "bjg_ingress_expand_tile"]
        pub(super) fn bjg_ingress_expand_tile(
            args: *const IngressExpandArgs,
            stream: Handle,
        ) -> Status;
        #[link_name = "bjg_ingress_expand_tile_packed"]
        pub(super) fn bjg_ingress_expand_tile_packed(
            args: *const IngressExpandPackedArgs,
            stream: Handle,
        ) -> Status;
        #[link_name = "bjg_ingress_fill_row"]
        pub(super) fn bjg_ingress_fill_row(args: *const IngressFillArgs, stream: Handle) -> Status;
        #[link_name = "bjg_ingress_overlay_rect"]
        pub(super) fn bjg_ingress_overlay_rect(
            args: *const IngressOverlayArgs,
            stream: Handle,
        ) -> Status;
        #[link_name = "bjg_ingress_overlay_sparse"]
        pub(super) fn bjg_ingress_overlay_sparse(
            args: *const IngressOverlaySparseArgs,
            stream: Handle,
        ) -> Status;
    }
}

#[cfg(feature = "cuda")]
unsafe fn bjg_ingress_expand_tile(args: *const IngressExpandArgs, stream: Handle) -> Status {
    crate::device::telemetry::called("bjg_ingress_expand_tile");
    // SAFETY: forwarded from the caller.
    unsafe { raw::bjg_ingress_expand_tile(args, stream) }
}

#[cfg(feature = "cuda")]
unsafe fn bjg_ingress_expand_tile_packed(
    args: *const IngressExpandPackedArgs,
    stream: Handle,
) -> Status {
    crate::device::telemetry::called("bjg_ingress_expand_tile_packed");
    // SAFETY: forwarded from the caller.
    unsafe { raw::bjg_ingress_expand_tile_packed(args, stream) }
}

#[cfg(feature = "cuda")]
unsafe fn bjg_ingress_fill_row(args: *const IngressFillArgs, stream: Handle) -> Status {
    crate::device::telemetry::called("bjg_ingress_fill_row");
    // SAFETY: forwarded from the caller.
    unsafe { raw::bjg_ingress_fill_row(args, stream) }
}

#[cfg(feature = "cuda")]
unsafe fn bjg_ingress_overlay_rect(args: *const IngressOverlayArgs, stream: Handle) -> Status {
    crate::device::telemetry::called("bjg_ingress_overlay_rect");
    // SAFETY: forwarded from the caller.
    unsafe { raw::bjg_ingress_overlay_rect(args, stream) }
}

#[cfg(feature = "cuda")]
unsafe fn bjg_ingress_overlay_sparse(
    args: *const IngressOverlaySparseArgs,
    stream: Handle,
) -> Status {
    crate::device::telemetry::called("bjg_ingress_overlay_sparse");
    // SAFETY: forwarded from the caller.
    unsafe { raw::bjg_ingress_overlay_sparse(args, stream) }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "fixture failures fail the test")]
mod tests {
    use super::*;
    use crate::device::{ArenaPlan, Shape, INGRESS_STAGING_SLOT_BYTES};
    use crate::RELEASE_CONFIGURATION;
    use binary_jolt_prover::plane::{BinaryJoltWitness, WitnessTraceRef};
    use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program};
    use binary_jolt_verifier::program::ProgramMode;
    use binary_jolt_verifier::whir::WhirBits;

    fn growth_fixture(native: &[BitsRow], cycles: usize) -> (Vec<BitsRow>, [Rect; 3]) {
        let mut with_growth = Vec::with_capacity(cycles * 2);
        with_growth.extend_from_slice(native);
        with_growth.resize(cycles * 2, [0; 4]);
        let rects = [
            Rect {
                column: 188,
                row: 0,
                log_columns: 2,
                log_rows: 13,
            },
            Rect {
                column: 192,
                row: 0,
                log_columns: 6,
                log_rows: 14,
            },
            Rect {
                column: 128,
                row: cycles as u64,
                log_columns: 7,
                log_rows: 13,
            },
        ];
        for (i, row) in with_growth.iter_mut().enumerate().take(1 << 13) {
            row[2] |= ((i as u64) & 0xf) << (188 - 128);
        }
        for (i, row) in with_growth.iter_mut().enumerate().take(cycles) {
            if i % 3 == 0 {
                row[3] = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            }
        }
        for i in 0..(1 << 13) {
            with_growth[cycles + i][2] = (i as u64) ^ 0x55aa_55aa;
            with_growth[cycles + i][3] = (i as u64).wrapping_add(1);
        }
        (with_growth, rects)
    }

    // keep: (c) on-card compact ingress kernels reproduce host BitsRow bit-for-bit
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda"]
    fn device_compact_ingress_matches_host_rows() {
        use crate::CudaBackend;

        let (_, _, witness, _) = program_words_fixture_with_facts::<WhirBits>(
            Program::ByteCopy,
            14,
            Program::ByteCopy.words(),
            3,
            ProgramMode::Committed,
            RELEASE_CONFIGURATION,
        );
        let WitnessTraceRef::Narrow(trace) = witness.trace() else {
            unreachable!("fixture layout fits 64-bit digits");
        };
        let cycles = witness.cycle_count();
        let native = witness.bits();
        let compact = trace.compact_ingress_inputs(native).unwrap();
        let (with_growth, rects) = growth_fixture(native, cycles);
        let shape = Shape::new(cycles.ilog2(), 2, Vec::new());
        let backend = CudaBackend::new(0, &shape).unwrap();
        let session = backend.session(&shape).unwrap();
        let ctx = session.context();
        let offset = rows_offset(&ctx.device().plan, with_growth.len()).unwrap();
        let _claimed = stage_rows_compact(ctx, offset, &with_growth, compact, &rects)
            .unwrap()
            .unwrap();
        let mut got_words = vec![0_u64; with_growth.len() * 4];
        ctx.whir_download(&mut [(offset, &mut got_words)]).unwrap();
        assert_eq!(got_words.as_chunks::<4>().0, with_growth.as_slice());
    }

    struct StrictLayoutStagingFixture {
        witness: BinaryJoltWitness,
        shape_k: Shape,
        plan_k: ArenaPlan,
        shape_next: Shape,
        plan_next: ArenaPlan,
        reduce_id: TableId<u64>,
        reduce_words: usize,
        open_id: TableId<u64>,
        open_words: usize,
        rects: Vec<Rect>,
        pre: Arc<PrecomputedExpandInput>,
    }

    fn strict_layout_staging_fixture() -> StrictLayoutStagingFixture {
        use binary_jolt_arith::{integer::MOpcode, TraceExponent};
        use binary_jolt_isa::DecodeMode;
        use binary_jolt_pcs::backend::CheckedCommitShape;
        use binary_jolt_prover::prover::{
            admit_resident_statement, ProverPreprocessing, ResidentAdmissionSpec,
        };
        use binary_jolt_prover::test_programs::asm;
        use binary_jolt_trace::trace_adapt;
        use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
        use binary_jolt_verifier::bitz::bigint::BigintHeader;
        use binary_jolt_verifier::commitment::BitsGeometry;
        use binary_jolt_verifier::statement::{CheckedInputs, Statement};
        use binary_jolt_verifier::whir::params::ParameterSet;
        use binary_jolt_verifier::HashSuite;
        use common::jolt_device::MemoryConfig;
        use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

        use crate::device::budget::StreamArtifacts;
        use crate::device::{fits, ExpandCapacity, OPEN, REDUCE_CYCLES};

        let row = rows::scoped_eth_block_for(RELEASE_CONFIGURATION, HashSuite::Sha3_256).unwrap();
        let admission = Admission::admit(DescriptorPolicy::release(), &row.encode()).unwrap();
        let mut program = vec![asm::auipc(10, 4), asm::addi(11, 0, 64), asm::addi(12, 0, 7)];
        let loop_start = program.len();
        program.extend([
            asm::sd(10, 12, 0),
            asm::ld(13, 10, 0),
            asm::addi(12, 13, 3),
            asm::addi(11, 11, -1),
        ]);
        let back = -(((program.len() - loop_start) * 4) as i32);
        program.push(asm::bne(11, 0, back));
        program.push(asm::jolt_success());
        let elf = build_elf64(&program, &[], StrtabOrder::GnuLd);
        let memory = MemoryConfig {
            max_input_size: 8,
            max_output_size: 8,
            max_trusted_advice_size: 0,
            max_untrusted_advice_size: 8,
            stack_size: 4096,
            heap_size: 0x4000,
            program_size: Some(4096),
        };
        let (prep, admitted) = ProverPreprocessing::<WhirBits>::new_advice_descriptor(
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
            prep.bytecode(),
            &prep.image(),
            entry_pc,
        )
        .unwrap();
        let stall = *out.trace.facts.last().unwrap();
        out.trace
            .facts
            .resize(out.trace.facts.len().max(1 << 14), stall);
        let statement = Statement {
            continuation: None,
            device: out.device,
        };
        let log_t = out.trace.log_T();
        let final_pc = out.trace.final_pc();
        let base_checked = CheckedInputs::of_statement(
            &prep,
            &statement,
            TraceExponent::try_from(u64::from(log_t)).unwrap(),
            out.trace.log_K_ram,
            final_pc,
        )
        .unwrap();
        let witness = BinaryJoltWitness::from_captured_facts(
            base_checked.layout().clone(),
            prep.statics().bytecode.clone(),
            &out.trace.facts,
            prep.initial_ram(&base_checked),
            &statement.device.memory_layout,
            &out.trace.ports,
            &out.trace.straddles,
            out.trace.precompile_records,
            None,
        )
        .unwrap();
        let checked_next = admit_resident_statement(
            &prep,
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
        // Populated cut `k` declares per-cut BitZ and router tables in variant 0
        // above `open_high_water`, matching the production release-stream layout.
        let mut counts_k = [0_u64; MOpcode::ALL.len()];
        counts_k[0] = 1 << 12;
        let checked_k = admit_resident_statement(
            &prep,
            ResidentAdmissionSpec {
                statement: &statement,
                log_T: TraceExponent::try_from(u64::from(log_t)).unwrap(),
                log_K_ram: out.trace.log_K_ram,
                exponents: &[0; 8],
                final_pc,
                integer_counts: None,
                bigint_header: Some(BigintHeader {
                    integer_counts: counts_k,
                    counts: [0; 10],
                }),
                require_release_policy: true,
            },
        )
        .unwrap();

        let cycles = witness.cycle_count();
        assert!(cycles >= 1 << 14);
        let expand_cap = ExpandCapacity {
            zicclsm: true,
            bytecode_rows: prep.bytecode().rows().len(),
            tape: cycles,
            patches: 64,
        };
        let program_digest = *prep.verifier().program().binding_digest();
        let descriptor_digest = prep.key().map(|key| key.descriptor_digest());
        let log_image_words = prep
            .verifier()
            .program()
            .metadata()
            .geometry
            .log_image_words();
        let build_stream_shape = |checked: &CheckedInputs<'_, WhirBits>| {
            let log_rows = checked.families().placement().log_rows();
            let geometry = BitsGeometry { log_rows };
            let commit = CheckedCommitShape::trace(
                geometry,
                ParameterSet::default(),
                checked.trace_opening(),
            )
            .unwrap()
            .with_hash_suite(prep.hash_suite());
            let sheets = 1_u32 << (log_rows - usize::from(log_t));
            let mut artifacts = StreamArtifacts::default();
            let mut shape = Shape::new(u32::from(log_t), sheets, Vec::new());
            shape
                .commit_shapes_with_artifacts(std::slice::from_ref(&commit), Some(&mut artifacts))
                .unwrap();
            shape.outer(64).unwrap();
            shape
                .declare_strict_release_stream(
                    &[checked.families()],
                    prep.bytecode(),
                    program_digest,
                    descriptor_digest,
                    prep.hash_suite(),
                    RELEASE_CONFIGURATION,
                    &mut artifacts,
                )
                .unwrap();
            shape.expand(expand_cap).unwrap();
            shape.memory_image(log_image_words).unwrap();
            shape
        };

        let shape_next = build_stream_shape(&checked_next);
        let plan_next = fits(&shape_next).unwrap();
        let reduce_words = 1 << 14;
        let open_words = 1 << 14;
        let mut shape_k = build_stream_shape(&checked_k);
        let reduce_id = shape_k
            .table::<u64>(reduce_words, REDUCE_CYCLES..=REDUCE_CYCLES)
            .unwrap();
        let open_id = shape_k.table::<u64>(open_words, OPEN..=OPEN).unwrap();
        let plan_k = fits(&shape_k).unwrap();

        assert!(
            plan_k.bytes() >= plan_next.bytes() + (2 << 20),
            "expected plan_k ({}) >= plan_next ({}) + 2 MiB (open_hw={})",
            plan_k.bytes(),
            plan_next.bytes(),
            plan_k.open_high_water()
        );
        let plan_k_end = align_up_usize(plan_k.bytes() as usize, STAGED_PAYLOAD_ALIGN).unwrap();
        let open_k_end =
            align_up_usize(plan_k.open_high_water() as usize, STAGED_PAYLOAD_ALIGN).unwrap();
        assert!(
            plan_k_end > open_k_end + (1 << 20),
            "expected plan_k_end ({plan_k_end}) > open_k_end ({open_k_end}) + 1 MiB"
        );
        assert!(tile_rows_for(
            cycles,
            plan_k.upload_bytes().min(INGRESS_STAGING_SLOT_BYTES)
        )
        .is_some());
        assert!(tile_rows_for(
            cycles,
            plan_next.upload_bytes().min(INGRESS_STAGING_SLOT_BYTES)
        )
        .is_some());

        let rects = checked_next.families().placement().rects().to_vec();
        let segments = cycles.div_ceil(1024);
        let pre = Arc::new(PrecomputedExpandInput {
            checkpoints: (0_u64..(segments * 34) as u64)
                .map(|i| i.wrapping_mul(0x9e37_79b9))
                .collect(),
            explicit: vec![0x55aa_55aa_u64; cycles.div_ceil(64)],
            tape: (0_u64..2048).map(|i| i ^ 0xdead_beef).collect(),
            patches: (0_u64..32).map(|i| i.wrapping_mul(0x517c_c1b7)).collect(),
            last_next_pc: final_pc,
            suffix: None,
            cycles,
            prefix: cycles,
            word_count: 8,
        });
        assert_ne!(pre.checkpoints.len(), 0);
        assert_ne!(pre.explicit.len(), 0);
        assert_ne!(pre.tape.len(), 0);
        assert_ne!(pre.patches.len(), 0);

        StrictLayoutStagingFixture {
            witness,
            shape_k,
            plan_k,
            shape_next,
            plan_next,
            reduce_id,
            reduce_words,
            open_id,
            open_words,
            rects,
            pre,
        }
    }

    // keep: (c) strict-layout arena-tail staging in production order covers both above-plan (gate closed) and forced-spill (waits reduce), matching all 4 D2D expand tables and CPU committed rows after Open traffic
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda"]
    fn device_arena_tail_staging_strict_layout_above_plan_and_spill_matches_cpu() {
        use crate::device::telemetry::{Producer, Stage};
        use crate::device::DeviceHandles;
        use crate::CudaBackend;

        let fixture = strict_layout_staging_fixture();
        let cycles = fixture.witness.cycle_count();
        let WitnessTraceRef::Narrow(trace) = fixture.witness.trace() else {
            unreachable!("strict-release fixture layout fits 64-bit digits");
        };
        let rows = Arc::clone(fixture.witness.bits());
        let compact = trace.compact_ingress_inputs(&rows).unwrap();

        for spill in [false, true] {
            let max_plan = fixture.plan_k.bytes().max(fixture.plan_next.bytes());
            let envelope = if spill {
                max_plan
            } else {
                max_plan + (4 << 20)
            };
            let handles = DeviceHandles::for_log_t(0, cycles.ilog2() as u8).unwrap();
            let backend = CudaBackend::from_handles_with_plan(
                handles,
                &fixture.shape_k,
                fixture.plan_k.clone(),
                envelope,
            )
            .unwrap();
            let session_k = backend.session(&fixture.shape_k).unwrap();
            let ctx_k = session_k.context();
            let device_k = ctx_k.device_inner();
            let capacity = device_k.arena_capacity();
            let plan_end =
                align_up_usize(backend.arena_bytes() as usize, STAGED_PAYLOAD_ALIGN).unwrap();
            let open_end =
                align_up_usize(backend.open_high_water() as usize, STAGED_PAYLOAD_ALIGN).unwrap();
            assert!(capacity >= fixture.plan_k.bytes() as usize);
            assert!(capacity >= fixture.plan_next.bytes() as usize);
            assert!(plan_end > open_end + (1 << 20));
            assert!(tile_rows_for(
                cycles,
                device_k
                    .plan
                    .upload_bytes()
                    .min(device_k.staging.slot_bytes)
            )
            .is_some());

            let (stage_offset, stage_len, h2d_bytes, meta, expand_tail) = if !spill {
                // Leave `gate` closed: above-plan staging completes without waiting on reduce.
                let gate = ReduceGate::new();
                gate.mark_uncontended();
                let pool = staging_pack_pool().unwrap();
                let mut sink = ArenaTailSink::new(
                    &device_k,
                    &gate,
                    None,
                    pool,
                    (plan_end, open_end, capacity),
                    None,
                );
                let mut meta = pack_compact_ingress_into(
                    &rows,
                    &compact,
                    &fixture.rects,
                    device_k.plan.upload_bytes(),
                    &mut sink,
                )
                .unwrap()
                .unwrap();
                let expand_tail = sink.write_expand(&fixture.pre).unwrap();
                sink.finish().unwrap();
                assert!(!sink.cursor.waited_reduce);
                let stage_offset = sink.stage_offset();
                let stage_len = sink.stage_len();
                let h2d_bytes = sink.engine.total_h2d_bytes();
                assert!(stage_offset >= plan_end);
                assert!(h2d_bytes > 0);
                rebase_op_offsets(&mut meta.ops, stage_offset).unwrap();

                let reduce_tbl = ctx_k
                    .reserve(fixture.reduce_id, fixture.reduce_words)
                    .unwrap();
                ctx_k
                    .write_host(&reduce_tbl, &vec![0xa5a5_5a5a_u64; fixture.reduce_words])
                    .unwrap();
                drop(reduce_tbl);
                ctx_k.record_after_reduce().unwrap();
                let open_tbl = ctx_k.reserve(fixture.open_id, fixture.open_words).unwrap();
                ctx_k
                    .write_host(&open_tbl, &vec![0xdead_beef_u64; fixture.open_words])
                    .unwrap();
                drop(open_tbl);
                (stage_offset, stage_len, h2d_bytes, meta, expand_tail)
            } else {
                // Zero above-plan tail forces staging below `plan_end`, waiting for reduce.
                let gate = Arc::new(ReduceGate::new());
                std::thread::scope(|scope| {
                    let worker = scope.spawn(|| {
                        let pool = staging_pack_pool().unwrap();
                        let mut sink = ArenaTailSink::new(
                            &device_k,
                            &gate,
                            None,
                            pool,
                            (plan_end, open_end, capacity),
                            None,
                        );
                        let mut meta = pack_compact_ingress_into(
                            &rows,
                            &compact,
                            &fixture.rects,
                            device_k.plan.upload_bytes(),
                            &mut sink,
                        )
                        .unwrap()
                        .unwrap();
                        let expand_tail = sink.write_expand(&fixture.pre).unwrap();
                        sink.finish().unwrap();
                        assert!(sink.cursor.waited_reduce);
                        let stage_offset = sink.stage_offset();
                        let stage_len = sink.stage_len();
                        let h2d_bytes = sink.engine.total_h2d_bytes();
                        assert!(stage_offset < plan_end && stage_offset >= open_end);
                        assert!(h2d_bytes > 0);
                        rebase_op_offsets(&mut meta.ops, stage_offset).unwrap();
                        (stage_offset, stage_len, h2d_bytes, meta, expand_tail)
                    });

                    let reduce_tbl = ctx_k
                        .reserve(fixture.reduce_id, fixture.reduce_words)
                        .unwrap();
                    ctx_k
                        .write_host(&reduce_tbl, &vec![0xa5a5_5a5a_u64; fixture.reduce_words])
                        .unwrap();
                    drop(reduce_tbl);
                    ctx_k.record_after_reduce().unwrap();
                    gate.signal_ready();
                    let open_tbl = ctx_k.reserve(fixture.open_id, fixture.open_words).unwrap();
                    ctx_k
                        .write_host(&open_tbl, &vec![0xdead_beef_u64; fixture.open_words])
                        .unwrap();
                    drop(open_tbl);
                    gate.mark_uncontended();

                    worker.join().unwrap()
                })
            };

            let staged = StagedIngress {
                arena_addr: device_k.arena.addr(),
                arena_generation: device_k.arena_generation(),
                stage_offset,
                stage_len,
                h2d_bytes,
                rows: Arc::downgrade(&rows),
                total_rows: meta.total_rows,
                cycles: meta.cycles,
                expand_end: meta.expand_end,
                spec: meta.spec,
                rects: fixture.rects.clone(),
                ops: meta.ops,
                expand: Some(expand_tail),
            };
            drop(device_k);
            let ctx_k = ctx_k.clone();
            drop(session_k);
            ctx_k.finish_cut().unwrap();

            let backend = backend.replan(&fixture.shape_next).unwrap();
            let session_next = backend.session(&fixture.shape_next).unwrap();
            let ctx_next = session_next.context();
            let layout = fixture.shape_next.expand_layout().unwrap();
            let offset = rows_offset(&ctx_next.device().plan, rows.len()).unwrap();
            let (result, events) = telemetry::observe(Stage::Ingress, Producer::Batch, || {
                stage_rows_compact_or_staged(
                    ctx_next,
                    offset,
                    &rows,
                    compact,
                    &fixture.rects,
                    Some(staged),
                    Some((layout.d2d_input_tables(), &fixture.pre)),
                )
            });
            let result = result.unwrap().unwrap();
            assert!(result.claimed.claim.staged);
            assert_eq!(events.len(), 1);
            assert_eq!(events[0].traffic.h2d_bytes, h2d_bytes);
            assert!(events[0].traffic.launches > 0);
            let d2d_tables = result.expand_tables.unwrap();
            let expected = [
                fixture.pre.checkpoints.as_slice(),
                fixture.pre.explicit.as_slice(),
                fixture.pre.tape.as_slice(),
                fixture.pre.patches.as_slice(),
            ];
            for (table, want) in d2d_tables.iter().zip(expected) {
                assert_ne!(want.len(), 0);
                assert_eq!(table.to_host_prefix(want.len()).unwrap(), want);
            }
            let mut got_words = vec![0_u64; rows.len() * 4];
            ctx_next
                .whir_download(&mut [(offset, &mut got_words)])
                .unwrap();
            assert_eq!(got_words.as_chunks::<4>().0, rows.as_ref());
        }
    }
}
