//! The register members of `memory.read` and `memory.value` over
//! `cuda/device/registers.cu`: the read check of [`RegistersRead`] /
//! [`PairedRegistersRead`] and the value evaluation of [`RegistersValue`] /
//! [`PairedRegistersValue`]. Every bound challenge is a device read of the
//! schedule's own draw, so a run enqueues the whole member without a host wait.
//!
//! A member scales its round messages by the schedule's draw 0, the batching
//! coefficient, so a batch producer may add members' messages. No round writes a
//! full-length bank: the read check's decoded cycle rounds read the operands and
//! write bank `a` at half the cycles, and the value evaluation's at a quarter; the
//! fused rounds then alternate `b`, `a`, … at half the previous length. A shape
//! with no fused round allocates no bank: its last decoded round writes the final
//! two-entry level into the scratch, where the terminal binds it.

use std::ffi::c_void;

mod launch;
mod read;
mod source;
mod value;

pub use read::{
    pack_paired_operands, paired_read_constants, read_constants, read_equality, PairedReadSizes,
    PairedReadTables, PairedRegistersRead, ReadSizes, ReadTables, RegistersRead,
};
pub use source::validate_directory_live_gf;
pub(crate) use source::{
    directory_from, gather_operands, increments_from, lift_inc, INC_MAP_FIELDS,
};
pub use value::{
    value_constants, PairedRegistersValue, PairedValueSizes, PairedValueTables, RegistersValue,
    ValueSizes, ValueTables,
};

use binary_jolt_transcript::schedule::Failure;
use jolt_field::F128;

use super::outer::{disjoint, equality, Slots, Table};
use super::ScheduleError;
use crate::device::DeviceTable;
use launch::{MAX_ADDRESS_BITS, MAX_CYCLE_BITS};

const THREADS: usize = 256;
const WARPS: usize = THREADS / 32;
/// Block partials a reducing launch may write, as `kMaxBlocks` in `launch.cuh`.
pub const MAX_BLOCKS: usize = 4096;
/// Chunks of the read check's address scan, each one warp.
pub const MAX_CHUNKS: usize = 8192;

/// Which register member a [`MemberPlan`] schedules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Member {
    /// `registers_read_checking`: `bits` address rounds of degree 2, then `log T`
    /// cycle rounds of degree 3, and `[rs1_ra, rs2_ra, rd_wa, registers_val]`, each
    /// opened over all `bits` address coordinates.
    Read,
    /// Paired `registers_read_checking` with occupied GF: `bits` address rounds of
    /// degree 2, then `log T` cycle rounds of degree 4, and 8 openings
    /// `[rs1_ra, rs2_ra, rd_wa, registers_val, pair, rs1_reflected, rs2_reflected, rd_reflected]`.
    ReadPaired,
    /// `registers_val_evaluation`: `log T` cycle rounds of degree 4, and
    /// `[rd_wa, store, inc]`.
    Value,
    /// Paired `registers_val_evaluation` with occupied GF: `log T` cycle rounds of
    /// degree 4, and 5 openings `[rd_wa, store, inc, rd_reflected, inc_hi]`.
    ValuePaired,
}

impl Member {
    pub(crate) fn degree(self, round: usize, bits: usize) -> u8 {
        match self {
            Self::Read | Self::ReadPaired if round < bits => 2,
            Self::Read => 3,
            Self::ReadPaired | Self::Value | Self::ValuePaired => 4,
        }
    }

    pub(crate) fn outputs(self) -> usize {
        match self {
            Self::Read => 4,
            Self::ReadPaired => 8,
            Self::Value => 3,
            Self::ValuePaired => 5,
        }
    }
}

/// What a register producer does at one scheduled op.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemberStep {
    /// Round `round`; a round after the first binds the previous one by draw `round`.
    Round { round: usize },
    /// Outputs `first..first + len` at slots from `slot`, bound by the last draw.
    Terminal { first: usize, len: usize, slot: u32 },
}

/// The member kind and dimensions of a batched register producer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberPlan {
    member: Member,
    log_t: usize,
    bits: usize,
}

impl MemberPlan {
    pub(crate) fn for_batch(
        member: Member,
        log_t: usize,
        bits: usize,
    ) -> Result<Self, ScheduleError> {
        if !(1..=MAX_CYCLE_BITS).contains(&log_t) || !(5..=MAX_ADDRESS_BITS).contains(&bits) {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        Ok(Self {
            member,
            log_t,
            bits,
        })
    }

    pub fn member(&self) -> Member {
        self.member
    }

    pub fn log_t(&self) -> usize {
        self.log_t
    }

    pub fn bits(&self) -> usize {
        self.bits
    }

    fn registers(&self) -> usize {
        1 << self.bits
    }

    fn cycles(&self) -> usize {
        1 << self.log_t
    }
}

/// The read check's chunking at `log_t`: `chunks` warps of `chunk_len` cycles, at
/// most [`MAX_CHUNKS`], with `chunks * chunk_len = T`.
pub fn chunking(log_t: usize) -> (usize, usize) {
    let cycles = 1usize << log_t;
    let chunk_len = (cycles / MAX_CHUNKS).max(cycles.min(32));
    (cycles / chunk_len, chunk_len)
}

/// Blocks of a launch over `work` items, at most [`MAX_BLOCKS`].
fn grid(work: usize) -> usize {
    work.div_ceil(THREADS).clamp(1, MAX_BLOCKS)
}

/// Whether cycle round `cycle` writes bank `a` when the first `decoded` rounds
/// decode the operands: the last decoded round writes `a`, and the fused rounds
/// after it write `b`, `a`, …
fn writes_a(cycle: usize, decoded: usize) -> bool {
    cycle < decoded || (cycle - decoded) % 2 == 1
}

/// The `(lo_offset, lo_bits, hi_offset, hi_bits)` of each cycle round's split table
/// of `entry` fields an index, from field `start`: round `c` splits the `log_t - c - 1`
/// bits above it, the low half first.
fn round_windows(log_t: usize, entry: usize, start: usize) -> Vec<[usize; 4]> {
    let mut offset = start;
    (0..log_t)
        .map(|cycle| {
            let bits = log_t - cycle - 1;
            let (lo_bits, hi_bits) = (bits / 2, bits - bits / 2);
            let window = [offset, lo_bits, offset + entry * (1 << lo_bits), hi_bits];
            offset += entry * ((1 << lo_bits) + (1 << hi_bits));
            window
        })
        .collect()
}

/// The end of the last of `windows`, whose entries take `entry` fields.
fn windows_end(windows: &[[usize; 4]], entry: usize) -> usize {
    windows
        .last()
        .map_or(0, |&[_, _, hi, hi_bits]| hi + entry * (1 << hi_bits))
}

/// `eq(point, x)` for every `x`, split into its low `lo_bits` coordinates' table
/// followed by the rest's.
fn split_equality(point: &[F128], lo_bits: usize) -> Vec<F128> {
    let (lo, hi) = point.split_at(lo_bits);
    let mut table = equality(lo);
    table.extend(equality(hi));
    table
}

/// Field `index` of a leased table.
fn field(base: *const c_void, index: usize) -> *const c_void {
    base.wrapping_byte_add(index * size_of::<F128>())
}

/// The device slots of draws `from..from + len`, null past `len`.
fn draws<const N: usize, T>(
    step: &impl Slots<T>,
    from: usize,
    len: usize,
) -> Result<[*const c_void; N], Failure> {
    let mut slots = [std::ptr::null(); N];
    for (k, slot) in slots.iter_mut().take(len).enumerate() {
        *slot = step.draw(from + k)?;
    }
    Ok(slots)
}

/// Checks each `(table, minimum fields, written)` and their disjointness.
fn admit(tables: &[(&DeviceTable<F128>, usize, bool)]) -> Result<(), ScheduleError> {
    let valid = tables.iter().all(|&(table, len, written)| {
        let region = table.region();
        region.fields >= len && !(written && region.read_only)
    });
    (valid && disjoint(tables.iter().map(|&(table, _, _)| table.region())))
        .then_some(())
        .ok_or(ScheduleError::at(0, Failure::TableShape))
}
