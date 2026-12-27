//! Compact M histogram and scatter from resident expanded trace columns.

#[cfg(feature = "cuda")]
use std::ffi::c_void;
use std::mem::size_of;

use binary_jolt_arith::integer::MOpcode;
use binary_jolt_arith::BytecodeRow;
use binary_jolt_verifier::bitz::piop::IntegerLayout;
use jolt_field::F128;

use super::{check_disjoint_device_ranges, PackError};
use crate::bitz::compact::PayloadLayout;
#[cfg(feature = "cuda")]
use crate::device::{binary_jolt_m_records_launch, SUCCESS};
use crate::device::{DeviceTable, ProofContext};

pub(crate) const M_CLASSES: usize = MOpcode::ALL.len();
pub(crate) const M_TILE: usize = 256;
pub(crate) const M_STATUS_WORDS: usize = 1 + M_CLASSES;
pub(crate) const M_FAILURE_BIT: u32 = 1 << 11;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct MRecordsLaunch {
    class_table: u64,
    indices: u64,
    rs1: u64,
    rs2: u64,
    rd_pre: u64,
    inc: u64,
    slab: u64,
    tiles: u64,
    status: u64,
    failure_latch: u64,
    trace_rows: u64,
    active_rows: u64,
    lanes: u64,
    slab_bytes: u64,
    class_table_len: u64,
    refs_offset: u64,
    advice_offset: u64,
    total_records: u64,
    catalog_map: u64,
    phase: u32,
    failure_bit: u32,
    logical_offsets: [u64; M_CLASSES],
    pointer_offsets: [u64; M_CLASSES],
    spans: [u64; M_CLASSES],
}

const _: () = assert!(size_of::<MRecordsLaunch>() == 472);

/// Per-bytecode-row compact M class lookup: `0` for non-M or `rd == x0`,
/// `1..=13` for M with `rd != x0` in [`MOpcode::ALL`] order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MClassTable {
    classes: Vec<u8>,
}

impl MClassTable {
    pub(crate) fn from_rows(rows: &[BytecodeRow]) -> Result<Self, PackError> {
        if rows.is_empty() {
            return Err(PackError::Program);
        }
        let mut classes = Vec::with_capacity(rows.len());
        for row in rows {
            let code = if row.rd == 0 {
                0
            } else {
                match row.mode.and_then(MOpcode::from_mode) {
                    Some(op) => (op as u8) + 1,
                    None => 0,
                }
            };
            classes.push(code);
        }
        Ok(Self { classes })
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.classes
    }
}

/// Checked compact M scatter plan sharing [`PayloadLayout`] and
/// [`IntegerLayout::ordered_m_blocks`] with verifier and BitZ ingress.
#[derive(Clone, Debug)]
pub(crate) struct MScatterPlan {
    trace_rows: usize,
    active_rows: usize,
    counts: [u32; M_CLASSES],
    total_records: u32,
    logical_offsets: [u64; M_CLASSES],
    pointer_offsets: [u64; M_CLASSES],
    first_ordinals: [u32; M_CLASSES],
    catalog_slots: [u8; M_CLASSES],
    refs_offset: u64,
    advice_offset: u64,
    slab_bytes: usize,
}

impl MScatterPlan {
    pub(crate) fn new(
        trace_rows: usize,
        active_rows: usize,
        counts: [u64; M_CLASSES],
    ) -> Result<Self, PackError> {
        if !trace_rows.is_power_of_two() || active_rows > trace_rows || trace_rows > (1 << 26) {
            return Err(PackError::LaunchGeometry);
        }
        let ordered =
            IntegerLayout::ordered_m_blocks(&counts).map_err(|_| PackError::LaunchGeometry)?;
        let mut narrow = [0u32; M_CLASSES];
        let mut first_ordinals = [0u32; M_CLASSES];
        let mut catalog_slots = [0u8; M_CLASSES];
        let mut total = 0u32;
        for (slot, &(opcode, count)) in ordered.iter().enumerate() {
            let idx = opcode as usize;
            let count = u32::try_from(count).map_err(|_| PackError::LaunchGeometry)?;
            first_ordinals[idx] = total;
            total = total.checked_add(count).ok_or(PackError::LaunchGeometry)?;
            narrow[idx] = count;
            catalog_slots[idx] = slot as u8;
        }
        let mut next_slot = ordered.len() as u8;
        for (idx, &count) in narrow.iter().enumerate() {
            if count == 0 {
                catalog_slots[idx] = next_slot;
                next_slot += 1;
            }
        }
        if usize::try_from(total).is_err() || (total as usize) > active_rows {
            return Err(PackError::LaunchGeometry);
        }
        let payload = PayloadLayout::from_counts(ordered.into_iter())
            .map_err(|_| PackError::LaunchGeometry)?;
        let mut logical_offsets = [0u64; M_CLASSES];
        let mut pointer_offsets = [0u64; M_CLASSES];
        for class in &payload.classes {
            let idx = class.opcode as usize;
            logical_offsets[idx] = class.logical.start as u64;
            pointer_offsets[idx] = class.pointers.start as u64;
        }
        let refs_offset = payload.bytes;
        let refs_end = trace_rows
            .checked_mul(size_of::<u32>())
            .and_then(|bytes| refs_offset.checked_add(bytes))
            .ok_or(PackError::LaunchGeometry)?;
        let advice_offset = refs_end.next_multiple_of(size_of::<u64>());
        let slab_bytes = (total as usize)
            .checked_mul(size_of::<u64>())
            .and_then(|bytes| advice_offset.checked_add(bytes))
            .ok_or(PackError::LaunchGeometry)?;
        let _ = Self::required_tile_words(active_rows).ok_or(PackError::LaunchGeometry)?;
        Ok(Self {
            trace_rows,
            active_rows,
            counts: narrow,
            total_records: total,
            logical_offsets,
            pointer_offsets,
            first_ordinals,
            catalog_slots,
            refs_offset: refs_offset as u64,
            advice_offset: advice_offset as u64,
            slab_bytes,
        })
    }

    /// Required scratch `u64` words (`13` per 256-row tile per `records.cuh`).
    pub(crate) const fn required_tile_words(active_rows: usize) -> Option<usize> {
        let tiles = if active_rows == 0 {
            1
        } else {
            active_rows.div_ceil(M_TILE)
        };
        tiles.checked_mul(M_CLASSES)
    }

    /// Aligns the appended advice tail to the placed BitZ slab offset (`placed_advice`).
    pub(crate) fn with_advice_offset(mut self, advice_offset: usize) -> Result<Self, PackError> {
        let min_offset =
            usize::try_from(self.advice_offset).map_err(|_| PackError::LaunchGeometry)?;
        if advice_offset < min_offset || !advice_offset.is_multiple_of(size_of::<u64>()) {
            return Err(PackError::LaunchGeometry);
        }
        let slab_bytes = (self.total_records as usize)
            .checked_mul(size_of::<u64>())
            .and_then(|bytes| advice_offset.checked_add(bytes))
            .ok_or(PackError::LaunchGeometry)?;
        self.advice_offset = advice_offset as u64;
        self.slab_bytes = slab_bytes;
        Ok(self)
    }

    /// Packs compact M records on device from resident expanded trace columns
    /// into `slab` (`DeviceTable<F128>`).
    #[expect(
        clippy::too_many_arguments,
        reason = "resident device input/scratch/output tables for the 3-phase M scatter"
    )]
    pub(crate) fn launch_on_device(
        &self,
        ctx: &ProofContext,
        class_table: &DeviceTable<u8>,
        indices: &DeviceTable<u32>,
        rs1: &DeviceTable<u64>,
        rs2: &DeviceTable<u64>,
        rd_pre: &DeviceTable<u64>,
        inc: &DeviceTable<u64>,
        slab: &DeviceTable<F128>,
        tiles: &DeviceTable<u64>,
        status: &DeviceTable<u64>,
        fault: &DeviceTable<F128>,
    ) -> Result<(), PackError> {
        if self.total_records == 0 {
            return Ok(());
        }
        let min_tiles =
            Self::required_tile_words(self.active_rows).ok_or(PackError::LaunchGeometry)?;
        if class_table.is_empty()
            || indices.len() < self.trace_rows
            || rs1.len() < self.trace_rows
            || rs2.len() < self.trace_rows
            || rd_pre.len() < self.trace_rows
            || inc.len() < self.trace_rows
            || slab.len().saturating_mul(size_of::<F128>()) < self.slab_bytes
            || tiles.len() < min_tiles
            || status.len() < M_STATUS_WORDS
            || fault.is_empty()
        {
            return Err(PackError::LaunchGeometry);
        }
        check_disjoint_device_ranges(
            ctx,
            &[
                (
                    class_table.device().addr() as u64,
                    class_table.len(),
                    &class_table.ctx,
                ),
                (
                    indices.device().addr() as u64,
                    indices.len().saturating_mul(size_of::<u32>()),
                    &indices.ctx,
                ),
                (
                    rs1.device().addr() as u64,
                    rs1.len().saturating_mul(size_of::<u64>()),
                    &rs1.ctx,
                ),
                (
                    rs2.device().addr() as u64,
                    rs2.len().saturating_mul(size_of::<u64>()),
                    &rs2.ctx,
                ),
                (
                    rd_pre.device().addr() as u64,
                    rd_pre.len().saturating_mul(size_of::<u64>()),
                    &rd_pre.ctx,
                ),
                (
                    inc.device().addr() as u64,
                    inc.len().saturating_mul(size_of::<u64>()),
                    &inc.ctx,
                ),
            ],
            &[
                (
                    slab.device_mut().addr() as u64,
                    slab.len().saturating_mul(size_of::<F128>()),
                    slab.is_read_only(),
                    &slab.ctx,
                ),
                (
                    tiles.device_mut().addr() as u64,
                    tiles.len().saturating_mul(size_of::<u64>()),
                    tiles.is_read_only(),
                    &tiles.ctx,
                ),
                (
                    status.device_mut().addr() as u64,
                    status.len().saturating_mul(size_of::<u64>()),
                    status.is_read_only(),
                    &status.ctx,
                ),
                (
                    fault.device_mut().addr() as u64,
                    fault.len().saturating_mul(size_of::<F128>()),
                    fault.is_read_only(),
                    &fault.ctx,
                ),
            ],
        )?;
        ctx.zero_table(slab)
            .map_err(|_| PackError::LaunchGeometry)?;
        ctx.zero_table(status)
            .map_err(|_| PackError::LaunchGeometry)?;
        let mut spans = [0u64; M_CLASSES];
        let mut catalog_map = 0u64;
        for (kind, span) in spans.iter_mut().enumerate() {
            *span = (u64::from(self.first_ordinals[kind]) << 32) | u64::from(self.counts[kind]);
            catalog_map |= u64::from(self.catalog_slots[kind]) << (4 * kind);
        }
        let lanes = self.active_rows.div_ceil(M_TILE).max(1) as u64;
        let base = MRecordsLaunch {
            class_table: class_table.device().addr() as u64,
            indices: indices.device().addr() as u64,
            rs1: rs1.device().addr() as u64,
            rs2: rs2.device().addr() as u64,
            rd_pre: rd_pre.device().addr() as u64,
            inc: inc.device().addr() as u64,
            slab: slab.device_mut().addr() as u64,
            tiles: tiles.device_mut().addr() as u64,
            status: status.device_mut().addr() as u64,
            failure_latch: fault.device_mut().addr() as u64,
            trace_rows: self.trace_rows as u64,
            active_rows: self.active_rows as u64,
            lanes,
            slab_bytes: self.slab_bytes as u64,
            class_table_len: class_table.len() as u64,
            refs_offset: self.refs_offset,
            advice_offset: self.advice_offset,
            total_records: u64::from(self.total_records),
            catalog_map,
            phase: 0,
            failure_bit: M_FAILURE_BIT,
            logical_offsets: self.logical_offsets,
            pointer_offsets: self.pointer_offsets,
            spans,
        };
        let phases = [
            MRecordsLaunch { phase: 0, ..base },
            MRecordsLaunch { phase: 1, ..base },
            MRecordsLaunch { phase: 2, ..base },
        ];
        #[cfg(feature = "cuda")]
        {
            let tables = [
                class_table.ordered_fields(),
                indices.ordered_fields(),
                rs1.ordered_fields(),
                rs2.ordered_fields(),
                rd_pre.ordered_fields(),
                inc.ordered_fields(),
                slab.ordered_fields(),
                tiles.ordered_fields(),
                status.ordered_fields(),
                fault.ordered_fields(),
            ];
            ctx.launch("cuda.m.records", tables.iter(), |stream| {
                for launch in &phases {
                    #[expect(
                        unsafe_code,
                        reason = "all tables belong to ctx, are verified disjoint, and are ordered on stream"
                    )]
                    // SAFETY: all tables belong to `ctx`, are verified disjoint, and are ordered on `stream`.
                    let code = unsafe {
                        binary_jolt_m_records_launch((&raw const *launch).cast::<c_void>(), stream)
                    };
                    if code != SUCCESS {
                        return code;
                    }
                }
                SUCCESS
            })
            .map_err(|_| PackError::LaunchGeometry)?;
            let status_host = status.to_host().map_err(|_| PackError::LaunchGeometry)?;
            let fault_host = fault.to_host().map_err(|_| PackError::LaunchGeometry)?;
            let fault_bits = fault_host[0].to_raw() as u32;
            if status_host[0] != 0 || fault_bits != 0 {
                return Err(PackError::KernelFlags {
                    flags: (status_host[0] as u32) | fault_bits,
                });
            }
            Ok(())
        }
        #[cfg(not(feature = "cuda"))]
        {
            let _ = phases;
            Err(PackError::LaunchGeometry)
        }
    }
}
