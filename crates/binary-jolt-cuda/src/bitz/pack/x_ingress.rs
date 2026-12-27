//! Xbigint 21-word event packing, prebound count validation on device, and
//! compact word-major gather into [`BigintPayloadLayout`].

#[cfg(feature = "cuda")]
use std::ffi::c_void;
use std::mem::size_of;

use binary_jolt_isa::BigintOperation;
use binary_jolt_verifier::bitz::piop::{BigintCounts, BIGINT_CLASSES};
use binary_jolt_verifier::bitz::plan::IntegerClass;
use jolt_field::F128;

use super::{check_disjoint_device_ranges, PackError};
use crate::bitz::compact::BigintPayloadLayout;
#[cfg(feature = "cuda")]
use crate::device::{binary_jolt_x_ingress_launch, binary_jolt_x_pack_replay_launch, SUCCESS};
use crate::device::{DeviceTable, ProofContext};

pub(crate) const X_EVENT_WORDS: usize = 21;
pub(crate) const X_PORT_SIDE_WORDS: usize = 6;
const X_MAX_LOGICAL_WORDS: usize = 21;
const X_TILE: usize = 256;
const X_FAILURE_BIT: u32 = 1 << 12;

/// Checked device ABI matching `x_ingress::Launch` in `cuda/bitz/pack/x_ingress.cuh`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct XIngressLaunch {
    events: u64,
    wide_slab: u64,
    port_side: u64,
    tile_counts: u64,
    failure_latch: u64,
    live: u64,
    events_words: u64,
    tile_count_words: u64,
    active_rows: u64,
    wide_bytes: u64,
    prebound_counts: [u32; BIGINT_CLASSES],
    class_logical_offset: [u32; BIGINT_CLASSES],
    class_pointer_offset: [u32; BIGINT_CLASSES],
    class_words: [u32; BIGINT_CLASSES],
    class_excess_mask: [u64; BIGINT_CLASSES],
    class_moduli: [[u64; 4]; BIGINT_CLASSES],
    class_is_inv: [u8; BIGINT_CLASSES],
    class_slack_shift: [u8; BIGINT_CLASSES],
    failure_bit: u32,
}

const _: () = assert!(size_of::<XIngressLaunch>() == 664);

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct ReplayBigintStream {
    headers: u64,
    old_words: u64,
    deltas: u64,
    offset: u64,
    count: u32,
    cls: u32,
    old_stride: u32,
    pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct PackReplayArgs {
    streams: [ReplayBigintStream; BIGINT_CLASSES],
    events: u64,
    events_words: u64,
    active_rows: u64,
    failure_latch: u64,
    stream_count: u32,
    failure_bit: u32,
}

const _: () = {
    assert!(size_of::<ReplayBigintStream>() == 48);
    assert!(size_of::<PackReplayArgs>() == 520);
};

/// Checked Xbigint event packing plan backed by [`BigintPayloadLayout`].
#[derive(Clone, Debug)]
pub(crate) struct XIngressPlan {
    active_rows: u64,
    live: u64,
    counts: [u32; BIGINT_CLASSES],
    wide_bytes: usize,
    logical_offsets: [u32; BIGINT_CLASSES],
    pointer_offsets: [u32; BIGINT_CLASSES],
    class_words: [u32; BIGINT_CLASSES],
    excess_masks: [u64; BIGINT_CLASSES],
    class_moduli: [[u64; 4]; BIGINT_CLASSES],
    class_is_inv: [u8; BIGINT_CLASSES],
    class_slack_shift: [u8; BIGINT_CLASSES],
}

impl XIngressPlan {
    pub(crate) fn for_cut(
        trace_rows: u64,
        active_rows: u64,
        counts: BigintCounts,
    ) -> Result<Self, PackError> {
        if !trace_rows.is_power_of_two() || trace_rows > (1 << 26) || active_rows > trace_rows {
            return Err(PackError::LaunchGeometry);
        }
        let layout = BigintPayloadLayout::new(&counts).map_err(|_| PackError::LaunchGeometry)?;
        let mut narrow = [0u32; BIGINT_CLASSES];
        let mut logical_offsets = [0u32; BIGINT_CLASSES];
        let mut pointer_offsets = [0u32; BIGINT_CLASSES];
        let mut class_words = [0u32; BIGINT_CLASSES];
        let mut excess_masks = [0u64; BIGINT_CLASSES];
        let mut class_moduli = [[0u64; 4]; BIGINT_CLASSES];
        let mut class_is_inv = [0u8; BIGINT_CLASSES];
        let mut class_slack_shift = [0u8; BIGINT_CLASSES];
        let mut live = 0u64;
        for (ordinal, &count) in counts.iter().enumerate() {
            let class =
                IntegerClass::bigint_arithmetic(ordinal).ok_or(PackError::LaunchGeometry)?;
            let bits = class.logical_bits();
            let words = bits.div_ceil(u64::BITS);
            if words == 0 || words as usize > X_MAX_LOGICAL_WORDS {
                return Err(PackError::LaunchGeometry);
            }
            class_words[ordinal] = words;
            let rem = bits % u64::BITS;
            excess_masks[ordinal] = if rem == 0 { 0 } else { !((1u64 << rem) - 1) };
            class_moduli[ordinal] = class.flavour().modulus();
            class_is_inv[ordinal] =
                u8::from(class.flavour().operation() == BigintOperation::InvMod);
            let views = class.views();
            let slack_bits = views
                .len()
                .checked_sub(2)
                .and_then(|idx| views.get(idx))
                .map(|v| v.width)
                .ok_or(PackError::LaunchGeometry)?;
            class_slack_shift[ordinal] = u8::try_from(256u32.saturating_sub(slack_bits))
                .map_err(|_| PackError::LaunchGeometry)?;
            narrow[ordinal] = u32::try_from(count).map_err(|_| PackError::LaunchGeometry)?;
            live = live.checked_add(count).ok_or(PackError::LaunchGeometry)?;
            if let Some((logical, pointers, span_words, _)) = layout.span_info(ordinal) {
                if span_words != words as usize {
                    return Err(PackError::LaunchGeometry);
                }
                logical_offsets[ordinal] =
                    u32::try_from(logical).map_err(|_| PackError::LaunchGeometry)?;
                pointer_offsets[ordinal] =
                    u32::try_from(pointers).map_err(|_| PackError::LaunchGeometry)?;
            }
        }
        if live > active_rows {
            return Err(PackError::LaunchGeometry);
        }
        let _ = Self::required_tile_words(live)?;
        Ok(Self {
            active_rows,
            live,
            counts: narrow,
            wide_bytes: layout.bytes(),
            logical_offsets,
            pointer_offsets,
            class_words,
            excess_masks,
            class_moduli,
            class_is_inv,
            class_slack_shift,
        })
    }

    pub(crate) fn required_tile_words(actual_live: u64) -> Result<usize, PackError> {
        let tiles = usize::try_from(actual_live.div_ceil(X_TILE as u64))
            .map_err(|_| PackError::LaunchGeometry)?;
        tiles
            .checked_mul(BIGINT_CLASSES)
            .ok_or(PackError::LaunchGeometry)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors the flat XIngressLaunch pointer and extent table"
    )]
    fn build_launch(
        &self,
        actual_live: u64,
        events_addr: u64,
        events_words: u64,
        wide_slab_addr: u64,
        port_side_addr: u64,
        tile_counts_addr: u64,
        tile_count_words: u64,
        failure_latch_addr: u64,
    ) -> Result<XIngressLaunch, PackError> {
        if failure_latch_addr == 0 {
            return Err(PackError::LaunchGeometry);
        }
        let needed_events = actual_live
            .checked_mul(X_EVENT_WORDS as u64)
            .ok_or(PackError::LaunchGeometry)?;
        let needed_tiles = Self::required_tile_words(actual_live)? as u64;
        if events_words < needed_events
            || tile_count_words < needed_tiles
            || (actual_live != 0 && (events_addr == 0 || tile_counts_addr == 0))
        {
            return Err(PackError::LaunchGeometry);
        }
        Ok(XIngressLaunch {
            events: events_addr,
            wide_slab: wide_slab_addr,
            port_side: port_side_addr,
            tile_counts: tile_counts_addr,
            failure_latch: failure_latch_addr,
            live: actual_live,
            events_words,
            tile_count_words,
            active_rows: self.active_rows,
            wide_bytes: self.wide_bytes as u64,
            prebound_counts: self.counts,
            class_logical_offset: self.logical_offsets,
            class_pointer_offset: self.pointer_offsets,
            class_words: self.class_words,
            class_excess_mask: self.excess_masks,
            class_moduli: self.class_moduli,
            class_is_inv: self.class_is_inv,
            class_slack_shift: self.class_slack_shift,
            failure_bit: X_FAILURE_BIT,
        })
    }

    /// Packs device-resident Bigint port views into `wide_slab` (`DeviceTable<F128>`).
    #[expect(
        clippy::too_many_arguments,
        reason = "resident device input/scratch/output tables for pack_replay + x_ingress"
    )]
    pub(crate) fn launch_on_device(
        &self,
        ctx: &ProofContext,
        streams_in: &[DeviceBigintStream<'_>],
        events: &DeviceTable<u64>,
        wide_slab: &DeviceTable<F128>,
        port_side: &DeviceTable<u64>,
        tile_counts: &DeviceTable<u32>,
        fault: &DeviceTable<F128>,
    ) -> Result<(), PackError> {
        if streams_in.len() > BIGINT_CLASSES {
            return Err(PackError::LaunchGeometry);
        }
        let mut streams = [ReplayBigintStream::default(); BIGINT_CLASSES];
        let mut actual_live = 0u64;
        let mut seen_counts = [0u32; BIGINT_CLASSES];
        let mut readonly_ranges = Vec::with_capacity(streams_in.len() * 3);
        for (slot, s) in streams_in.iter().enumerate() {
            if s.cls as usize >= BIGINT_CLASSES
                || !matches!(s.old_stride, 8 | 12)
                || !s.headers.len().is_multiple_of(4)
            {
                return Err(PackError::LaunchGeometry);
            }
            let count = s.headers.len() / 4;
            let expected_deltas = count.checked_mul(4).ok_or(PackError::LaunchGeometry)?;
            let expected_old = count
                .checked_mul(s.old_stride as usize)
                .ok_or(PackError::LaunchGeometry)?;
            if s.deltas.len() != expected_deltas || s.old_words.len() != expected_old {
                return Err(PackError::LaunchGeometry);
            }
            let count_u32 = u32::try_from(count).map_err(|_| PackError::LaunchGeometry)?;
            seen_counts[s.cls as usize] = seen_counts[s.cls as usize]
                .checked_add(count_u32)
                .ok_or(PackError::LaunchGeometry)?;
            streams[slot] = ReplayBigintStream {
                headers: s.headers.device().addr() as u64,
                old_words: s.old_words.device().addr() as u64,
                deltas: s.deltas.device().addr() as u64,
                offset: actual_live,
                count: count_u32,
                cls: s.cls,
                old_stride: s.old_stride,
                pad: 0,
            };
            readonly_ranges.push((
                s.headers.device().addr() as u64,
                s.headers.len().saturating_mul(size_of::<u32>()),
                &s.headers.ctx,
            ));
            readonly_ranges.push((
                s.old_words.device().addr() as u64,
                s.old_words.len().saturating_mul(size_of::<u64>()),
                &s.old_words.ctx,
            ));
            readonly_ranges.push((
                s.deltas.device().addr() as u64,
                s.deltas.len().saturating_mul(size_of::<u64>()),
                &s.deltas.ctx,
            ));
            actual_live = actual_live
                .checked_add(u64::from(count_u32))
                .ok_or(PackError::LaunchGeometry)?;
        }
        if seen_counts != self.counts || actual_live != self.live {
            return Err(PackError::LaunchGeometry);
        }
        let needed_events = actual_live
            .checked_mul(X_EVENT_WORDS as u64)
            .ok_or(PackError::LaunchGeometry)?;
        let needed_tiles = Self::required_tile_words(actual_live)?;
        let needed_ports = usize::try_from(actual_live)
            .ok()
            .and_then(|n| n.checked_mul(X_PORT_SIDE_WORDS))
            .ok_or(PackError::LaunchGeometry)?;
        if (events.len() as u64) < needed_events
            || wide_slab.len().saturating_mul(size_of::<F128>()) < self.wide_bytes
            || port_side.len() < needed_ports
            || tile_counts.len() < needed_tiles
            || fault.is_empty()
        {
            return Err(PackError::LaunchGeometry);
        }
        check_disjoint_device_ranges(
            ctx,
            &readonly_ranges,
            &[
                (
                    events.device_mut().addr() as u64,
                    events.len().saturating_mul(size_of::<u64>()),
                    events.is_read_only(),
                    &events.ctx,
                ),
                (
                    wide_slab.device_mut().addr() as u64,
                    wide_slab.len().saturating_mul(size_of::<F128>()),
                    wide_slab.is_read_only(),
                    &wide_slab.ctx,
                ),
                (
                    port_side.device_mut().addr() as u64,
                    port_side.len().saturating_mul(size_of::<u64>()),
                    port_side.is_read_only(),
                    &port_side.ctx,
                ),
                (
                    tile_counts.device_mut().addr() as u64,
                    tile_counts.len().saturating_mul(size_of::<u32>()),
                    tile_counts.is_read_only(),
                    &tile_counts.ctx,
                ),
                (
                    fault.device_mut().addr() as u64,
                    fault.len().saturating_mul(size_of::<F128>()),
                    fault.is_read_only(),
                    &fault.ctx,
                ),
            ],
        )?;
        ctx.zero_table(wide_slab)
            .map_err(|_| PackError::LaunchGeometry)?;
        let pack_args = PackReplayArgs {
            streams,
            events: events.device_mut().addr() as u64,
            events_words: events.len() as u64,
            active_rows: self.active_rows,
            failure_latch: fault.device_mut().addr() as u64,
            stream_count: streams_in.len() as u32,
            failure_bit: X_FAILURE_BIT,
        };
        let launch = self.build_launch(
            actual_live,
            events.device().addr() as u64,
            events.len() as u64,
            wide_slab.device_mut().addr() as u64,
            port_side.device_mut().addr() as u64,
            tile_counts.device_mut().addr() as u64,
            tile_counts.len() as u64,
            fault.device_mut().addr() as u64,
        )?;
        #[cfg(feature = "cuda")]
        {
            let mut tables = vec![
                events.ordered_fields(),
                wide_slab.ordered_fields(),
                port_side.ordered_fields(),
                tile_counts.ordered_fields(),
                fault.ordered_fields(),
            ];
            for s in streams_in {
                tables.push(s.headers.ordered_fields());
                tables.push(s.old_words.ordered_fields());
                tables.push(s.deltas.ordered_fields());
            }
            ctx.launch("cuda.x.ingress", tables.iter(), |stream| {
                #[expect(
                    unsafe_code,
                    reason = "all input/scratch/output tables belong to ctx, are verified disjoint, and are ordered on stream"
                )]
                // SAFETY: all input, scratch, and output tables belong to `ctx`, are verified disjoint, and are ordered on `stream`.
                let code = unsafe {
                    binary_jolt_x_pack_replay_launch(
                        (&raw const pack_args).cast::<c_void>(),
                        stream,
                    )
                };
                if code != SUCCESS {
                    return code;
                }
                #[expect(
                    unsafe_code,
                    reason = "events was populated on stream by pack_replay_launch"
                )]
                // SAFETY: `events` was populated on `stream` by `binary_jolt_x_pack_replay_launch` and all tables are verified disjoint.
                unsafe {
                    binary_jolt_x_ingress_launch((&raw const launch).cast::<c_void>(), stream)
                }
            })
            .map_err(|_| PackError::LaunchGeometry)?;
            let fault_host = fault.to_host().map_err(|_| PackError::LaunchGeometry)?;
            let fault_bits = fault_host[0].to_raw() as u32;
            if fault_bits != 0 {
                return Err(PackError::KernelFlags { flags: fault_bits });
            }
            Ok(())
        }
        #[cfg(not(feature = "cuda"))]
        {
            let _ = (pack_args, launch);
            Err(PackError::LaunchGeometry)
        }
    }
}

/// Borrowed device-resident Bigint stream passed to [`XIngressPlan::launch_on_device`].
#[derive(Clone, Copy)]
pub(crate) struct DeviceBigintStream<'a> {
    pub(crate) cls: u32,
    pub(crate) old_stride: u32,
    pub(crate) headers: &'a DeviceTable<u32>,
    pub(crate) old_words: &'a DeviceTable<u64>,
    pub(crate) deltas: &'a DeviceTable<u64>,
}
