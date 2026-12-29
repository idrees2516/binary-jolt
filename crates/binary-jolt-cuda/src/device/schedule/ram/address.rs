use std::ffi::c_void;
use std::ops::RangeInclusive;
use std::ptr;

use binary_jolt_kernels::ram::RamRound;
use binary_jolt_kernels::source::layout::TraceLayout;
use binary_jolt_transcript::schedule::Failure;
use jolt_field::F128;

pub(crate) use super::allocation::PROTECTED_RANGES as MAX_RANGES;
use super::allocation::{
    equality_entries, RamAllocationPlan, RamArgs, RamPortArgs, RamPortCounts, CHECKPOINT_BINDS,
};
use super::batch::Projection;
use super::ports::{AddressPorts, RawHistory};
use super::{disjoint, RamInitial, RamRanges, RamTrace, MAX_BLOCKS, MAX_POINT_BITS};
use crate::device::ffi::{Handle, Status, SUCCESS};
use crate::device::schedule::outer::{equality, Slots, Table};
use crate::device::schedule::ScheduleError;
use crate::device::{DeviceTable, ExpandedTrace, ProofContext, Shape, TableId};
#[cfg(test)]
use crate::CudaError;

pub(super) const PARTIAL_STRIDE: usize = 32;
// Slot 0 holds q_prefix, slots 1..82 hold up to 81 packed moments, and slots
// 82..85 hold the degree-2 claim state when ports are absent.
const MESSAGE_FIELDS: usize = 1 + 81 + 3;
const TABLES: usize = 13;

enum DeviceRound {
    Scan {
        phase_start: usize,
        phase_width: usize,
        bit: usize,
        pack_bits: usize,
        recent: usize,
        mode: u32,
    },
    Cached {
        mode: u32,
    },
}

fn supported_address_bits(bits: usize) -> bool {
    (2..=30).contains(&bits)
}

/// Number of address bits packed into one scan when `rem` bits remain in the phase.
fn step_width(rem: usize, can_pack4: bool) -> usize {
    if rem == 4 && can_pack4 {
        4
    } else if rem >= 7 || matches!(rem, 3 | 5 | 6) {
        3
    } else if rem == 1 {
        1
    } else {
        2
    }
}

fn device_round(
    round: usize,
    address_bits: usize,
    log_t: usize,
    occupied: bool,
    can_pack4: bool,
) -> Option<DeviceRound> {
    if !supported_address_bits(address_bits) {
        return None;
    }
    let RamRound::Address {
        phase_start,
        phase_width,
        bit,
        ..
    } = RamRound::with_ports(round, address_bits, log_t)?
    else {
        return None;
    };
    let occ_bit = if occupied { 8u32 } else { 0u32 };
    let (mut cursor, mut prev_width) = (0, 0);
    while cursor < phase_width {
        let width = step_width(phase_width - cursor, can_pack4);
        if bit < cursor + width {
            return Some(if bit == cursor {
                DeviceRound::Scan {
                    phase_start,
                    phase_width,
                    bit,
                    pack_bits: width,
                    recent: prev_width,
                    mode: occ_bit | (width - 1) as u32,
                }
            } else {
                let offset = bit - cursor;
                let sub = match (width, offset) {
                    (4, 1) => 6,
                    (4, 2) | (3, 1) => 5,
                    _ => 4,
                };
                DeviceRound::Cached {
                    mode: occ_bit | sub,
                }
            });
        }
        prev_width = width;
        cursor += width;
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Work {
    Records,
    RankA,
    RankB,
    Tickets,
    Blocks,
    Groups,
    Checkpoints,
    Representatives,
    Weights,
    Controls,
    Partials,
    Message,
    CycleEq,
}

fn table_shape() -> ScheduleError {
    ScheduleError::at(0, Failure::TableShape)
}

/// The radix plan sizes physical entries. Family claims and protection slots
/// are sized separately from the verifier plan, including empty partitions.
pub(super) fn address_plan(
    cycles: usize,
    bits: usize,
    counts: RamPortCounts,
) -> Result<RamAllocationPlan, ScheduleError> {
    if bits == 0
        || bits > 30
        || counts.writer_families > counts.families
        || counts.protected && counts.writer_families == 0
        || counts.families == 0 && counts != RamPortCounts::default()
    {
        return Err(table_shape());
    }
    let physical = RamPortCounts {
        families: counts.families.min(counts.groups),
        writer_families: counts.writer_families.min(counts.writer_groups),
        protected: counts.protected && counts.writers != 0,
        ..counts
    };
    RamAllocationPlan::with_ports(cycles, bits, 0, physical).map_err(|_| table_shape())
}

pub(crate) fn address_tables(
    log_t: usize,
    address_bits: usize,
    counts: RamPortCounts,
) -> Result<(RamAllocationPlan, [(Work, usize); TABLES]), ScheduleError> {
    let cycles = u32::try_from(log_t)
        .ok()
        .and_then(|bits| 1usize.checked_shl(bits))
        .ok_or_else(table_shape)?;
    let plan = address_plan(cycles, address_bits, counts)?;
    let rank_fields = plan.entries().div_ceil(2);

    let compact = counts.families == 0;
    let tables = [
        (Work::Records, rank_fields),
        (Work::RankA, rank_fields),
        (Work::RankB, rank_fields),
        (Work::Tickets, (plan.entry_chunks() + 1).div_ceil(2)),
        (Work::Blocks, (3 * plan.blocks()).div_ceil(2)),
        (Work::Groups, (plan.groups() + 1).div_ceil(2)),
        (Work::Checkpoints, plan.checkpoint_entries()),
        // Each compact read keeps its offset within a chunk of 4096 cycles.
        (
            Work::Representatives,
            if compact { cycles.div_ceil(16) } else { 1 },
        ),
        (Work::Weights, if compact { cycles / 2 } else { 1 }),
        (Work::Controls, plan.control_entries()),
        (
            Work::Partials,
            PARTIAL_STRIDE * plan.blocks().min(MAX_BLOCKS),
        ),
        (Work::Message, MESSAGE_FIELDS),
        (Work::CycleEq, equality_entries(cycles)),
    ];
    Ok((plan, tables))
}

/// Workspace for the chronological scan shared by all address rounds.
#[derive(Debug)]
pub(crate) struct AddressLayout {
    plan: RamAllocationPlan,
    counts: RamPortCounts,
    sizes: [usize; TABLES],
    ids: [TableId<F128>; TABLES],
}

impl AddressLayout {
    pub(crate) fn declare(
        shape: &mut Shape,
        log_t: usize,
        address_bits: usize,
        live: RangeInclusive<u32>,
    ) -> Result<Self, ScheduleError> {
        Self::declare_with_ports(shape, log_t, address_bits, live, RamPortCounts::default())
    }

    pub(crate) fn declare_with_ports(
        shape: &mut Shape,
        log_t: usize,
        address_bits: usize,
        live: RangeInclusive<u32>,
        counts: RamPortCounts,
    ) -> Result<Self, ScheduleError> {
        let (plan, tables) = address_tables(log_t, address_bits, counts)?;
        let sizes = tables.map(|(_, size)| size);
        let [a, b, c, d, e, f, g, h, i, j, k, l, m] =
            sizes.map(|size| shape.table(size, live.clone()));
        let ids = [a?, b?, c?, d?, e?, f?, g?, h?, i?, j?, k?, l?, m?];
        Ok(Self {
            plan,
            counts,
            sizes,
            ids,
        })
    }

    fn active(
        &self,
        counts: RamPortCounts,
    ) -> Result<(RamAllocationPlan, [usize; TABLES]), ScheduleError> {
        if counts == self.counts {
            return Ok((self.plan, self.sizes));
        }
        if !self.counts.covers(counts) {
            return Err(table_shape());
        }
        // A shorter directory can remove whole radix chunks. Launch scans
        // and reduce partials for the live entries only.
        let (plan, tables) = address_tables(
            self.plan.cycles().ilog2() as usize,
            self.plan.address_bits(),
            counts,
        )?;
        Ok((plan, tables.map(|(_, size)| size)))
    }

    pub(crate) fn prepare<'a>(
        &self,
        ctx: &ProofContext,
        r_cycle: &[F128],
        tables: AddressTables<'a>,
    ) -> Result<FoldedAddress<'a>, ScheduleError> {
        let bits = self.plan.address_bits();
        let cycles = self.plan.cycles();
        if !supported_address_bits(bits)
            || tables.trace.address_bits() != bits
            || tables.initial.address_bits() != bits
            || tables.ranges.address_bits() != bits
            || tables.trace.log_t() != cycles.ilog2() as usize
            || r_cycle.len() != tables.trace.log_t()
            || tables.ranges.table().len() > MAX_RANGES
            || tables.inc.len() < cycles
            || tables.gamma.len() != 1
            || tables.lift.len() != 64
            || tables.compact_weights.is_some_and(|w| w.len() < cycles / 2)
            || tables.phase_scratch.iter().any(|b| b.is_empty())
            || tables
                .ports
                .as_ref()
                .is_some_and(|ports| !ports.fits_address(bits, !tables.ranges.table().is_empty()))
        {
            return Err(table_shape());
        }
        let counts = tables.ports.map(|ports| ports.counts).unwrap_or_default();
        let (plan, sizes) = self.active(counts)?;
        let (lo, hi) = r_cycle.split_at(r_cycle.len() / 2);
        let split: Vec<_> = equality(lo).into_iter().chain(equality(hi)).collect();
        let [a, b, c, d, e, f, g, h, i, j, k, l, m] = std::array::from_fn(|slot| {
            if slot == Work::CycleEq as usize {
                DeviceTable::from_host(ctx, self.ids[slot], &split).map(DeviceTable::into_read_only)
            } else {
                ctx.reserve(self.ids[slot], sizes[slot])
            }
        });
        let native = if tables.ports.is_none() {
            tables
                .expanded
                .map(|expanded| {
                    if !expanded
                        .ram_trace()
                        .is_some_and(|t| t.table().lease.same_claim(&tables.trace.table().lease))
                    {
                        return Err(table_shape());
                    }
                    let lease = |index: usize| {
                        expanded
                            .words()
                            .get(index)
                            .filter(|t| t.len() == cycles)
                            .map(DeviceTable::ordered_fields)
                            .ok_or_else(table_shape)
                    };
                    Ok::<_, ScheduleError>([
                        lease(TraceLayout::ram_read_value())?,
                        lease(TraceLayout::inc_word())?,
                    ])
                })
                .transpose()?
        } else {
            None
        };
        let folded = FoldedAddress {
            native,
            plan,
            tables,
            work: [a?, b?, c?, d?, e?, f?, g?, h?, i?, j?, k?, l?, m?],
        };
        if !disjoint(
            folded
                .inputs()
                .filter(|table| !table.is_empty())
                .map(Table::region),
        ) {
            return Err(table_shape());
        }
        Ok(folded)
    }
}

impl<'a> AddressPorts<'a> {
    fn fits_address(&self, bits: usize, masked: bool) -> bool {
        let counts = self.counts;
        counts.occurrences != 0
            && self.cycles.len() > counts.cycles
            && self.occurrences.len() >= counts.occurrences.div_ceil(2)
            && self.reads.len() >= counts.occurrences
            && self.writers.len() >= counts.writers.div_ceil(4)
            && self.deltas.len() >= counts.writers
            && self.q.map(DeviceTable::len) == counts.protected.then_some(bits)
            && (!masked || counts.writers == 0 || counts.protected)
    }

    fn address_inputs(&self) -> impl Iterator<Item = &'a DeviceTable<F128>> {
        let include_writers = self.counts.writers != 0;
        [self.cycles, self.occurrences, self.reads]
            .into_iter()
            .chain(
                [self.writers, self.deltas]
                    .into_iter()
                    .chain(self.q)
                    .filter(move |_| include_writers),
            )
    }

    fn address_args<'s>(
        &'s self,
        step: &impl Slots<&'s DeviceTable<F128>>,
        cycles: usize,
    ) -> Result<RamPortArgs, Failure> {
        let counts = self.counts;
        let address = |table| step.input(table).map(|p| p.addr() as u64);
        let mut args = RamPortArgs {
            cycles: address(self.cycles)?,
            occurrences: address(self.occurrences)?,
            reads: address(self.reads)?,
            entries: (cycles + counts.occurrences + counts.writers) as u64,
            occupied_cycles: counts.cycles as u64,
            read_count: counts.occurrences as u64,
            writer_count: counts.writers as u64,
            q_prefix: [1, 0],
            ..RamPortArgs::default()
        };
        if counts.writers != 0 {
            args.writers = address(self.writers)?;
            args.deltas = address(self.deltas)?;
            args.q = self.q.map(address).transpose()?.unwrap_or_default();
        }
        Ok(args)
    }

    fn cached_writes(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        masked: bool,
        blocks: usize,
    ) -> Result<(*const c_void, u32), Failure> {
        // A declared writer family can have a point but no writer leases.
        if self.counts.writers == 0 {
            return Ok((ptr::null(), 0));
        }
        let Some(q) = self.q else {
            return Ok((ptr::null(), 0));
        };
        let grid = if masked {
            self.counts
                .writers
                .div_ceil(256)
                .min(blocks.min(MAX_BLOCKS))
        } else {
            0
        };
        Ok((step.input(q)?, grid as u32))
    }
}

/// Read inputs shared with the RAM cycle rounds.
pub(crate) struct AddressTables<'a> {
    pub(crate) expanded: Option<&'a ExpandedTrace>,
    pub(crate) trace: &'a RamTrace,
    pub(crate) initial: &'a RamInitial,
    pub(crate) ranges: &'a RamRanges,
    pub(crate) gamma: &'a DeviceTable<F128>,
    pub(crate) lift: &'a DeviceTable<F128>,
    pub(crate) inc: &'a DeviceTable<F128>,
    pub(crate) ports: Option<AddressPorts<'a>>,
    /// Optional `cycles / 2`-field scratch bank (e.g. `cycle.a[0]`, unused until
    /// cycle round 1) enabling idle/repeated-read compaction in `Ports` mode
    /// with zero extra VRAM.
    pub(crate) compact_weights: Option<&'a DeviceTable<F128>>,
    /// Unused cycle banks (`[cycle.a[1], cycle.b[0], cycle.b[1]]`) for
    /// phase-level weight/delta materialization during address rounds at zero extra VRAM.
    pub(crate) phase_scratch: [&'a DeviceTable<F128>; 3],
}

/// Native and port scans pack adjacent bits within a phase. Cached rounds
/// only rescan protected port writes.
pub(crate) struct FoldedAddress<'a> {
    plan: RamAllocationPlan,
    tables: AddressTables<'a>,
    native: Option<[DeviceTable<F128>; 2]>,
    work: [DeviceTable<F128>; TABLES],
}

impl FoldedAddress<'_> {
    pub(crate) fn inputs(&self) -> impl Iterator<Item = &DeviceTable<F128>> {
        self.work
            .iter()
            .chain(self.native.iter().flatten())
            .chain([
                self.tables.trace.table(),
                self.tables.initial.table(),
                self.tables.ranges.table(),
                self.tables.gamma,
                self.tables.lift,
                self.tables.inc,
            ])
            .chain(
                self.tables
                    .ports
                    .iter()
                    .flat_map(AddressPorts::address_inputs),
            )
            .chain(self.tables.compact_weights)
            .chain(self.tables.phase_scratch)
    }

    pub(crate) fn enqueue(
        &self,
        step: &Projection<'_, '_>,
        round: usize,
        address_draws: &[usize],
        input_claim: F128,
    ) -> Result<(Status, u8), Failure> {
        let address_bits = self.plan.address_bits();
        let log_t = self.tables.trace.log_t();
        let occupied = self.tables.ports.is_some();
        let can_pack4 = self.plan.blocks() >= 3;
        let degree = if occupied { 3 } else { 2 };
        let kind = device_round(round, address_bits, log_t, occupied, can_pack4)
            .ok_or(Failure::TableShape)?;
        if address_draws.len() != address_bits
            || address_draws.first().copied() != Some(1)
            || address_draws
                .windows(2)
                .any(|pair| pair[0].checked_add(1) != Some(pair[1]))
        {
            return Err(Failure::TableShape);
        }
        let bound = address_draws.get(..round).ok_or(Failure::TableShape)?;
        let mut draws = [ptr::null(); MAX_POINT_BITS];
        for (pointer, &draw) in draws.iter_mut().zip(bound) {
            *pointer = step.draw(draw)?;
        }
        let previous = bound
            .last()
            .map_or(Ok(ptr::null()), |draw| step.draw(*draw))?;
        let (out, stream) = step.destination();
        let work = |i: Work| step.input(&self.work[i as usize]);
        let coefficient = step.draw(0)?;
        let status = step.status();
        let mut message = MessageArgs {
            partials: work(Work::Partials)?,
            state: work(Work::Message)?.cast_mut(),
            previous,
            coefficient,
            out,
            initial_claim: [
                input_claim.to_raw() as u64,
                (input_claim.to_raw() >> 64) as u64,
            ],
            status,
            grid: self.plan.blocks().min(MAX_BLOCKS) as u32,
            mode: 0,
            q: ptr::null(),
            round: round as u32,
            pad: 0,
        };
        let result = match kind {
            DeviceRound::Scan {
                phase_start,
                phase_width,
                bit,
                pack_bits,
                recent,
                mode,
            } => {
                message.mode = mode;
                if pack_bits == 4 {
                    message.grid = (32 * message.grid) / 96;
                }
                let address_scan = self.address_scan(
                    step,
                    draws,
                    phase_start,
                    phase_width,
                    bit,
                    (pack_bits - 1) as u32,
                    recent,
                    status,
                )?;
                message.q = ptr::without_provenance(address_scan.scan.args.ports.q as usize);
                // SAFETY: the layout bounds the work and scratch tables and the
                // batch lends the leased source tables and bound draws.
                let status = unsafe { address_scan.enqueue(stream) };
                if status != SUCCESS {
                    return Ok((status, degree));
                }
                // SAFETY: same leases as the scan, with the batch's degree + 1 fields.
                unsafe { emit(&message, stream) }
            }
            DeviceRound::Cached { mode } if !previous.is_null() => {
                message.mode = mode;
                if let Some(ports) = &self.tables.ports {
                    (message.q, message.grid) = ports.cached_writes(
                        step,
                        !self.tables.ranges.table().is_empty(),
                        self.plan.blocks(),
                    )?;
                    if message.grid != 0 {
                        let RamRound::Address {
                            phase_start,
                            phase_width,
                            bit,
                            ..
                        } = RamRound::with_ports(round, address_bits, log_t)
                            .ok_or(Failure::TableShape)?
                        else {
                            return Err(Failure::TableShape);
                        };
                        let mut address_scan = self.address_scan(
                            step,
                            draws,
                            phase_start,
                            phase_width,
                            bit,
                            0,
                            0,
                            status,
                        )?;
                        address_scan.scan.args.x[9] = message.grid;
                        // SAFETY: controls and port writers borrow the same stream-ordered leases.
                        let status = unsafe { build_controls(&address_scan.scan.controls, stream) };
                        if status != SUCCESS {
                            return Ok((status, degree));
                        }
                        // SAFETY: cached_writes bounds the grid by the leased partials.
                        let status = unsafe {
                            address_launch(&address_scan, AddressKernel::PortWrites, stream)
                        };
                        if status != SUCCESS {
                            return Ok((status, degree));
                        }
                    }
                } else {
                    message.grid = 0;
                }
                // SAFETY: the preceding packed scan owns the cached sums in this workspace.
                unsafe { emit(&message, stream) }
            }
            DeviceRound::Cached { .. } => return Err(Failure::TableShape),
        };
        Ok((result, degree))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors the packed scan geometry and leased draws"
    )]
    fn address_scan<'s>(
        &'s self,
        step: &impl Slots<&'s DeviceTable<F128>>,
        draws: [*const c_void; MAX_POINT_BITS],
        phase_start: usize,
        phase_width: usize,
        bit: usize,
        pack_mode: u32,
        recent: usize,
        status: Handle,
    ) -> Result<AddressScan, Failure> {
        let scan = self.scan_step(
            step,
            draws,
            phase_start,
            phase_width,
            bit,
            pack_mode,
            recent,
            status,
        )?;
        let [w0, w1, inc] = self.tables.phase_scratch;
        Ok(AddressScan {
            scan,
            buf_w0: step.input(w0)?.cast_mut(),
            buf_w1: step.input(w1)?.cast_mut(),
            buf_inc: step.input(inc)?.cast_mut(),
            cap_w0: w0.len() as u64,
            cap_w1: w1.len() as u64,
            cap_inc: inc.len() as u64,
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors the packed scan geometry and leased draws"
    )]
    fn scan_step<'s>(
        &'s self,
        step: &impl Slots<&'s DeviceTable<F128>>,
        draws: [*const c_void; MAX_POINT_BITS],
        phase_start: usize,
        phase_width: usize,
        bit: usize,
        pack_mode: u32,
        recent: usize,
        status: Handle,
    ) -> Result<Scan, Failure> {
        let work = |i: Work| step.input(&self.work[i as usize]);
        let cycles = self.plan.cycles();
        let address_bits = self.plan.address_bits();
        let log_t = self.tables.trace.log_t();
        let round = phase_start + bit;
        let new_phase = bit == 0;
        let controls = work(Work::Controls)?;
        let field = |offset: usize| controls.wrapping_byte_add(16 * offset);
        let eq_capacity = self.plan.address_eq_entries();
        let checkpoint_bind = field(2 * eq_capacity);
        let protected_offset = 2 * eq_capacity + CHECKPOINT_BINDS;
        let mut raw = RawHistory::default();
        if let Some([old, inc]) = &self.native {
            raw.native_old = step.input(old)?.addr() as u64;
            raw.native_inc = step.input(inc)?.addr() as u64;
        }
        raw.status = status.addr() as u64;
        let ranges = self.tables.ranges.table();
        let mut p = [0; 25];
        for (slot, name) in [
            (0, Work::Records),
            (1, Work::RankA),
            (2, Work::RankB),
            (3, Work::Tickets),
            (4, Work::Blocks),
            (5, Work::Groups),
            (6, Work::Checkpoints),
            (9, Work::CycleEq),
            (14, Work::Partials),
            (17, Work::Weights),
        ] {
            p[slot] = work(name)?.addr() as u64;
        }
        p[7] = step.input(self.tables.initial.table())?.addr() as u64;
        p[8] = step.input(self.tables.inc)?.addr() as u64;
        p[10] = controls.addr() as u64;
        p[11] = checkpoint_bind.addr() as u64;
        p[12] = field(eq_capacity).addr() as u64;
        p[13] = step.input(self.tables.lift)?.addr() as u64;
        let compact_ports = self.tables.ports.is_some()
            && raw.native_old == 0
            && self.tables.compact_weights.is_some();
        if let Some(weights) = self.tables.compact_weights.filter(|_| compact_ports) {
            p[17] = step.input(weights)?.addr() as u64;
        }
        p[23] = step.input(self.tables.trace.table())?.addr() as u64;
        p[24] = work(Work::Representatives)?.addr() as u64;
        let mut n = [0; 13];
        n[0] = cycles as u64;
        n[1] = (self.plan.blocks() - self.plan.groups()) as u64;
        n[2] = self.plan.blocks() as u64;
        n[3] = self.plan.groups() as u64;
        n[4] = self.tables.initial.table().len() as u64;
        n[5] = self.plan.checkpoint_entries() as u64;
        n[6] = self.work[Work::Partials as usize].len() as u64;
        let mut x = [0; 32];
        x[0] = phase_start as u32;
        x[1] = phase_width as u32;
        x[2] = round as u32;
        x[3] = pack_mode;
        x[5] = (log_t / 2) as u32;
        x[6] = (phase_start / 2) as u32;
        x[7] = recent as u32;
        x[8] = (round / 2) as u32;
        x[9] = self.plan.blocks().min(MAX_BLOCKS) as u32;
        x[19] = protected_offset as u32;
        x[20] = (2 * ranges.len()) as u32;
        x[21] = u32::try_from(step.index()).map_err(|_| Failure::TableShape)?;
        x[22] = u32::from(compact_ports);
        x[24] = address_bits as u32;
        let args = RamArgs {
            p,
            n,
            x,
            suffix_mass: [0, 0],
            ports: self
                .tables
                .ports
                .as_ref()
                .map(|ports| ports.address_args(step, cycles))
                .transpose()?
                .unwrap_or_default(),
            port_cycle: Default::default(),
        };
        Ok(Scan {
            args,
            raw,
            controls: ControlArgs {
                draws,
                phase_eq: controls.cast_mut(),
                address_eq: field(eq_capacity).cast_mut(),
                binds: checkpoint_bind.cast_mut(),
                protection: field(protected_offset).cast_mut(),
                ranges: step.input(ranges)?,
                gamma: step.input(self.tables.gamma)?,
                q: ptr::without_provenance(args.ports.q as usize),
                phase: phase_start as u32,
                round: round as u32,
                recent: recent as u32,
                ranges_count: ranges.len() as u32,
                new_phase: u32::from(new_phase),
                address_bits: address_bits as u32,
            },
        })
    }
}

#[repr(C)]
struct ControlArgs {
    draws: [*const c_void; MAX_POINT_BITS],
    phase_eq: Handle,
    address_eq: Handle,
    binds: Handle,
    protection: Handle,
    ranges: *const c_void,
    gamma: *const c_void,
    q: *const c_void,
    phase: u32,
    round: u32,
    recent: u32,
    ranges_count: u32,
    new_phase: u32,
    address_bits: u32,
}

#[repr(C)]
struct MessageArgs {
    partials: *const c_void,
    state: Handle,
    previous: *const c_void,
    coefficient: *const c_void,
    out: Handle,
    initial_claim: [u64; 2],
    status: Handle,
    grid: u32,
    mode: u32,
    q: *const c_void,
    round: u32,
    pad: u32,
}

#[repr(C)]
struct Scan {
    args: RamArgs,
    raw: RawHistory,
    controls: ControlArgs,
}

#[repr(C)]
struct AddressScan {
    scan: Scan,
    buf_w0: Handle,
    buf_w1: Handle,
    buf_inc: Handle,
    cap_w0: u64,
    cap_w1: u64,
    cap_inc: u64,
}

const _: () = assert!(
    size_of::<Scan>() == 1848 && size_of::<AddressScan>() == 1896 && size_of::<MessageArgs>() == 88
);

impl AddressScan {
    /// # Safety
    /// All pointers must hold the declared capacities through stream completion.
    unsafe fn enqueue(self, stream: Handle) -> Status {
        // SAFETY: each descriptor references the caller's stream-ordered leases.
        unsafe {
            if self.scan.controls.round == 0 {
                let status = address_launch(&self, AddressKernel::EntriesSort, stream);
                if status != SUCCESS {
                    return status;
                }
            }
            if self.scan.controls.new_phase != 0 {
                let status = address_launch(&self, AddressKernel::PreparePhase, stream);
                if status != SUCCESS {
                    return status;
                }
            }
            let status = build_controls(&self.scan.controls, stream);
            if status != SUCCESS {
                return status;
            }
            address_launch(&self, AddressKernel::Scan, stream)
        }
    }
}

#[derive(Clone, Copy)]
#[repr(u32)]
enum AddressKernel {
    EntriesSort = 0,
    PreparePhase = 1,
    Scan = 2,
    PortWrites = 3,
}

#[cfg(feature = "cuda")]
mod launches {
    use super::{AddressKernel, AddressScan, ControlArgs, Handle, MessageArgs, Status};
    use crate::device::telemetry;

    mod raw {
        use super::{AddressScan, ControlArgs, Handle, MessageArgs, Status};

        extern "C" {
            pub(super) fn bjg_ram_address(
                args: *const AddressScan,
                kind: u32,
                stream: Handle,
            ) -> Status;
            pub(super) fn bjg_ram_address_controls(
                args: *const ControlArgs,
                stream: Handle,
            ) -> Status;
            pub(super) fn bjg_ram_address_message(
                args: *const MessageArgs,
                stream: Handle,
            ) -> Status;
        }
    }

    pub(super) unsafe fn build_controls(args: &ControlArgs, stream: Handle) -> Status {
        telemetry::called("bjg_ram_address_controls");
        // SAFETY: the caller holds the stream-ordered leases.
        unsafe { raw::bjg_ram_address_controls(args, stream) }
    }

    pub(super) unsafe fn address_launch(
        args: &AddressScan,
        kind: AddressKernel,
        stream: Handle,
    ) -> Status {
        telemetry::called("bjg_ram_address");
        // SAFETY: the caller holds the stream-ordered leases.
        unsafe { raw::bjg_ram_address(args, kind as u32, stream) }
    }

    pub(super) unsafe fn emit(args: &MessageArgs, stream: Handle) -> Status {
        telemetry::called("bjg_ram_address_message");
        // SAFETY: the caller holds the stream-ordered leases.
        unsafe { raw::bjg_ram_address_message(args, stream) }
    }
}

#[cfg(not(feature = "cuda"))]
mod launches {
    use super::{AddressKernel, AddressScan, ControlArgs, Handle, MessageArgs, Status};
    use crate::device::ffi::ERROR_NO_DEVICE;

    pub(super) unsafe fn build_controls(_: &ControlArgs, _: Handle) -> Status {
        ERROR_NO_DEVICE
    }

    pub(super) unsafe fn address_launch(_: &AddressScan, kind: AddressKernel, _: Handle) -> Status {
        let _ = kind as u32;
        ERROR_NO_DEVICE
    }

    pub(super) unsafe fn emit(_: &MessageArgs, _: Handle) -> Status {
        ERROR_NO_DEVICE
    }
}

use launches::{address_launch, build_controls, emit};

// keep: (c) reads and zero-delta writers can cross a radix chunk together
#[test]
fn occupied_address_plan_prices_every_chronological_slot() -> Result<(), ScheduleError> {
    let mut shape = Shape::new(12, 1, Vec::new());
    let counts = RamPortCounts {
        occurrences: 2,
        writers: 1,
        cycles: 1,
        groups: 1,
        writer_groups: 1,
        families: 1,
        writer_families: 1,
        protected: true,
    };
    let layout = AddressLayout::declare_with_ports(&mut shape, 12, 12, 0..=0, counts)?;
    for slot in [Work::Records, Work::RankA, Work::RankB] {
        assert_eq!(layout.sizes[slot as usize], 2050);
    }
    assert_eq!(layout.plan.blocks(), 6);
    assert_eq!(layout.sizes[Work::Weights as usize], 1);
    for bits in [11, 21] {
        let port_layout = AddressLayout::declare_with_ports(&mut shape, 12, bits, 0..=0, counts)?;
        assert_eq!(port_layout.plan.groups(), 1 << (bits - 10));
    }
    for unsupported in [0, 31, 32] {
        assert!(
            AddressLayout::declare_with_ports(&mut shape, 12, unsupported, 0..=0, counts).is_err()
        );
    }
    assert!(AddressLayout::declare_with_ports(
        &mut shape,
        31,
        12,
        0..=0,
        RamPortCounts {
            occurrences: 1 << 31,
            ..counts
        }
    )
    .is_err());
    Ok(())
}

#[cfg(all(test, feature = "test-utils"))]
mod tests;

// keep: (b) capacity padding must not add radix chunks or change family slots.
#[test]
fn occupied_address_scan_uses_live_chunks() -> Result<(), ScheduleError> {
    let mut shape = Shape::new(12, 1, Vec::new());
    let capacity = RamPortCounts {
        occurrences: 8192,
        writers: 4096,
        cycles: 4096,
        groups: 4096,
        writer_groups: 2048,
        families: 2,
        writer_families: 1,
        protected: true,
    };
    let layout = AddressLayout::declare_with_ports(&mut shape, 12, 12, 0..=0, capacity)?;
    let live = RamPortCounts {
        occurrences: 4,
        writers: 2,
        cycles: 2,
        groups: 2,
        writer_groups: 1,
        ..capacity
    };
    let (plan, sizes) = layout.active(live)?;
    assert_eq!(plan.entries(), 4096 + 6);
    assert!(plan.entry_chunks() < layout.plan.entry_chunks());
    assert_eq!(
        sizes[Work::Partials as usize],
        PARTIAL_STRIDE * plan.blocks()
    );
    assert!(layout
        .active(RamPortCounts {
            families: 1,
            ..live
        })
        .is_err());
    assert!(layout
        .active(RamPortCounts {
            writers: 4098,
            ..capacity
        })
        .is_err());
    Ok(())
}

// keep: (c) every MSD sort buffer must fit the checkpoint and block banks across supported widths.
#[test]
fn msd_passes_fit_checkpoints() -> Result<(), CudaError> {
    use super::allocation::{BLOCK_ENTRIES, PHASE_CELLS};
    for bits in 2..=30 {
        for log in [1, 12, 13, 26, 31] {
            let plan = RamAllocationPlan::with_ports(1 << log, bits, 0, RamPortCounts::default())?;
            assert_eq!(plan.checkpoint_entries(), plan.blocks() * PHASE_CELLS);
            assert!(plan.checkpoint_entries() > plan.groups());
            let chunks = plan.cycles().div_ceil(BLOCK_ENTRIES);
            let ckpt_u32 = 4 * plan.checkpoint_entries();
            let top_shift = if bits > 20 {
                20
            } else if bits > 10 {
                10
            } else {
                0
            };
            let top_buckets = if top_shift == 0 {
                1
            } else {
                1usize << (bits - top_shift)
            };
            // Pass 1 histograms + counts/stores + bucket bases + optional tail bounds.
            let pass1_u32 = 2 * (chunks + 1) + top_buckets * chunks + 3 * (top_buckets + 1);
            assert!(pass1_u32 <= ckpt_u32);
            if bits > 20 {
                let max_m = chunks + top_buckets;
                let groups = top_buckets * 1024;
                let pass2_u32 = 1024 * max_m + groups + 2 * (groups + 1);
                assert!(pass2_u32 <= ckpt_u32);
                let plan_u64 = chunks + 2 * (top_buckets + 1);
                assert!(plan_u64 <= 3 * plan.blocks());
            }
        }
    }
    Ok(())
}

// keep: (a) every width in 2..=30 covers each address bit once with kernel-accepted modes
#[test]
fn address_round_plan_covers_all_supported_widths() -> Result<(), ScheduleError> {
    for unsupported in [0, 1, 31, 32] {
        assert!(device_round(0, unsupported, 12, false, true).is_none());
    }
    for bits in 2..=30 {
        let mut shape = Shape::new(12, 1, Vec::new());
        let layout = AddressLayout::declare(&mut shape, 12, bits, 0..=0)?;
        assert_eq!(layout.plan.groups(), 1 << bits.saturating_sub(10));
        for occupied in [false, true] {
            for can_pack4 in [false, true] {
                let mut round = 0;
                while round < bits {
                    let Some(DeviceRound::Scan {
                        phase_start,
                        phase_width,
                        bit,
                        pack_bits,
                        recent,
                        mode,
                    }) = device_round(round, bits, 12, occupied, can_pack4)
                    else {
                        return Err(table_shape());
                    };
                    assert_eq!(phase_start + bit, round);
                    assert!((1..=4).contains(&pack_bits));
                    assert!(bit + pack_bits <= phase_width);
                    assert_eq!(mode & 7, (pack_bits - 1) as u32);
                    assert_eq!(mode & 8 != 0, occupied);
                    if pack_bits == 1 {
                        assert_eq!(bits % 10, 1);
                        assert_eq!((phase_start, phase_width, bit, recent), (bits - 1, 1, 0, 0));
                    } else {
                        assert!(phase_width >= 2);
                    }
                    for offset in 1..pack_bits {
                        let Some(DeviceRound::Cached { mode }) =
                            device_round(round + offset, bits, 12, occupied, can_pack4)
                        else {
                            return Err(table_shape());
                        };
                        assert!((4..=6).contains(&(mode & 7)));
                        assert_eq!(mode & 8 != 0, occupied);
                    }
                    round += pack_bits;
                }
                assert_eq!(round, bits);
                assert!(device_round(bits, bits, 12, occupied, can_pack4).is_none());
            }
        }
    }
    Ok(())
}
