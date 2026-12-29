mod image;

use std::ops::RangeInclusive;

use binary_jolt_arith::{BitLinearMap, BytecodeRow, LOG_T_MAX, ROW_WORDS, SHEET_COLUMNS};
use binary_jolt_kernels::router::cycle::{CycleColumnStorage, SparseCycleColumn};
use binary_jolt_prover::stages::hosted::device::{
    CycleColumnSpec, CycleProjectionSpec, CycleTermsSpec, DeviceCompletion, DeviceMemberTerminal,
    NativeCyclesSpec,
};
use binary_jolt_transcript::schedule::Failure;
use binary_jolt_verifier::bitz::bridge::claims::{SourceId, SourceShape};
use binary_jolt_verifier::bitz::bridge::reads::Read;
use jolt_field::{Zero, F128};

use self::image::{Builder, Image, EMBED, LIFT};
use super::bridge::ProjectedCycleWeights;
use super::{RouterCyclesResident, MAX_WORDS};
use crate::device::ffi::{Handle, Status, SUCCESS};
use crate::device::schedule::outer::equality;
use crate::device::schedule::{ProducerStep, ScheduleError};
use crate::device::{
    whir, DeviceTable, ExpandedTrace, ProofContext, Shape, StaticInput, StreamInputs, TableId,
};

const THREADS: usize = 128;
const ROUND_BLOCKS: usize = 4096;
const END_BLOCKS: usize = 128;
const DECODED_ROUNDS: usize = 5;
// Only M, GF and carryless register a cached coverage endpoint.
const MAX_COVERAGE: usize = 3;

#[derive(Clone, Copy, Debug)]
pub struct HostedCyclesCapacity {
    pub columns: usize,
    pub input_fields: usize,
    pub wire_fields: usize,
    pub resident_wire_fields: usize,
}

impl HostedCyclesCapacity {
    /// Declares a hosted cycle slot backed solely by a resident device producer
    /// (zero generic `HostedCyclesLayout` tables) with `wire_fields` terminal outputs.
    pub fn resident(wire_fields: usize) -> Self {
        Self {
            columns: 0,
            input_fields: 0,
            wire_fields: 0,
            resident_wire_fields: wire_fields,
        }
    }

    /// Declares a joined slot whose host-backed portion requires `native` and
    /// whose resident device portion emits `resident_wire_fields` terminal outputs.
    pub fn joined(native: Self, resident_wire_fields: usize) -> Self {
        Self {
            columns: native.columns,
            input_fields: native.input_fields,
            wire_fields: native.wire_fields,
            resident_wire_fields,
        }
    }

    /// Total wire fields emitted by this slot (host-backed plus resident).
    pub fn total_wire_fields(self) -> usize {
        self.wire_fields.saturating_add(self.resident_wire_fields)
    }

    /// Whether this slot is backed solely by a resident producer and needs no
    /// generic `HostedCyclesLayout` tables.
    pub fn is_resident_only(self) -> bool {
        self.columns == 0 && self.input_fields == 0 && self.wire_fields == 0
    }

    /// Packed bucket index fields needed for `count` sparse cycle entries over `cycles`.
    pub fn bucket_fields(cycles: usize, count: usize) -> usize {
        image::bucket_fields(cycles, count)
    }

    /// Measures the arena requirements of a registered cycle member.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn from_member(
        member: NativeCyclesSpec<'_>,
        terms: CycleTermsSpec<'_>,
        log_t: usize,
        bytecode: &[BytecodeRow],
    ) -> Result<Self, ScheduleError> {
        let program = HostedCyclesProgram::compile_with_projected(
            member, terms, log_t, bytecode, None, None,
        )?;
        Ok(Self {
            columns: program.geometry.columns,
            input_fields: program.image.len(),
            wire_fields: program.wire_fields(),
            resident_wire_fields: 0,
        })
    }
}

#[derive(Debug)]
pub(crate) struct HostedCyclesLayout {
    capacity: HostedCyclesCapacity,
    log_t: usize,
    input: TableId<F128>,
    fetched: TableId<F128>,
    banks: [TableId<F128>; 2],
    work: TableId<F128>,
    cache: TableId<F128>,
    eq: TableId<F128>,
}

/// A compiled member. Its image borrows the member's host data until
/// [`HostedCyclesLayout::prepare`] uploads it.
#[derive(Debug)]
pub struct HostedCyclesProgram<'a> {
    image: Image<'a>,
    bytecode: &'a [BytecodeRow],
    geometry: Geometry,
}

#[derive(Clone, Copy, Debug)]
struct Geometry {
    log_t: usize,
    columns: usize,
    before_last: usize,
    wire_fields: usize,
    coverage: usize,
    words: usize,
    sheets: usize,
    relation: Relation,
    wire_completion: bool,
    straddle_load: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
enum Relation {
    Link = 0,
    Straddle = 1,
    PortLink = 2,
    #[cfg(test)]
    Carryless = 3,
    Projected = 4,
}

fn shape_error() -> ScheduleError {
    ScheduleError::at(0, Failure::TableShape)
}

fn unsupported(op: &'static str) -> ScheduleError {
    ScheduleError::Unsupported { op_index: 0, op }
}

fn packed(lo: u64, hi: u64) -> F128 {
    F128::from_raw(u128::from(lo) | (u128::from(hi) << 64))
}

fn weight_is_empty(weight: &SparseCycleColumn) -> bool {
    match weight.storage() {
        CycleColumnStorage::Sparse(support) => {
            support.segments().all(|(indices, _)| indices.is_empty())
        }
        CycleColumnStorage::Dense(values) => values.iter().all(F128::is_zero),
    }
}

pub(crate) type CycleProjections<'a> = (
    &'a [Option<CycleProjectionSpec<'a>>],
    &'a [(usize, &'a SparseCycleColumn)],
);

impl<'a> HostedCyclesProgram<'a> {
    pub(crate) fn compile_with_projected(
        member: NativeCyclesSpec<'a>,
        terms: CycleTermsSpec<'a>,
        log_t: usize,
        bytecode: &'a [BytecodeRow],
        projected: Option<&ProjectedCycleWeights>,
        projections: Option<CycleProjections<'a>>,
    ) -> Result<Self, ScheduleError> {
        let _span = tracing::info_span!("cuda.router.cycles.hosted.prepare").entered();
        if terms.group_key != member.group_key
            || terms.columns.len() != terms.weights.len()
            || !(1..=LOG_T_MAX as usize).contains(&log_t)
            || terms.r_bit.len() != 6
        {
            return Err(shape_error());
        }
        let compact = match projections {
            Some((regs, unprojected)) => {
                if regs.len() != 1 + member.joined.len() {
                    return Err(shape_error());
                }
                regs.iter()
                    .any(Option::is_some)
                    .then_some((regs, unprojected))
            }
            None => None,
        };
        let weights: [F128; 64] = equality(terms.r_bit)
            .try_into()
            .map_err(|_| shape_error())?;
        let lift = BitLinearMap::new(&weights).tables().as_flattened().to_vec();
        let mut image = Builder::new(1 << log_t, lift, bytecode.len());
        let mut read_projections = Vec::with_capacity(terms.read_columns.len());
        for column in terms.read_columns {
            let flags = if column.read == Read::Inc {
                LIFT
            } else {
                EMBED
            };
            read_projections.push(image.projection(column.values.device_view(), flags)?);
        }
        let reads = terms
            .read_order
            .iter()
            .map(|&i| read_projections.get(i).copied().ok_or_else(shape_error))
            .collect::<Result<Vec<_>, _>>()?;

        if let Some(compact) = compact {
            let sources: Vec<_> = terms
                .columns
                .iter()
                .map(|column| (column.source, column.values.device_view()))
                .collect();
            let program = Self::compile_compact(
                image,
                member,
                terms.r_bit,
                sources,
                &reads,
                compact,
                bytecode,
            )?;
            if read_projections.iter().any(Option::is_none) {
                return Err(unsupported("a dense hosted cycle projection"));
            }
            return Ok(program);
        }

        if let Some(projected) = projected {
            let has_combined = terms
                .columns
                .iter()
                .any(|source| projected.combined_addr(source.source).is_some());
            let has_unscaled =
                (0..member.first.pushed_reads.len()).any(|i| projected.unscaled_addr(i).is_some());
            if has_combined || has_unscaled {
                return Err(shape_error());
            }
        }
        let mut projections = Vec::with_capacity(terms.columns.len() * 2);
        for (source, weight) in terms.columns.iter().zip(terms.weights) {
            let flags = match source.source.shape() {
                SourceShape::Word => LIFT,
                SourceShape::Scalar if source.source == SourceId::GlobalTag => 0,
                SourceShape::Scalar => EMBED,
            };
            projections.push(image.projection(source.values.device_view(), flags)?);
            projections.push(Some(image.weights(weight)?));
        }
        let columns = terms.columns.len() + terms.extra_weights.len();
        for (slot, weight) in terms.extra_weights {
            if *slot >= terms.columns.len() {
                return Err(shape_error());
            }
            projections.push(projections[2 * slot]);
            projections.push(Some(image.weights(weight)?));
        }
        let mut endpoints = Vec::new();
        let mut cached = Vec::new();
        let mut start = 0;
        let mut before_last = 0;
        let groups = std::iter::once(&member.first).chain(member.joined.iter().map(|(_, g)| g));
        let ends = member
            .joined
            .iter()
            .map(|(end, _)| *end)
            .chain([reads.len()]);
        for (group, end) in groups.zip(ends) {
            let slice = reads.get(start..end).ok_or_else(shape_error)?;
            before_last = endpoints.len();
            cached.extend(image.endpoints(group, slice, &mut endpoints, columns)?);
            start = end;
        }
        Self::finish_program(
            image,
            bytecode,
            projections,
            endpoints,
            cached,
            &read_projections,
            (log_t, columns, before_last, Relation::Link),
        )
    }

    fn compile_compact(
        mut image: Builder<'a>,
        member: NativeCyclesSpec<'a>,
        r_bit: &[F128],
        sources: Vec<(SourceId, CycleColumnSpec<'a>)>,
        reads: &[Option<F128>],
        (regs, unprojected): CycleProjections<'a>,
        bytecode: &'a [BytecodeRow],
    ) -> Result<Self, ScheduleError> {
        let log_t = image.cycles.trailing_zeros() as usize;
        let columns = sources.len();
        let source_ids: Vec<SourceId> = sources.iter().map(|(id, _)| *id).collect();
        let empty_source: Vec<bool> = sources
            .iter()
            .map(|(_, view)| matches!(view, CycleColumnSpec::Sparse { entries: [], .. }))
            .collect();
        let mut col_has_projected = vec![false; columns];
        let groups = std::iter::once(&member.first).chain(member.joined.iter().map(|(_, g)| g));
        // Compile all gather tables before pushing sparse sources or cycle maps so
        // every 26-bit folded/split-eq offset stays below `OFFSET26_LIMIT`.
        let mut precompiled = Vec::with_capacity(regs.len());
        for (group, reg_proj) in groups.clone().zip(regs.iter()) {
            let Some(spec) = reg_proj else {
                precompiled.push(None);
                continue;
            };
            if spec.gathers.len() != spec.alphas.len()
                || spec.gathers.len() != group.pushed_reads.len()
            {
                return Err(shape_error());
            }
            let live = spec.record_cycles.len();
            let mut compiled_gathers = Vec::with_capacity(spec.gathers.len());
            for (gather, &alpha) in spec.gathers.iter().zip(spec.alphas) {
                let col_idx = source_ids
                    .iter()
                    .position(|&id| id == gather.source)
                    .ok_or_else(shape_error)?;
                let active_col = (!alpha.is_zero() && !empty_source[col_idx]).then_some(col_idx);
                let compiled =
                    image.compile_projected_gather(gather, alpha, r_bit, live, active_col)?;
                if let Some(col) = active_col.filter(|_| compiled.contributes()) {
                    col_has_projected[col] = true;
                }
                compiled_gathers.push(compiled);
            }
            precompiled.push(Some((spec.record_cycles, compiled_gathers)));
        }
        let mut source_descs = Vec::with_capacity(columns);
        for (source_id, view) in sources {
            let flags = match source_id.shape() {
                SourceShape::Word => LIFT,
                SourceShape::Scalar if source_id == SourceId::GlobalTag => 0,
                SourceShape::Scalar => EMBED,
            };
            source_descs.push(image.projection(view, flags)?);
        }
        let mut endpoints = Vec::new();
        let mut cached = Vec::new();
        let mut start = 0;
        let mut before_last = 0;
        let ends = member
            .joined
            .iter()
            .map(|(end, _)| *end)
            .chain([reads.len()]);
        for ((group, end), compiled_reg) in groups.zip(ends).zip(precompiled) {
            let slice = reads.get(start..end).ok_or_else(shape_error)?;
            before_last = endpoints.len();
            if let Some((record_cycles, compiled_gathers)) = compiled_reg {
                let cycles_off =
                    image.pushed_cycles(record_cycles, vec![(0, record_cycles.len())])?;
                for compiled in compiled_gathers {
                    endpoints.push(Some(image.finish_projected_gather(compiled, cycles_off)?));
                }
                endpoints.extend_from_slice(slice);
                for &slot in group.scalar_slots {
                    endpoints.push(Some(image::source_endpoint(slot, columns)?));
                }
                for coverage in group.coverage {
                    endpoints.push(Some(image.pushed(coverage)?));
                }
                if let Some(cycles) = group.cached_coverage_cycles {
                    cached.push(image.unit_weights(cycles)?);
                }
            } else {
                cached.extend(image.endpoints(group, slice, &mut endpoints, columns)?);
            }
            start = end;
        }
        let mut col_sparse: Vec<Vec<&SparseCycleColumn>> = vec![Vec::new(); columns];
        for &(slot, weight) in unprojected {
            if slot >= columns {
                return Err(shape_error());
            }
            if !weight_is_empty(weight) {
                col_sparse[slot].push(weight);
            }
        }
        let mut projections = Vec::with_capacity(columns * 2);
        let mut any_projected_weight = false;
        for ((src_desc, &has_proj), sparse_weights) in source_descs
            .into_iter()
            .zip(&col_has_projected)
            .zip(&col_sparse)
        {
            projections.push(src_desc);
            let weight_desc = if !has_proj && sparse_weights.is_empty() {
                image::zero_descriptor()
            } else if !has_proj && sparse_weights.len() == 1 {
                image.weights(sparse_weights[0])?
            } else {
                let mut sparse_descs = Vec::with_capacity(sparse_weights.len());
                for &weight in sparse_weights {
                    sparse_descs.push(image.weights(weight)?);
                }
                any_projected_weight = true;
                image.projected_weight(sparse_descs)?
            };
            projections.push(Some(weight_desc));
        }
        let relation = if any_projected_weight {
            Relation::Projected
        } else {
            Relation::Link
        };
        Self::finish_program(
            image,
            bytecode,
            projections,
            endpoints,
            cached,
            &[],
            (log_t, columns, before_last, relation),
        )
    }

    fn finish_program(
        image: Builder<'a>,
        bytecode: &'a [BytecodeRow],
        projections: Vec<Option<F128>>,
        mut endpoints: Vec<Option<F128>>,
        cached: Vec<F128>,
        read_projections: &[Option<F128>],
        (log_t, columns, before_last, relation): (usize, usize, usize, Relation),
    ) -> Result<Self, ScheduleError> {
        let wire_fields = endpoints.len();
        let coverage = cached.len();
        if coverage > MAX_COVERAGE {
            return Err(shape_error());
        }
        endpoints.extend(cached.into_iter().map(Some));
        if wire_fields == 0 || endpoints.len() > usize::from(u16::MAX) {
            return Err(shape_error());
        }
        if projections
            .iter()
            .chain(read_projections)
            .any(Option::is_none)
        {
            return Err(unsupported("a dense hosted cycle projection"));
        }
        let geometry = Geometry {
            log_t,
            columns,
            before_last,
            wire_fields,
            coverage,
            words: image.words,
            sheets: image.sheets,
            relation,
            wire_completion: false,
            straddle_load: false,
        };
        let image = image.finish(
            projections.into_iter().flatten().collect(),
            endpoints.into_iter().flatten().collect(),
            wire_fields,
        );
        Ok(Self {
            image,
            bytecode,
            geometry,
        })
    }

    pub fn wire_fields(&self) -> usize {
        self.geometry.wire_fields
    }

    pub fn before_last(&self) -> usize {
        self.geometry.before_last
    }
}

impl Geometry {
    fn projections(&self) -> usize {
        self.columns * 2
    }

    fn cache_fields(&self) -> usize {
        1 + self.coverage
    }
}

impl HostedCyclesLayout {
    pub(crate) fn declare(
        shape: &mut Shape,
        log_t: usize,
        live: RangeInclusive<u32>,
        capacity: HostedCyclesCapacity,
        bytecode_rows: usize,
    ) -> Result<Self, ScheduleError> {
        if !(1..=LOG_T_MAX as usize).contains(&log_t) {
            return Err(shape_error());
        }
        shape.declaring(|shape| {
            let fetched =
                shape.static_input(StaticInput::Fetched, bytecode_rows.max(1), live.clone())?;
            let mut table = |len| shape.table::<F128>(len, live.clone());
            let input = table(capacity.input_fields.max(1))?;
            let [a, b] = bank_fields(log_t);
            let bank_len = |stride: usize| {
                stride
                    .checked_mul(capacity.columns)
                    .and_then(|n| n.checked_mul(2))
                    .ok_or_else(shape_error)
            };
            let banks = [table(bank_len(a)?.max(1))?, table(bank_len(b)?.max(1))?];
            let work = table(work_fields(capacity.wire_fields)?)?;
            let cache = table(1 + MAX_COVERAGE)?;
            let eq = table(equality_fields(log_t))?;
            Ok(Self {
                capacity,
                log_t,
                input,
                fetched,
                banks,
                work,
                cache,
                eq,
            })
        })
    }

    pub(crate) fn accepts(&self, program: &HostedCyclesProgram<'_>) -> bool {
        let geometry = &program.geometry;
        // Internal-consistency check against the arena reservation bounded by `fits(&shape)`.
        self.log_t == geometry.log_t
            && self.capacity.columns >= geometry.columns
            && self.capacity.input_fields >= program.image.len()
            && self.capacity.wire_fields >= geometry.wire_fields
    }

    /// Reserves the run's tables and streams the image through the pinned
    /// upload slots, after which nothing borrows the member's host data.
    pub(crate) fn prepare(
        &self,
        ctx: &ProofContext,
        program: &HostedCyclesProgram<'_>,
        stream: Option<&StreamInputs>,
    ) -> Result<HostedCycles, ScheduleError> {
        let _span = tracing::info_span!("cuda.router_cycles.hosted_upload").entered();
        if !self.accepts(program) {
            return Err(shape_error());
        }
        let HostedCyclesProgram {
            image,
            bytecode,
            geometry,
        } = program;
        let fetched = if let Some(cache) = stream {
            cache.fetched(ctx, self.fetched, bytecode, image::fetched)?
        } else {
            let table = ctx.reserve(self.fetched, bytecode.len())?;
            ctx.stage_with(&table, bytecode.len(), |first, fields| {
                for (field, row) in fields.iter_mut().zip(&bytecode[first..]) {
                    *field = image::fetched(row);
                }
                Ok::<_, ScheduleError>(())
            })?;
            table
        };
        let bank = |id, stride: usize| ctx.reserve(id, (geometry.projections() * stride).max(1));
        let input = ctx.reserve(self.input, image.len())?;
        ctx.stage_with(&input, image.len(), |first, fields: &mut [F128]| {
            image.fill(first, fields)
        })?;
        let [a, b] = bank_fields(self.log_t);
        let banks = [bank(self.banks[0], a)?, bank(self.banks[1], b)?];
        let work = ctx.reserve(self.work, work_fields(geometry.wire_fields)?)?;
        let cache = ctx.reserve(self.cache, geometry.cache_fields())?;
        let eq = ctx.reserve(self.eq, equality_fields(self.log_t))?;
        Ok(HostedCycles {
            geometry: *geometry,
            input,
            fetched,
            banks,
            work,
            cache,
            eq,
        })
    }
}

fn work_fields(wire: usize) -> Result<usize, ScheduleError> {
    wire.checked_add(MAX_COVERAGE)
        .and_then(|fields| fields.checked_mul(END_BLOCKS + 1))
        .map(|fields| fields.max(ROUND_BLOCKS * 3))
        .ok_or_else(shape_error)
}

fn equality_fields(log_t: usize) -> usize {
    (1 << (log_t / 2)) + (1 << log_t.div_ceil(2))
}

fn bank_fields(log_t: usize) -> [usize; 2] {
    let first = DECODED_ROUNDS.min(log_t - 1);
    let pairs = 1 << (log_t - first);
    [pairs, (pairs / 2).max(2)]
}

pub(crate) struct HostedCycles {
    geometry: Geometry,
    input: DeviceTable<F128>,
    fetched: DeviceTable<F128>,
    banks: [DeviceTable<F128>; 2],
    work: DeviceTable<F128>,
    cache: DeviceTable<F128>,
    eq: DeviceTable<F128>,
}

#[repr(C)]
struct TraceArgs {
    words: [u64; MAX_WORDS],
    index: u64,
    rows: u64,
    cycles: u64,
    prefix: u64,
    fetched: u64,
}

#[repr(C)]
struct RoundArgs {
    trace: TraceArgs,
    input: u64,
    work: u64,
    read: u64,
    write: u64,
    read_stride: u64,
    write_stride: u64,
    out: u64,
    coefficient: u64,
    draws: [u64; DECODED_ROUNDS],
    pairs: u64,
    columns: u32,
    decoded: u32,
    bound: u32,
    blocks: u32,
    degree: u32,
    relation: Relation,
}

#[repr(C)]
struct EndpointArgs {
    trace: TraceArgs,
    input: u64,
    work: u64,
    cache: u64,
    equality: u64,
    bank: u64,
    stride: u64,
    draws: [u64; LOG_T_MAX as usize],
    log_t: u32,
    wire_fields: u32,
    cached: u32,
    relation: Relation,
}

#[repr(C)]
struct CopyArgs {
    work: u64,
    out: u64,
    count: u32,
    first: u32,
    offset: u32,
    total: u32,
}

const _: () = {
    assert!(ROW_WORDS == 4 && SHEET_COLUMNS == 256);
    assert!(size_of::<RoundArgs>() == size_of::<TraceArgs>() + (9 + DECODED_ROUNDS) * 8 + 6 * 4);
    assert!(
        size_of::<EndpointArgs>() == size_of::<TraceArgs>() + (6 + LOG_T_MAX as usize) * 8 + 4 * 4
    );
    assert!(size_of::<CopyArgs>() == 2 * 8 + 4 * 4);
};

impl HostedCycles {
    pub fn wire_fields(&self) -> usize {
        self.geometry.wire_fields
    }

    pub(crate) fn is_straddle_load(&self) -> bool {
        self.geometry.straddle_load
    }

    pub(crate) fn inputs(&self) -> impl Iterator<Item = &DeviceTable<F128>> {
        [
            &self.input,
            &self.fetched,
            &self.banks[0],
            &self.banks[1],
            &self.work,
            &self.cache,
            &self.eq,
        ]
        .into_iter()
    }

    fn trace(&self, resident: RouterCyclesResident) -> Result<TraceArgs, Failure> {
        if resident.cycles != 1 << self.geometry.log_t
            || !resident.prefix.is_power_of_two()
            || resident.prefix > resident.cycles
            || self.geometry.words > resident.word_count
            || self.geometry.sheets > resident.sheets
            || resident
                .words
                .get(..self.geometry.words)
                .is_none_or(|words| words.contains(&0))
            || (self.geometry.sheets != 0 && resident.rows == 0)
        {
            return Err(Failure::TableShape);
        }
        Ok(TraceArgs {
            words: resident.words,
            index: resident.index,
            rows: resident.rows,
            cycles: resident.cycles as u64,
            prefix: resident.prefix as u64,
            fetched: self.fetched.device().addr() as u64,
        })
    }

    /// Evaluates this member's initial sumcheck claim `z_link = q(0) + q(1)`
    /// directly on the device from `trace` (zero host witness materialization).
    /// In characteristic two, `rc_hosted_round_finish` stores
    /// `[q(0), q(0) + q(1) + leading, leading]` in `self.work[0..3]`, so
    /// `z_link = work[1] + work[2]`.
    pub(crate) fn compute_input_claim(
        &self,
        ctx: &ProofContext,
        trace: &ExpandedTrace,
    ) -> Result<F128, ScheduleError> {
        let log_t = self.geometry.log_t;
        let cycles = 1_usize << log_t;
        if trace.words().len() < self.geometry.words || trace.index().len() < cycles {
            return Err(shape_error());
        }
        let mut words = [0_u64; MAX_WORDS];
        for (slot, table) in words.iter_mut().zip(trace.words()) {
            *slot = table.device().addr() as u64;
        }
        let rows = if self.geometry.sheets != 0 {
            let committed = trace.rows().ok_or_else(shape_error)?;
            let offset = whir::rows_offset(&ctx.device().plan, committed.claim.rows())
                .ok_or_else(shape_error)?;
            (ctx.device().arena.addr() as u64)
                .checked_add(offset)
                .ok_or_else(shape_error)?
        } else {
            0
        };
        let trace_args = TraceArgs {
            words,
            index: trace.index().device().addr() as u64,
            rows,
            cycles: cycles as u64,
            prefix: cycles as u64,
            fetched: self.fetched.device().addr() as u64,
        };
        ctx.zero_table(&self.cache)?;
        let pairs = cycles >> 1;
        let blocks = pairs.div_ceil(THREADS).min(ROUND_BLOCKS);
        let args = RoundArgs {
            trace: trace_args,
            input: self.input.device().addr() as u64,
            work: self.work.device().addr() as u64,
            read: 0,
            write: 0,
            read_stride: 0,
            write_stride: 0,
            // `coefficient` reads zero from `self.cache[0]`, so targeting `self.work[0..3]`
            // keeps `out[0..3]` strictly in-bounds and leaves `work[0..3]` unchanged.
            out: self.work.device().addr() as u64,
            coefficient: self.cache.device().addr() as u64,
            draws: [0; DECODED_ROUNDS],
            pairs: pairs as u64,
            columns: self.geometry.columns as u32,
            decoded: 1,
            bound: 0,
            blocks: blocks as u32,
            degree: 2,
            relation: self.geometry.relation,
        };
        let ordered_words: Vec<_> = trace
            .words()
            .iter()
            .map(DeviceTable::ordered_fields)
            .collect();
        let ordered_index = trace.index().ordered_fields();
        let tables = ordered_words
            .iter()
            .chain(std::iter::once(&ordered_index))
            .chain([&self.input, &self.fetched, &self.work, &self.cache]);
        ctx.launch("bjg_router_cycles_hosted_claim", tables, |stream| {
            #[cfg(feature = "cuda")]
            crate::device::telemetry::called("bjg_router_cycles_hosted_round");
            // SAFETY: every table is leased in `ctx` and `bound == 0` reads no draw pointers.
            unsafe { raw::round(&raw const args, stream) }
        })?;
        let head = DeviceTable::<F128>::new(ctx.clone(), self.work.lease.clone(), 3);
        let sums = head.to_host()?;
        Ok(sums[1] + sums[2])
    }

    pub(crate) fn enqueue_round(
        &self,
        step: &ProducerStep<'_>,
        resident: RouterCyclesResident,
        round: usize,
        first_round_draw: usize,
        coefficient_draw: usize,
        degree: u8,
    ) -> Result<Status, Failure> {
        let relation = self.geometry.relation;
        if round >= self.geometry.log_t || degree < 2 {
            return Err(Failure::TableShape);
        }
        let first = DECODED_ROUNDS.min(self.geometry.log_t - 1);
        let decoded = round <= first;
        let bank = |round: usize| {
            let i = (round - first) % 2;
            let addr = step.input(&self.banks[i])?.addr() as u64;
            Ok::<_, Failure>((addr, bank_fields(self.geometry.log_t)[i] as u64))
        };
        let (read, read_stride) = if decoded {
            if relation == Relation::Projected && first > 0 && round == first - 1 {
                let addr = step.input(&self.banks[0])?.addr() as u64;
                (addr, (2 * bank_fields(self.geometry.log_t)[0]) as u64)
            } else {
                (0, 0)
            }
        } else {
            bank(round - 1)?
        };
        let (write, write_stride) = if round < first { (0, 0) } else { bank(round)? };
        let pairs = (1_usize << self.geometry.log_t) >> (round + 1);
        let blocks = pairs.div_ceil(THREADS).min(ROUND_BLOCKS);
        let bound = if decoded { round } else { 1 };
        let mut draws = [0; DECODED_ROUNDS];
        let first_bind = if decoded {
            first_round_draw
        } else {
            first_round_draw + round - 1
        };
        for (i, slot) in draws.iter_mut().take(bound).enumerate() {
            *slot = draw(step, first_bind + i)?;
        }
        let (out, stream) = step.destination();
        let args = RoundArgs {
            trace: self.trace(resident)?,
            input: step.input(&self.input)?.addr() as u64,
            work: step.input(&self.work)?.addr() as u64,
            read,
            write,
            read_stride,
            write_stride,
            out: out.addr() as u64,
            coefficient: draw(step, coefficient_draw)?,
            draws,
            pairs: pairs as u64,
            columns: self.geometry.columns as u32,
            decoded: u32::from(decoded),
            bound: bound as u32,
            blocks: blocks as u32,
            degree: u32::from(degree),
            relation,
        };
        #[cfg(feature = "cuda")]
        crate::device::telemetry::called("bjg_router_cycles_hosted_round");
        // SAFETY: the producer leases every table and the step owns this round's destination.
        Ok(unsafe { raw::round(&raw const args, stream) })
    }

    pub(crate) fn enqueue_terminal(
        &self,
        step: &ProducerStep<'_>,
        resident: RouterCyclesResident,
        first_round_draw: usize,
        first: usize,
        len: usize,
        offset: usize,
    ) -> Result<Status, Failure> {
        if len == 0
            || first
                .checked_add(len)
                .is_none_or(|end| end > self.geometry.wire_fields)
        {
            return Err(Failure::TableShape);
        }
        let log_t = self.geometry.log_t;
        let (out, stream) = step.destination();
        let work = step.input(&self.work)?.addr() as u64;
        if first == 0 {
            let mut draws = [0; LOG_T_MAX as usize];
            for (i, slot) in draws.iter_mut().take(log_t).enumerate() {
                *slot = draw(step, first_round_draw + i)?;
            }
            let index = (log_t - 1 - DECODED_ROUNDS.min(log_t - 1)) % 2;
            let args = EndpointArgs {
                trace: self.trace(resident)?,
                input: step.input(&self.input)?.addr() as u64,
                work,
                cache: step.input(&self.cache)?.addr() as u64,
                equality: step.input(&self.eq)?.addr() as u64,
                bank: step.input(&self.banks[index])?.addr() as u64,
                stride: bank_fields(log_t)[index] as u64,
                draws,
                log_t: log_t as u32,
                wire_fields: self.geometry.wire_fields as u32,
                cached: (self.geometry.cache_fields() - 1) as u32,
                relation: self.geometry.relation,
            };
            #[cfg(feature = "cuda")]
            crate::device::telemetry::called("bjg_router_cycles_hosted_endpoints");
            // SAFETY: expanded rows and every listed working table remain leased for the batch.
            let status = unsafe { raw::endpoints(&raw const args, stream) };
            if status != SUCCESS {
                return Ok(status);
            }
        }
        let args = CopyArgs {
            work,
            out: out.addr() as u64,
            count: len as u32,
            first: first as u32,
            offset: offset as u32,
            total: (self.geometry.wire_fields + self.geometry.cache_fields() - 1) as u32,
        };
        #[cfg(feature = "cuda")]
        crate::device::telemetry::called("bjg_router_cycles_hosted_copy");
        // SAFETY: the prior endpoint launches filled the receipt table and the schedule owns the destination.
        Ok(unsafe { raw::copy(&raw const args, stream) })
    }

    pub(crate) fn terminal(
        &self,
        coefficient: F128,
        wire: &[F128],
    ) -> Result<DeviceMemberTerminal, ScheduleError> {
        if wire.len() != self.geometry.wire_fields {
            return Err(shape_error());
        }
        let cache = tracing::info_span!("cuda.router_cycles.hosted_d2h")
            .in_scope(|| self.cache.to_host())?;
        // The host checks the extra load `Inc` against memory before publishing
        // the non-aliased cells to `straddle::output`.
        let output_len = wire
            .len()
            .checked_sub(usize::from(self.geometry.straddle_load))
            .ok_or_else(shape_error)?;
        let completion = if self.geometry.wire_completion {
            DeviceCompletion::Wire
        } else {
            DeviceCompletion::NativeCycles {
                coverage: cache.get(1..).ok_or_else(shape_error)?.to_vec(),
            }
        };
        Ok(DeviceMemberTerminal {
            coefficient,
            final_claim: *cache.first().ok_or_else(shape_error)?,
            output_claims: wire[..output_len].to_vec(),
            completion,
        })
    }
}

fn draw(step: &ProducerStep<'_>, index: usize) -> Result<u64, Failure> {
    let scalar = step.challenge(index).ok_or(Failure::UnsetValue)?;
    let (address, _, _) = step.scalar(scalar)?;
    Ok(address.addr() as u64)
}

#[cfg(feature = "cuda")]
mod raw {
    use super::{CopyArgs, EndpointArgs, Handle, RoundArgs, Status};

    extern "C" {
        #[link_name = "bjg_router_cycles_hosted_round"]
        pub(super) fn round(args: *const RoundArgs, stream: Handle) -> Status;
        #[link_name = "bjg_router_cycles_hosted_endpoints"]
        pub(super) fn endpoints(args: *const EndpointArgs, stream: Handle) -> Status;
        #[link_name = "bjg_router_cycles_hosted_copy"]
        pub(super) fn copy(args: *const CopyArgs, stream: Handle) -> Status;
    }
}

#[cfg(not(feature = "cuda"))]
mod raw {
    use super::{CopyArgs, EndpointArgs, Handle, RoundArgs, Status};

    pub(super) unsafe fn round(_: *const RoundArgs, _: Handle) -> Status {
        crate::device::ffi::unlinked()
    }
    pub(super) unsafe fn endpoints(_: *const EndpointArgs, _: Handle) -> Status {
        crate::device::ffi::unlinked()
    }
    pub(super) unsafe fn copy(_: *const CopyArgs, _: Handle) -> Status {
        crate::device::ffi::unlinked()
    }
}
