//! Boundary-local equality points and weighted projections of compact record tiles.

use super::super::failure;
use super::GatherTables;
use binary_jolt_arith::BitLinearMap;
use binary_jolt_kernels::packed::buckets::NibbleBuckets;
use binary_jolt_verifier::bitz::bridge::claims::SourceShape;
use binary_jolt_verifier::bitz::bridge::weights::{Omega, OmegaTensor, TableBits};
use jolt_field::{Accumulator, F128Accumulator, One, Zero, F128};
use jolt_verifier::VerifierError;
use rayon::prelude::*;
#[cfg(all(test, not(target_os = "zkvm")))]
use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::convert::Infallible;
use std::ops::Range;
use std::sync::Arc;

pub(crate) mod cycle;

#[cfg(all(test, not(target_os = "zkvm")))]
thread_local! {
    pub(in crate::bitz::bridge) static TILE_SCRATCH: Cell<usize> = const { Cell::new(0) };
}

const WORK_BYTES: usize = 6 << 20;
const WORK_BYTES_PARALLEL: usize = 64 << 20;
const TILE: usize = 1 << 12;
const WORD_LEN: usize = u64::BITS as usize;
const SHORT_WORD_ROWS: usize = 48;

#[derive(Clone)]
pub(in crate::bitz::bridge) struct PrefixEq {
    low: Arc<Vec<F128>>,
    high: Arc<Vec<F128>>,
    mid: usize,
}

impl PrefixEq {
    pub(in crate::bitz::bridge) fn new(point: &[F128]) -> Result<Self, VerifierError> {
        let _ = domain(point.len())?;
        let mid = point.len().div_ceil(2);
        let (lo, hi) = point.split_at(mid);
        let (low, high) = (prefix_pyramid(lo)?, prefix_pyramid(hi)?);
        #[cfg(all(test, not(target_os = "zkvm")))]
        TILE_SCRATCH.with(|peak| peak.set(peak.get().max(low.capacity() + high.capacity())));
        Ok(Self {
            low: Arc::new(low),
            high: Arc::new(high),
            mid,
        })
    }

    #[inline]
    fn weight(&self, bits: usize, index: usize) -> F128 {
        if bits <= self.mid {
            self.low[(1usize << bits) - 1 + index]
        } else {
            let mask = (1usize << self.mid) - 1;
            self.low[mask + (index & mask)]
                * self.high[(1usize << (bits - self.mid)) - 1 + (index >> self.mid)]
        }
    }

    #[inline]
    fn for_blocks<E>(
        &self,
        bits: usize,
        range: Range<usize>,
        scale: F128,
        mut f: impl FnMut(usize, &[F128], F128) -> Result<(), E>,
    ) -> Result<(), E> {
        if bits <= self.mid {
            let start = (1usize << bits) - 1;
            return f(
                range.start,
                &self.low[start + range.start..start + range.end],
                scale,
            );
        }
        let width = 1usize << self.mid;
        let mask = width - 1;
        let lo = &self.low[mask..mask + width];
        let hi = &self.high[(1usize << (bits - self.mid)) - 1..];
        let mut pos = range.start;
        while pos < range.end {
            let offset = pos & mask;
            let count = (range.end - pos).min(width - offset);
            f(
                pos,
                &lo[offset..offset + count],
                scale * hi[pos >> self.mid],
            )?;
            pos += count;
        }
        Ok(())
    }

    #[inline]
    pub(in crate::bitz::bridge) fn try_for_each<E>(
        &self,
        bits: usize,
        range: Range<usize>,
        scale: F128,
        mut f: impl FnMut(usize, F128) -> Result<(), E>,
    ) -> Result<(), E> {
        self.for_blocks(bits, range, scale, |pos, slice, s| {
            if s == F128::one() {
                for (i, &w) in slice.iter().enumerate() {
                    f(pos + i, w)?;
                }
            } else {
                for (i, &w) in slice.iter().enumerate() {
                    f(pos + i, s * w)?;
                }
            }
            Ok(())
        })
    }

    fn range<'w>(
        &'w self,
        bits: usize,
        range: Range<usize>,
        scratch: &'w mut Vec<F128>,
    ) -> &'w [F128] {
        if bits <= self.mid {
            let start = (1usize << bits) - 1;
            return &self.low[start + range.start..start + range.end];
        }
        scratch.clear();
        let Ok(()) = self.for_blocks::<Infallible>(bits, range, F128::one(), |_, slice, s| {
            scratch.extend(slice.iter().map(|&x| x * s));
            Ok(())
        });
        scratch
    }

    fn accumulate_rank(&self, bits: usize, start: usize, coefficient: F128, output: &mut [F128]) {
        let Ok(()) = self.for_blocks::<Infallible>(
            bits,
            start..start + output.len(),
            coefficient,
            |pos, slice, s| {
                for (dst, &w) in output[pos - start..].iter_mut().zip(slice) {
                    *dst += s * w;
                }
                Ok(())
            },
        );
    }
}

#[derive(Clone)]
struct EqTables {
    families: Vec<PrefixEq>,
    points: Vec<(usize, usize)>,
}

impl EqTables {
    #[inline]
    fn weight(&self, point: usize, index: usize) -> F128 {
        let (family, bits) = self.points[point];
        self.families[family].weight(bits, index)
    }
}

pub(crate) struct EqPoints<'a> {
    points: Vec<(&'a [F128], usize)>,
    families: Vec<(&'a [F128], PrefixEq)>,
}

impl<'a> EqPoints<'a> {
    pub(crate) fn new() -> Self {
        Self {
            points: Vec::new(),
            families: Vec::new(),
        }
    }

    fn tables(&self) -> EqTables {
        EqTables {
            families: self.families.iter().map(|(_, f)| f.clone()).collect(),
            points: self.points.iter().map(|(p, f)| (*f, p.len())).collect(),
        }
    }

    pub(crate) fn intern(&mut self, point: &'a [F128]) -> Result<usize, VerifierError> {
        if let Some(id) = self.points.iter().position(|&(other, _)| other == point) {
            return Ok(id);
        }
        let _ = domain(point.len())?;
        let family = if let Some(idx) = self
            .families
            .iter()
            .position(|(base, _)| base.starts_with(point))
        {
            idx
        } else if let Some(idx) = self
            .families
            .iter()
            .position(|(base, _)| point.starts_with(base))
        {
            self.families[idx] = (point, PrefixEq::new(point)?);
            idx
        } else {
            self.families.push((point, PrefixEq::new(point)?));
            self.families.len() - 1
        };
        let id = self.points.len();
        self.points.push((point, family));
        Ok(id)
    }

    pub(crate) fn len(&self, point: usize) -> usize {
        1 << self.points[point].0.len()
    }

    #[inline]
    pub(crate) fn weight(&self, point: usize, index: usize) -> F128 {
        let (pt, fam) = self.points[point];
        self.families[fam].1.weight(pt.len(), index)
    }

    fn range<'w>(
        &'w self,
        point: usize,
        range: Range<usize>,
        scratch: &'w mut Vec<F128>,
    ) -> &'w [F128] {
        let (pt, fam) = self.points[point];
        self.families[fam].1.range(pt.len(), range, scratch)
    }

    fn accumulate_rank(&self, point: usize, start: usize, coefficient: F128, output: &mut [F128]) {
        let (pt, fam) = self.points[point];
        self.families[fam]
            .1
            .accumulate_rank(pt.len(), start, coefficient, output);
    }
}

fn domain(bits: usize) -> Result<usize, VerifierError> {
    u32::try_from(bits)
        .ok()
        .and_then(|bits| 1usize.checked_shl(bits))
        .ok_or_else(|| failure("record equality is too wide"))
}

fn prefix_pyramid(point: &[F128]) -> Result<Vec<F128>, VerifierError> {
    let total = domain(point.len())?
        .checked_mul(2)
        .ok_or_else(|| failure("record equality is too wide"))?
        - 1;
    let mut table = Vec::with_capacity(total);
    table.push(F128::one());
    for (level, &coord) in point.iter().enumerate() {
        let len = 1usize << level;
        let (start, dst) = (len - 1, table.len());
        table.resize(dst + 2 * len, F128::zero());
        for i in 0..len {
            let prev = table[start + i];
            let hi = prev * coord;
            table[dst + i] = prev + hi;
            table[dst + len + i] = hi;
        }
    }
    Ok(table)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Window {
    point: usize,
    start: usize,
    end: usize,
    low: usize,
    high_shift: usize,
}

impl Window {
    fn high_index(self, record: usize) -> usize {
        (record - self.start) >> self.high_shift
    }
}

struct Job<'a> {
    request: usize,
    source: usize,
    shape: SourceShape,
    tensor: &'a OmegaTensor,
    coefficient: F128,
    low: usize,
    /// The output slot of each low record of a word source, or the one slot of
    /// a scalar source. Word tensors of one request that read the same shared
    /// bit row share its slot, so each slot holds the coefficient-scaled sum.
    slots: Vec<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputMode {
    Factors,
    ContractScalars,
    Split,
}

struct ActiveWindow<'a> {
    window: &'a Window,
    jobs: &'a [usize],
    records: Range<usize>,
    indices: Range<usize>,
}

type WindowGroup = (Window, Vec<usize>);

#[derive(Default)]
struct WindowCursor<'a> {
    pending: &'a [WindowGroup],
    open: Vec<&'a WindowGroup>,
    #[cfg(test)]
    visits: usize,
}

impl<'a> WindowCursor<'a> {
    fn stripes(groups: &'a [WindowGroup], live: usize, stripe: usize) -> Vec<Self> {
        let mut cursors: Vec<_> = (0..live.div_ceil(stripe))
            .map(|_| Self::default())
            .collect();
        for (index, group) in groups.iter().enumerate() {
            let window = &group.0;
            if window.start >= live {
                break;
            }
            let first = window.start / stripe;
            if cursors[first].pending.is_empty() {
                cursors[first].pending = &groups[index..];
            }
            // Only windows spanning a stripe boundary need a reference in the next worker.
            let limit = window.end.min(live).div_ceil(stripe);
            for cursor in &mut cursors[first + 1..limit] {
                cursor.open.push(group);
            }
        }
        cursors
    }

    fn tile(&mut self, start: usize, end: usize, active: &mut Vec<ActiveWindow<'a>>) {
        while let Some((group, rest)) = self.pending.split_first() {
            if group.0.start >= end {
                break;
            }
            self.open.push(group);
            self.pending = rest;
            #[cfg(test)]
            {
                self.visits += 1;
            }
        }
        // Keep start order for the source loader. The projection sorts its own copy by point.
        active.clear();
        self.open.retain(|&group| {
            let (window, jobs) = group;
            #[cfg(test)]
            {
                self.visits += 1;
            }
            let first = start.max(window.start);
            let last = end.min(window.end);
            active.push(ActiveWindow {
                window,
                jobs,
                records: first..last,
                indices: window.high_index(first)..window.high_index(last - 1) + 1,
            });
            window.end > end
        });
    }
}

struct ProjectedTile<'a> {
    first: usize,
    columns: &'a [Vec<u64>],
    first_index: usize,
    equality: &'a [F128],
}

struct Output<'a> {
    mode: OutputMode,
    maps: &'a [Vec<BitLinearMap<F128>>],
    offsets: &'a [usize],
    values: &'a mut [F128],
    buckets: &'a mut [[F128; 16]; 16],
}

pub(crate) struct Request<'a> {
    pub source: usize,
    pub shape: SourceShape,
    pub omega: &'a Omega,
}

/// The columns of one record tile. A loader can fill several columns from one row.
pub(super) struct GatherTile<'a> {
    range: Range<usize>,
    words: &'a mut [Vec<u64>],
    loaded: &'a mut [usize],
}

impl GatherTile<'_> {
    pub(super) fn column(&mut self, source: usize, records: Range<usize>) -> &mut [u64] {
        self.loaded[source] = records.end;
        let column = &mut self.words[source];
        column.resize(self.range.len(), 0);
        &mut column[records.start - self.range.start..records.end - self.range.start]
    }

    pub(super) fn project<const N: usize>(
        &mut self,
        fields: &[(usize, usize)],
        records: Range<usize>,
        rows: impl Iterator<Item = [u64; N]>,
    ) {
        for &(source, _) in fields {
            let _ = self.column(source, records.clone());
        }
        let base = records.start - self.range.start;
        for (i, row) in rows.enumerate() {
            for &(source, field) in fields {
                self.words[source][base + i] = row[field];
            }
        }
    }
}

pub(crate) struct Projection<'a> {
    live: usize,
    sources: usize,
    requests: usize,
    parts: usize,
    word_entries: usize,
    scalar_entries: usize,
    points: EqPoints<'a>,
    groups: Vec<WindowGroup>,
    jobs: Vec<Job<'a>>,
    bit_rows: HashMap<(usize, usize), usize>,
}

impl<'a> Projection<'a> {
    pub(crate) fn new(live: usize, requests: &[Request<'a>]) -> Result<Self, VerifierError> {
        let _span = tracing::info_span!("bitz.bridge.prefix_intern").entered();
        let mut plan = Self::compile(live, requests, EqPoints::new())?;
        plan.groups.sort_unstable_by_key(|(window, _)| window.start);
        for (_, jobs) in &mut plan.groups {
            jobs.sort_unstable_by_key(|&id| {
                (
                    plan.jobs[id].source,
                    usize::from(plan.jobs[id].shape == SourceShape::Scalar),
                )
            });
        }
        Ok(plan)
    }

    fn compile(
        live: usize,
        requests: &[Request<'a>],
        points: EqPoints<'a>,
    ) -> Result<Self, VerifierError> {
        let mut plan = Self {
            live,
            sources: 0,
            requests: requests.len(),
            parts: 0,
            word_entries: 0,
            scalar_entries: 0,
            points,
            groups: Vec::new(),
            jobs: Vec::new(),
            bit_rows: HashMap::new(),
        };
        let mut groups = HashMap::new();
        for (index, request) in requests.iter().enumerate() {
            plan.sources = plan.sources.max(request.source + 1);
            for tensor in request.omega.table_tensors() {
                let word = request.shape == SourceShape::Word;
                if word != (tensor.bits() == TableBits::Word) {
                    return Err(failure("a compact weight does not match its source shape"));
                }
                plan.add(index, request, tensor, &mut groups)?;
            }
        }
        Ok(plan)
    }

    fn add(
        &mut self,
        index: usize,
        request: &Request<'a>,
        tensor: &'a OmegaTensor,
        groups: &mut HashMap<Window, usize>,
    ) -> Result<(), VerifierError> {
        let (start, point, low) = (tensor.start(), tensor.point(), tensor.low_records());
        let end = domain(point.len())?
            .checked_mul(low)
            .and_then(|len| start.checked_add(len))
            .ok_or_else(|| failure("a record projection window overflows"))?;
        let window = Window {
            point: self.points.intern(point)?,
            start,
            end,
            low,
            high_shift: low.ilog2() as usize,
        };
        let mut fresh = |entries: &mut usize, len| {
            *entries += len;
            self.parts += 1;
            self.parts - 1
        };
        let slots = match request.shape {
            SourceShape::Word => tensor
                .bit_tables()
                .map(
                    |row| match self.bit_rows.entry((index, row.as_ptr() as usize)) {
                        Entry::Occupied(slot) => *slot.get(),
                        Entry::Vacant(slot) => {
                            *slot.insert(fresh(&mut self.word_entries, WORD_LEN))
                        }
                    },
                )
                .collect(),
            SourceShape::Scalar => vec![fresh(&mut self.scalar_entries, low)],
        };
        let job = Job {
            request: index,
            source: request.source,
            shape: request.shape,
            tensor,
            coefficient: tensor.coefficient,
            low,
            slots,
        };
        let id = self.jobs.len();
        self.jobs.push(job);
        let group = groups.entry(window).or_insert_with(|| {
            self.groups.push((window, Vec::new()));
            self.groups.len() - 1
        });
        self.groups[*group].1.push(id);
        Ok(())
    }

    pub(crate) fn split<E: Send>(
        &self,
        load: impl Fn(Range<usize>, &mut [Vec<u64>]) -> Result<(), E> + Sync,
    ) -> Result<Vec<F128>, E> {
        // Short inputs can reuse the gather scratch. Longer ones contract
        // each tile directly into one field element per job.
        let contract = self.live >= TILE
            || (self.word_entries + self.scalar_entries) * size_of::<F128>() > WORK_BYTES / 2;
        let mode = if contract {
            OutputMode::Split
        } else {
            OutputMode::Factors
        };
        let (values, offsets) = self.run(mode, |range, words, _, _| load(range, words))?;
        let mut sums = vec![F128::zero(); self.requests];
        let mut seen = vec![false; self.parts];
        for (id, job) in self.jobs.iter().enumerate() {
            let tensor = job.tensor;
            sums[job.request] += if contract {
                values[id] * job.coefficient
            } else if job.shape == SourceShape::Word {
                // A shared slot contributes once, at its first reader.
                tensor
                    .bit_tables()
                    .zip(&job.slots)
                    .filter(|(_, &slot)| !std::mem::replace(&mut seen[slot], true))
                    .map(|(bits, &slot)| dot(bits, &values[offsets[slot]..offsets[slot + 1]]))
                    .sum()
            } else {
                let s = job.slots[0];
                dot(tensor.table(), &values[offsets[s]..offsets[s + 1]]) * job.coefficient
            };
        }
        Ok(sums)
    }

    pub(in crate::bitz::bridge) fn gather(
        &self,
        load: impl Fn(usize, Range<usize>, &mut [u64]) -> Result<(), VerifierError> + Sync,
    ) -> Result<Vec<GatherTables>, VerifierError> {
        self.gather_columns(|source, records, tile| {
            load(source, records.clone(), tile.column(source, records))
        })
    }

    pub(super) fn gather_columns(
        &self,
        load: impl Fn(usize, Range<usize>, &mut GatherTile<'_>) -> Result<(), VerifierError> + Sync,
    ) -> Result<Vec<GatherTables>, VerifierError> {
        let collapse_scalar = self.scalar_entries * size_of::<F128>() > WORK_BYTES / 2;
        let mode = if collapse_scalar {
            OutputMode::ContractScalars
        } else {
            OutputMode::Factors
        };
        let (values, offsets) = self.run(mode, |range, words, active, loaded_through| {
            loaded_through.resize(self.sources, range.start);
            loaded_through.fill(range.start);
            let mut tile = GatherTile {
                range,
                words,
                loaded: loaded_through,
            };
            // Windows are ordered by record start, so an end per source suffices
            // to skip every overlap and leave every gap unread.
            for window in active {
                for &id in window.jobs {
                    let source = self.jobs[id].source;
                    let first = window.records.start.max(tile.loaded[source]);
                    let last = window.records.end;
                    if first < last {
                        load(source, first..last, &mut tile)?;
                    }
                }
            }
            Ok::<(), VerifierError>(())
        })?;
        self.factors(&values, &offsets, collapse_scalar)
    }

    fn factors(
        &self,
        values: &[F128],
        offsets: &[usize],
        collapse_scalar: bool,
    ) -> Result<Vec<GatherTables>, VerifierError> {
        let mut outputs = vec![Vec::new(); self.requests];
        let mut seen = vec![false; self.parts];
        for job in &self.jobs {
            let output = &mut outputs[job.request];
            let tensor = job.tensor;
            match job.shape {
                SourceShape::Word => {
                    // A shared slot is emitted once, at its first reader.
                    for (bits, &slot) in tensor.bit_tables().zip(&job.slots) {
                        if !std::mem::replace(&mut seen[slot], true) {
                            output.push([
                                bits.to_vec(),
                                values[offsets[slot]..offsets[slot + 1]].to_vec(),
                            ]);
                        }
                    }
                }
                SourceShape::Scalar => {
                    let s = job.slots[0];
                    let sums = &values[offsets[s]..offsets[s + 1]];
                    let value = if collapse_scalar {
                        sums[0]
                    } else {
                        dot(tensor.table(), sums)
                    };
                    output.push([bit_zero(), vec![value * job.coefficient; WORD_LEN]]);
                }
            }
        }
        Ok(outputs)
    }

    // A split needs only the contracted value. For long windows, evaluate
    // each word before the dot product instead of rebuilding 64 bit sums per tile.
    fn split_maps(&self) -> Vec<Vec<BitLinearMap<F128>>> {
        let mut remaining = WORK_BYTES / size_of::<BitLinearMap<F128>>();
        self.jobs
            .iter()
            .map(|job| {
                if job.shape != SourceShape::Word
                    || job.low > remaining
                    || job.tensor.point().len() < TILE.ilog2() as usize
                {
                    return Vec::new();
                }
                remaining -= job.low;
                job.tensor
                    .word_rows()
                    .map(|row| BitLinearMap::new(&row))
                    .collect()
            })
            .collect()
    }

    fn output_offsets(&self, mode: OutputMode) -> Vec<usize> {
        if mode == OutputMode::Split {
            return (0..=self.jobs.len()).collect();
        }
        let mut offsets = Vec::with_capacity(self.parts + 1);
        offsets.push(0);
        let mut next = 0;
        for job in &self.jobs {
            let len = match job.shape {
                SourceShape::Word => WORD_LEN,
                SourceShape::Scalar if mode == OutputMode::ContractScalars => 1,
                SourceShape::Scalar => job.low,
            };
            for &slot in &job.slots {
                if slot + 1 == offsets.len() {
                    next += len;
                    offsets.push(next);
                }
            }
        }
        offsets
    }

    fn run<E: Send>(
        &self,
        mode: OutputMode,
        load: impl Fn(Range<usize>, &mut [Vec<u64>], &[ActiveWindow<'_>], &mut Vec<usize>) -> Result<(), E>
            + Sync,
    ) -> Result<(Vec<F128>, Vec<usize>), E> {
        let _span = tracing::info_span!("bitz.bridge.prefix_run").entered();
        let contract = mode == OutputMode::Split;
        let offsets = self.output_offsets(mode);
        let total = offsets.last().copied().unwrap_or(0);
        if self.live == 0 || self.jobs.is_empty() {
            return Ok((vec![F128::zero(); total], offsets));
        }
        let tile_bound = (WORK_BYTES
            / (4 * (self.sources.max(1) * size_of::<u64>() + size_of::<F128>())))
        .max(1);
        let tile = 1 << TILE.min(tile_bound).ilog2();
        let maps = if contract {
            self.split_maps()
        } else {
            Vec::new()
        };
        let worker_bytes = total * size_of::<F128>()
            + tile * (self.sources * size_of::<u64>() + size_of::<F128>())
            + size_of::<[F128; NibbleBuckets::ELEMENTS_PER_WORD]>()
            + self.sources * (size_of::<Vec<u64>>() + size_of::<usize>())
            + self.groups.len() * (size_of::<ActiveWindow<'_>>() + size_of::<&WindowGroup>());
        let cap = (WORK_BYTES_PARALLEL / worker_bytes).max(1);
        let max_stripes = self.live.div_ceil(tile);
        let threads = rayon::current_num_threads();
        let target_stripes = if cap < threads {
            cap
        } else {
            (threads * 4).min(cap)
        }
        .min(max_stripes)
        .max(1);
        let stripe = self.live.div_ceil(target_stripes * tile) * tile;
        struct Worker<'a> {
            output: Vec<F128>,
            words: Vec<Vec<u64>>,
            loaded_through: Vec<usize>,
            weights: Vec<F128>,
            active: Vec<ActiveWindow<'a>>,
            buckets: [[F128; 16]; 16],
        }
        let values = WindowCursor::stripes(&self.groups, self.live, stripe)
            .into_par_iter()
            .enumerate()
            .try_fold(
                || Worker {
                    output: vec![F128::zero(); total],
                    words: vec![Vec::new(); self.sources],
                    loaded_through: Vec::new(),
                    weights: Vec::new(),
                    active: Vec::new(),
                    buckets: [[F128::zero(); 16]; 16],
                },
                |mut worker, (stripe_idx, mut cursor)| {
                    let start = stripe_idx * stripe;
                    let end = (start + stripe).min(self.live);
                    for start in (start..end).step_by(tile) {
                        let end = (start + tile).min(end);
                        cursor.tile(start, end, &mut worker.active);
                        load(
                            start..end,
                            &mut worker.words,
                            &worker.active,
                            &mut worker.loaded_through,
                        )?;
                        worker
                            .active
                            .sort_unstable_by_key(|a| (a.window.point, a.indices.start));
                        let mut remaining = worker.active.as_slice();
                        let mut output = Output {
                            mode,
                            maps: &maps,
                            offsets: &offsets,
                            values: &mut worker.output,
                            buckets: &mut worker.buckets,
                        };
                        while let Some(first) = remaining.first() {
                            let point = first.window.point;
                            let first_index = first.indices.start;
                            let mut high_end = first.indices.end;
                            let mut count = 1;
                            for active in &remaining[1..] {
                                if active.window.point != point
                                    || active.indices.start > high_end
                                    // Aligned windows can meet at the edge of a tile.
                                    || active.indices.start / tile != first_index / tile
                                {
                                    break;
                                }
                                high_end = high_end.max(active.indices.end);
                                count += 1;
                            }
                            let equality = self.points.range(
                                point,
                                first_index..high_end,
                                &mut worker.weights,
                            );
                            let tile = ProjectedTile {
                                first: start,
                                columns: &worker.words,
                                first_index,
                                equality,
                            };
                            let (own, tail) = remaining.split_at(count);
                            remaining = tail;
                            for active in own {
                                self.accumulate_window(active, &tile, &mut output);
                            }
                        }
                    }
                    Ok(worker)
                },
            )
            .map(|res| res.map(|worker| worker.output))
            .try_reduce_with(|mut left, right| {
                add(&mut left, &right);
                Ok(left)
            })
            .transpose()?
            .unwrap_or_else(|| vec![F128::zero(); total]);
        Ok((values, offsets))
    }

    #[cfg(test)]
    fn scratch(&self, mode: OutputMode) -> Vec<Vec<F128>> {
        self.output_offsets(mode)
            .windows(2)
            .map(|w| vec![F128::zero(); w[1] - w[0]])
            .collect()
    }

    fn accumulate_window(
        &self,
        active: &ActiveWindow<'_>,
        tile: &ProjectedTile<'_>,
        output: &mut Output<'_>,
    ) {
        let window = active.window;
        let first = active.records.start;
        let last = active.records.end;
        let relative = first - window.start;
        let low_count = window.low.min(last - first);
        let mut at = 0;
        while at < active.jobs.len() {
            let id = active.jobs[at];
            let job = &self.jobs[id];
            if job.shape == SourceShape::Scalar {
                for offset in 0..low_count {
                    let row = first + offset;
                    let low = (relative + offset) % window.low;
                    let high = window.high_index(row) - tile.first_index;
                    let words = &tile.columns[job.source][row - tile.first..last - tile.first];
                    let weights = &tile.equality[high..];
                    let value = words
                        .iter()
                        .step_by(window.low)
                        .zip(weights)
                        .filter(|(word, _)| **word & 1 != 0)
                        .map(|(_, &weight)| weight)
                        .sum::<F128>();
                    if output.mode == OutputMode::Factors {
                        output.values[output.offsets[job.slots[0]] + low] += value;
                    } else {
                        let slot = if output.mode == OutputMode::Split {
                            id
                        } else {
                            job.slots[0]
                        };
                        output.values[output.offsets[slot]] += value * job.tensor.table()[low];
                    }
                }
                at += 1;
                continue;
            }
            if output.maps.get(id).is_some_and(|maps| !maps.is_empty()) {
                let maps = &output.maps[id];
                for offset in 0..low_count {
                    let row = first + offset;
                    let low = (relative + offset) % window.low;
                    let high = window.high_index(row) - tile.first_index;
                    let words = &tile.columns[job.source][row - tile.first..last - tile.first];
                    let weights = &tile.equality[high..];
                    let map = &maps[low];
                    let mut sum = F128Accumulator::default();
                    for (&word, &weight) in words.iter().step_by(window.low).zip(weights) {
                        sum.fmadd(map.evaluate(word), weight);
                    }
                    output.values[id] += sum.reduce();
                }
                at += 1;
                continue;
            }
            // Jobs in a window group are sorted by `(source, shape)`. Share one
            // `word_sums` reduction across every word job reading this source.
            let mut end = at + 1;
            while end < active.jobs.len() {
                let next_id = active.jobs[end];
                let next = &self.jobs[next_id];
                if next.source != job.source
                    || next.shape != SourceShape::Word
                    || output
                        .maps
                        .get(next_id)
                        .is_some_and(|maps| !maps.is_empty())
                {
                    break;
                }
                end += 1;
            }
            let shared = &active.jobs[at..end];
            for offset in 0..low_count {
                let row = first + offset;
                let low = (relative + offset) % window.low;
                let high = window.high_index(row) - tile.first_index;
                let words = &tile.columns[job.source][row - tile.first..last - tile.first];
                let weights = &tile.equality[high..];
                let sums = word_sums(words, window.low, weights, output.buckets);
                for &member in shared {
                    let member_job = &self.jobs[member];
                    if output.mode == OutputMode::Split {
                        let table_at = low * WORD_LEN;
                        output.values[member] += dot(
                            &member_job.tensor.table()[table_at..table_at + WORD_LEN],
                            &sums,
                        );
                    } else {
                        let s = member_job.slots[low];
                        let dst = &mut output.values[output.offsets[s]..output.offsets[s + 1]];
                        if member_job.coefficient == F128::one() {
                            add(dst, &sums);
                        } else {
                            for (out, &value) in dst.iter_mut().zip(&sums) {
                                *out += value * member_job.coefficient;
                            }
                        }
                    }
                }
            }
            at = end;
        }
    }
}

#[inline]
pub(in crate::bitz::bridge) fn accumulate_nibble_word(
    positions: &mut [[F128; 16]; 16],
    word: u64,
    weight: F128,
) {
    if word == 0 {
        return;
    }
    for chunk in 0..4 {
        let part = ((word >> (chunk * 16)) & 0xffff) as usize;
        if part != 0 {
            let base = chunk * 4;
            positions[base][part & 15] += weight;
            positions[base + 1][(part >> 4) & 15] += weight;
            positions[base + 2][(part >> 8) & 15] += weight;
            positions[base + 3][part >> 12] += weight;
        }
    }
}

pub(in crate::bitz::bridge) fn collapse_nibble_word(
    positions: &[[F128; 16]; 16],
) -> [F128; WORD_LEN] {
    let mut sums = [F128::zero(); WORD_LEN];
    for (output, position) in sums
        .as_chunks_mut::<{ NibbleBuckets::BITS_PER_POSITION }>()
        .0
        .iter_mut()
        .zip(positions)
    {
        output.copy_from_slice(&NibbleBuckets::position_bits(position));
    }
    sums
}

fn sum_words<'a>(
    pairs: impl Iterator<Item = (&'a u64, &'a F128)>,
    count: usize,
    scratch: &mut [[F128; 16]; 16],
) -> [F128; WORD_LEN] {
    if count < SHORT_WORD_ROWS {
        let mut sums = [F128::zero(); WORD_LEN];
        for (&word, &weight) in pairs {
            let mut word = word;
            while word != 0 {
                sums[word.trailing_zeros() as usize] += weight;
                word &= word - 1;
            }
        }
        return sums;
    }
    scratch.fill([F128::zero(); 16]);
    for (&word, &weight) in pairs {
        accumulate_nibble_word(scratch, word, weight);
    }
    collapse_nibble_word(scratch)
}

fn word_sums(
    words: &[u64],
    stride: usize,
    weights: &[F128],
    scratch: &mut [[F128; 16]; 16],
) -> [F128; WORD_LEN] {
    let count = words.len().div_ceil(stride);
    if stride == 1 {
        sum_words(words.iter().zip(weights), count, scratch)
    } else {
        sum_words(words.iter().step_by(stride).zip(weights), count, scratch)
    }
}

fn add(output: &mut [F128], partial: &[F128]) {
    for (out, &value) in output.iter_mut().zip(partial) {
        *out += value;
    }
}

pub(in crate::bitz::bridge) fn dot(left: &[F128], right: &[F128]) -> F128 {
    left.iter().zip(right).map(|(&a, &b)| a * b).sum()
}

fn bit_zero() -> Vec<F128> {
    let mut table = vec![F128::zero(); WORD_LEN];
    table[0] = F128::one();
    table
}

#[cfg(test)]
mod tests;
