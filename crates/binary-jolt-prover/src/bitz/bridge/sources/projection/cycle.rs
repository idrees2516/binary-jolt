mod order;

pub(in crate::bitz::bridge) use self::order::gather_runs;
use self::order::CycleOrder;
#[cfg(test)]
use self::order::CycleView;
use super::{EqPoints, EqTables};
use crate::bitz::bridge::failure;
use crate::bitz::bridge::sources::{Pointers, PushedRead, WeightSpan};
use binary_jolt_arith::family::dyadic_tiles::DyadicTile;
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_kernels::router::cycle::{CycleSupport, SparseCycleColumn};
use binary_jolt_verifier::bitz::bridge::claims::SourceGather;
use binary_jolt_verifier::bitz::bridge::weights::{Omega, OmegaTensor, WORD_BITS};
use jolt_field::{One, Zero, F128};
use jolt_poly::TensorEqTable;
use jolt_verifier::VerifierError;
use rayon::prelude::*;
use std::ops::Range;
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

const TILE_RECORDS: usize = 1024;
const FOLD_CACHE_BYTES: usize = 2 << 20;

fn records_per_job(records: usize) -> usize {
    records
        .div_ceil(2 * rayon::current_num_threads())
        .next_multiple_of(TILE_RECORDS)
        .max(4 * TILE_RECORDS)
}

pub(crate) struct CycleScale {
    pub(crate) source: usize,
    pub(crate) alpha: F128,
}

#[derive(Clone)]
enum Coeff {
    Rank(F128),
    Folded(Arc<Vec<F128>>),
}

impl Coeff {
    #[inline]
    fn at(&self, local: usize) -> F128 {
        match self {
            Self::Rank(c) => *c,
            Self::Folded(low) => low[local & (low.len() - 1)],
        }
    }
}

struct WindowEval<T> {
    point: usize,
    shift: usize,
    base: usize,
    terms: Vec<T>,
}

pub(crate) struct DeferredCycleWeights {
    compiled: Arc<CompiledWeights>,
    tile_ranges: Vec<Range<usize>>,
    scales: Vec<Option<CycleScale>>,
    slot_map: Vec<usize>,
    log_t: usize,
}

impl DeferredCycleWeights {
    pub(in crate::bitz::bridge) fn new(
        compiled: Arc<CompiledWeights>,
        tiles: &[DyadicTile<MOpcode>],
        scales: Vec<Option<CycleScale>>,
        sources: usize,
        log_t: usize,
    ) -> Self {
        Self {
            compiled,
            tile_ranges: CycleOrder::tile_ranges(tiles).unwrap_or_default(),
            scales,
            slot_map: (0..sources).collect(),
            log_t,
        }
    }

    pub(crate) fn remap_slots(&mut self, slots: &[usize]) {
        for slot in &mut self.slot_map {
            *slot = slots[*slot];
        }
    }

    pub(crate) fn materialize(
        self,
        cycles: &[usize],
    ) -> Result<Vec<(usize, SparseCycleColumn)>, VerifierError> {
        let supports = self.compiled.build_supports(
            cycles,
            &self.tile_ranges,
            &self.scales,
            self.slot_map.len(),
            #[cfg(test)]
            None,
        )?;
        self.slot_map
            .into_iter()
            .zip(supports)
            .map(|(slot, support)| {
                SparseCycleColumn::from_support(self.log_t, support)
                    .map(|column| (slot, column))
                    .map_err(|source| failure(source.to_string()))
            })
            .collect()
    }
}

pub(in crate::bitz::bridge) struct CompiledWeights {
    points: EqTables,
    bounds: Vec<usize>,
    seg_offsets: Vec<usize>,
    seg_windows: Vec<usize>,
    windows: Vec<WindowEval<(usize, Coeff)>>,
    supports: Vec<Vec<Range<usize>>>,
    full_live: Option<usize>,
}

#[inline]
fn segment_index(bounds: &[usize], record: usize) -> Option<usize> {
    let &last = bounds.last()?;
    if bounds.len() < 2 || record < bounds[0] || record >= last {
        return None;
    }
    if bounds.len() == 2 {
        return Some(0);
    }
    Some(bounds.partition_point(|&b| b <= record) - 1)
}

fn project_segments(
    compiled: &CompiledWeights,
    win_map: &[Option<usize>],
) -> (Vec<usize>, Vec<usize>) {
    let num_segs = compiled.bounds.len().saturating_sub(1);
    let mut seg_offsets = Vec::with_capacity(num_segs + 1);
    let mut seg_windows = Vec::new();
    seg_offsets.push(0);
    for seg in 0..num_segs {
        let s = compiled.seg_offsets[seg];
        let e = compiled.seg_offsets[seg + 1];
        for &win_idx in &compiled.seg_windows[s..e] {
            if let Some(mapped) = win_map[win_idx] {
                seg_windows.push(mapped);
            }
        }
        seg_offsets.push(seg_windows.len());
    }
    (seg_offsets, seg_windows)
}

impl CompiledWeights {
    fn materialize_gather(&self, gather: usize) -> Vec<WeightSpan> {
        let full = self.full_live.filter(|&live| live > 0).map(|live| 0..live);
        let support = match &full {
            Some(range) => std::slice::from_ref(range),
            None => &self.supports[gather],
        };
        if support.is_empty() {
            return Vec::new();
        }
        let mut win_terms: Vec<WindowEval<Coeff>> = Vec::new();
        let mut win_map = vec![None; self.windows.len()];
        for (win_idx, win) in self.windows.iter().enumerate() {
            let terms: Vec<_> = win
                .terms
                .iter()
                .filter(|(g, _)| *g == gather)
                .map(|(_, c)| c.clone())
                .collect();
            if !terms.is_empty() {
                win_map[win_idx] = Some(win_terms.len());
                win_terms.push(WindowEval {
                    point: win.point,
                    shift: win.shift,
                    base: win.base,
                    terms,
                });
            }
        }
        let (seg_offsets, seg_windows) = project_segments(self, &win_map);
        let eval = |record: usize| -> F128 {
            let Some(seg) = segment_index(&self.bounds, record) else {
                return F128::zero();
            };
            let mut sum = F128::zero();
            for &idx in &seg_windows[seg_offsets[seg]..seg_offsets[seg + 1]] {
                let win = &win_terms[idx];
                let local = record - win.base;
                let w = self.points.weight(win.point, local >> win.shift);
                for coeff in &win.terms {
                    sum += coeff.at(local) * w;
                }
            }
            sum
        };
        support
            .iter()
            .map(|range| {
                let weights = if range.len() >= 4 * TILE_RECORDS {
                    (range.start..range.end)
                        .into_par_iter()
                        .with_min_len(TILE_RECORDS)
                        .map(eval)
                        .collect()
                } else {
                    (range.start..range.end).map(eval).collect()
                };
                WeightSpan {
                    start: range.start,
                    weights,
                }
            })
            .collect()
    }
    fn build_supports(
        &self,
        cycles: &[usize],
        tile_ranges: &[Range<usize>],
        scales: &[Option<CycleScale>],
        sources: usize,
        #[cfg(test)] stats: Option<(&AtomicUsize, &AtomicUsize)>,
    ) -> Result<Vec<CycleSupport>, VerifierError> {
        let mut sourced = vec![Vec::new(); sources];
        for (gather, scale) in scales.iter().enumerate() {
            if let Some(scale) = scale.as_ref().filter(|s| !s.alpha.is_zero()) {
                sourced[scale.source].push(gather);
            }
        }
        let live = cycles.len();
        let mut dense_support = Vec::new();
        let mut dense_group = Vec::new();
        let mut groups: Vec<(Vec<Range<usize>>, Vec<usize>)> = Vec::new();
        for (source, gathers) in sourced.iter().enumerate() {
            let mut ranges = Vec::new();
            for &gather in gathers {
                ranges.extend(self.supports[gather].iter().cloned());
            }
            let support = merge_ranges(ranges);
            if support.is_empty() {
                continue;
            }
            let covered: usize = support.iter().map(Range::len).sum();
            if covered * (covered.bit_width() as usize) < live && covered * 8 < live {
                if let Some((_, group)) = groups.iter_mut().find(|(covered, _)| *covered == support)
                {
                    group.push(source);
                } else {
                    groups.push((support, vec![source]));
                }
            } else {
                dense_support.extend(support);
                dense_group.push(source);
            }
        }
        if !dense_group.is_empty() {
            groups.push((merge_ranges(dense_support), dense_group));
        }
        let mut entries = (0..sources)
            .map(|_| CycleSupport::default())
            .collect::<Vec<_>>();
        if !groups.is_empty() {
            let order = tracing::info_span!("bitz.bridge.cycle_record_order")
                .in_scope(|| CycleOrder::from_ranges(cycles, tile_ranges))?;
            let _supports = tracing::info_span!("bitz.bridge.cycle_source_supports").entered();
            for (support, group) in groups {
                let mut outputs = vec![None; sources];
                for (column, &source) in group.iter().enumerate() {
                    outputs[source] = Some(column);
                }
                let Some(scaled) = ScaledCompiled::new(self, scales, &outputs) else {
                    continue;
                };
                let view = order.view(&support)?;
                let columns = view.gather(group.len(), |record, sums| {
                    let _evaluated = scaled.accumulate(record, sums);
                    #[cfg(test)]
                    if let Some((visits, _)) = stats {
                        let _ = visits.fetch_add(_evaluated, Ordering::Relaxed);
                    }
                });
                for (source, column) in group.into_iter().zip(columns) {
                    entries[source] = column;
                }
            }
            #[cfg(test)]
            if let Some((_, touched)) = stats {
                let _ = touched.fetch_add(order.touched.load(Ordering::Relaxed), Ordering::Relaxed);
            }
        }
        Ok(entries)
    }
}

struct ScaledCompiled<'a> {
    points: &'a EqTables,
    bounds: &'a [usize],
    seg_offsets: Vec<usize>,
    seg_windows: Vec<usize>,
    windows: Vec<WindowEval<(usize, Coeff)>>,
}

impl<'a> ScaledCompiled<'a> {
    fn new(
        compiled: &'a CompiledWeights,
        scales: &[Option<CycleScale>],
        outputs: &[Option<usize>],
    ) -> Option<Self> {
        let mut windows = Vec::new();
        let mut win_map = vec![None; compiled.windows.len()];
        for (win_idx, win) in compiled.windows.iter().enumerate() {
            let mut terms: Vec<(usize, Coeff)> = Vec::new();
            for (gather, coeff) in &win.terms {
                let Some(scale) = scales[*gather].as_ref() else {
                    continue;
                };
                let Some(column) = outputs[scale.source] else {
                    continue;
                };
                if scale.alpha.is_zero() {
                    continue;
                }
                match coeff {
                    Coeff::Rank(c) => {
                        let scaled = scale.alpha * *c;
                        if scaled.is_zero() {
                            continue;
                        }
                        if let Some((_, Coeff::Rank(existing))) = terms
                            .iter_mut()
                            .find(|(col, k)| *col == column && matches!(k, Coeff::Rank(_)))
                        {
                            *existing += scaled;
                        } else {
                            terms.push((column, Coeff::Rank(scaled)));
                        }
                    }
                    Coeff::Folded(low) => {
                        if let Some((_, Coeff::Folded(existing))) =
                            terms.iter_mut().find(|(col, k)| {
                                *col == column
                                    && matches!(k, Coeff::Folded(v) if v.len() == low.len())
                            })
                        {
                            for (dst, &src) in Arc::make_mut(existing).iter_mut().zip(low.iter()) {
                                *dst += scale.alpha * src;
                            }
                        } else {
                            let scaled = low.iter().map(|&v| scale.alpha * v).collect();
                            terms.push((column, Coeff::Folded(Arc::new(scaled))));
                        }
                    }
                }
            }
            terms.retain(|(_, c)| !matches!(c, Coeff::Rank(v) if v.is_zero()));
            if !terms.is_empty() {
                win_map[win_idx] = Some(windows.len());
                windows.push(WindowEval {
                    point: win.point,
                    shift: win.shift,
                    base: win.base,
                    terms,
                });
            }
        }
        if windows.is_empty() {
            return None;
        }
        let (seg_offsets, seg_windows) = project_segments(compiled, &win_map);
        Some(Self {
            points: &compiled.points,
            bounds: &compiled.bounds,
            seg_offsets,
            seg_windows,
            windows,
        })
    }

    #[inline]
    fn accumulate(&self, record: usize, sums: &mut [F128]) -> usize {
        let Some(seg) = segment_index(self.bounds, record) else {
            return 0;
        };
        let s = self.seg_offsets[seg];
        let e = self.seg_offsets[seg + 1];
        for &idx in &self.seg_windows[s..e] {
            let win = &self.windows[idx];
            let local = record - win.base;
            let w = self.points.weight(win.point, local >> win.shift);
            for (column, coeffs) in &win.terms {
                sums[*column] += coeffs.at(local) * w;
            }
        }
        e - s
    }
}

pub(in crate::bitz::bridge::sources) struct FactoredRead {
    weights: Arc<CompiledWeights>,
    gather: usize,
    device: OnceLock<Vec<WeightSpan>>,
}

impl FactoredRead {
    fn new(weights: Arc<CompiledWeights>, gather: usize) -> Self {
        Self {
            weights,
            gather,
            device: OnceLock::new(),
        }
    }

    pub(in crate::bitz::bridge::sources) fn cached_spans(&self) -> Option<&Vec<WeightSpan>> {
        self.device.get()
    }

    // The existing device descriptor consumes explicit host slices.
    pub(in crate::bitz::bridge::sources) fn device_spans(&self) -> &[WeightSpan] {
        self.device
            .get_or_init(|| self.weights.materialize_gather(self.gather))
    }
}

struct PointUse<'a> {
    point: usize,
    shift: usize,
    windows: Vec<Window<'a>>,
}

enum Coefficients<'a> {
    /// A one-row tensor's folded value, the same on every record of its window.
    Rank(F128),
    Tensor {
        tensor: &'a OmegaTensor,
        folded: Option<Arc<Vec<F128>>>,
    },
}

struct Window<'a> {
    records: Range<usize>,
    gather: usize,
    coefficients: Coefficients<'a>,
}

struct FoldedBits<'a> {
    tensor: &'a OmegaTensor,
    unscaled: Arc<Vec<F128>>,
    scaled: Vec<(F128, Arc<Vec<F128>>)>,
}

#[derive(Default)]
struct BitFolds<'a> {
    tables: Vec<FoldedBits<'a>>,
    bytes: usize,
    /// Contractions run through `fold_and_cache`.
    #[cfg(test)]
    folds: usize,
}

impl<'a> BitFolds<'a> {
    fn position(&self, tensor: &OmegaTensor) -> Option<usize> {
        self.tables.iter().position(|entry| {
            entry.tensor.bits() == tensor.bits() && entry.tensor.table() == tensor.table()
        })
    }

    /// Contracts `tensor`'s table at `r_bit`, without its coefficient, and
    /// caches the result if it fits. Returns the values and any new slot.
    fn fold_and_cache(
        &mut self,
        tensor: &'a OmegaTensor,
        r_bit: &[F128],
    ) -> Result<(Arc<Vec<F128>>, Option<usize>), VerifierError> {
        #[cfg(test)]
        {
            self.folds += 1;
        }
        let mut unscaled = tensor.clone();
        unscaled.coefficient = F128::one();
        let values = Arc::new(unscaled.fold_bits(r_bit)?);
        let bytes = values.capacity() * size_of::<F128>();
        if bytes > FOLD_CACHE_BYTES - self.bytes {
            return Ok((values, None));
        }
        self.bytes += bytes;
        self.tables.push(FoldedBits {
            tensor,
            unscaled: Arc::clone(&values),
            scaled: Vec::new(),
        });
        Ok((values, Some(self.tables.len() - 1)))
    }

    /// The scalar of a one-row tensor. A cached row is reused; otherwise it is
    /// folded once and the scalar returned whether or not the row fits.
    fn rank(&mut self, tensor: &'a OmegaTensor, r_bit: &[F128]) -> Result<F128, VerifierError> {
        if let Some(slot) = self.position(tensor) {
            return Ok(tensor.coefficient * self.tables[slot].unscaled[0]);
        }
        let (values, _) = self.fold_and_cache(tensor, r_bit)?;
        Ok(tensor.coefficient * values[0])
    }

    fn get(
        &mut self,
        tensor: &'a OmegaTensor,
        r_bit: &[F128],
    ) -> Result<Option<Arc<Vec<F128>>>, VerifierError> {
        let slot = if let Some(slot) = self.position(tensor) {
            slot
        } else {
            if tensor.low_records() * size_of::<F128>() > FOLD_CACHE_BYTES - self.bytes {
                return Ok(None);
            }
            let (_, Some(slot)) = self.fold_and_cache(tensor, r_bit)? else {
                return Ok(None);
            };
            slot
        };
        let entry = &mut self.tables[slot];
        if tensor.coefficient == F128::one() {
            return Ok(Some(Arc::clone(&entry.unscaled)));
        }
        if let Some((_, values)) = entry
            .scaled
            .iter()
            .find(|(scale, _)| *scale == tensor.coefficient)
        {
            return Ok(Some(Arc::clone(values)));
        }
        if entry.unscaled.len() * size_of::<F128>() > FOLD_CACHE_BYTES - self.bytes {
            return Ok(None);
        }
        let values = Arc::new(
            entry
                .unscaled
                .iter()
                .map(|value| tensor.coefficient * *value)
                .collect::<Vec<_>>(),
        );
        let bytes = values.capacity() * size_of::<F128>();
        if bytes > FOLD_CACHE_BYTES - self.bytes {
            return Ok(None);
        }
        self.bytes += bytes;
        entry.scaled.push((tensor.coefficient, Arc::clone(&values)));
        Ok(Some(values))
    }
}

impl Window<'_> {
    fn accumulate(
        &self,
        first: usize,
        equality: &[F128],
        output: &mut [F128],
        r_bit: &[F128],
    ) -> Result<(), VerifierError> {
        match &self.coefficients {
            Coefficients::Rank(coefficient) => {
                for (output, &weight) in output.iter_mut().zip(equality) {
                    *output += *coefficient * weight;
                }
            }
            Coefficients::Tensor { tensor, folded } => match folded {
                Some(values) => self.accumulate_tensor(first, equality, output, values),
                None => self.accumulate_tensor(first, equality, output, &tensor.fold_bits(r_bit)?),
            },
        }
        Ok(())
    }

    fn accumulate_tensor(
        &self,
        first: usize,
        equality: &[F128],
        output: &mut [F128],
        low: &[F128],
    ) {
        let base = first - self.records.start;
        for (offset, (output, &weight)) in output.iter_mut().zip(equality).enumerate() {
            *output += low[(base + offset) & (low.len() - 1)] * weight;
        }
    }
}

/// Immutable weights for one challenge-ready class batch. Output vectors retain
/// live records only; certificate callers may request the complete domain.
pub(crate) struct Weights<'a> {
    points: EqPoints<'a>,
    uses: Vec<PointUse<'a>>,
    gathers: usize,
    records: usize,
    r_bit: Vec<F128>,
    /// Window equality evaluations run during `push`.
    #[cfg(test)]
    visits: AtomicUsize,
    /// Order keys read to build restricted views.
    #[cfg(test)]
    touched: AtomicUsize,
    /// Bit folds run while compiling this plan.
    #[cfg(test)]
    folds: usize,
}

impl<'a> Weights<'a> {
    pub(crate) fn new(
        omegas: &[&'a Omega],
        log_records: usize,
        r_bit: &[F128],
    ) -> Result<Self, VerifierError> {
        let records = u32::try_from(log_records)
            .ok()
            .and_then(|log| 1usize.checked_shl(log))
            .ok_or_else(|| failure("record weight domain is too wide"))?;
        if omegas.iter().any(|omega| omega.term_count() != 0) && r_bit.len() != WORD_BITS {
            return Err(failure("word-bit point does not have six coordinates"));
        }
        let mut plan = Self {
            points: EqPoints::new(),
            uses: Vec::new(),
            gathers: omegas.len(),
            records,
            r_bit: r_bit.to_vec(),
            #[cfg(test)]
            visits: AtomicUsize::new(0),
            #[cfg(test)]
            touched: AtomicUsize::new(0),
            #[cfg(test)]
            folds: 0,
        };
        let mut bit_tables = BitFolds::default();
        for (gather, omega) in omegas.iter().enumerate() {
            if !omega.fits(log_records) {
                return Err(failure("a compact weight leaves the record space"));
            }
            for tensor in omega.table_tensors() {
                let (point, high) = plan.intern(tensor.point(), tensor.low_log())?;
                // A one-row fold is a scalar in the window, so no tile folds it.
                let coefficients = if tensor.low_records() == 1 {
                    Coefficients::Rank(bit_tables.rank(tensor, r_bit)?)
                } else {
                    Coefficients::Tensor {
                        tensor,
                        folded: bit_tables.get(tensor, r_bit)?,
                    }
                };
                plan.uses[point].windows.push(Window {
                    records: tensor.start()..tensor.start() + tensor.low_records() * high,
                    gather,
                    coefficients,
                });
            }
        }
        for usage in &mut plan.uses {
            usage
                .windows
                .sort_by_key(|window| (window.records.start, window.gather));
            if usage.shift == 0 {
                usage.windows.dedup_by(|next, current| {
                    if next.records != current.records || next.gather != current.gather {
                        return false;
                    }
                    match (&next.coefficients, &mut current.coefficients) {
                        (Coefficients::Rank(next), Coefficients::Rank(current)) => {
                            *current += *next;
                            true
                        }
                        _ => false,
                    }
                });
            }
        }
        #[cfg(test)]
        {
            plan.folds = bit_tables.folds;
        }
        Ok(plan)
    }

    pub(in crate::bitz::bridge) fn for_gathers(
        gathers: &'a [SourceGather],
        log_records: usize,
        r_bit: &[F128],
    ) -> Result<Self, VerifierError> {
        let omegas = gathers.iter().map(|g| &g.omega).collect::<Vec<_>>();
        Self::new(&omegas, log_records, r_bit)
    }

    fn intern(&mut self, point: &'a [F128], shift: usize) -> Result<(usize, usize), VerifierError> {
        let id = self.points.intern(point)?;
        let size = self.points.len(id);
        if let Some(index) = self
            .uses
            .iter()
            .position(|usage| usage.point == id && usage.shift == shift)
        {
            return Ok((index, size));
        }
        let index = self.uses.len();
        self.uses.push(PointUse {
            point: id,
            shift,
            windows: Vec::new(),
        });
        Ok((index, size))
    }

    fn fill_tile(
        &self,
        start: usize,
        count: usize,
        outputs: &mut [&mut [F128]],
        tile_offset: usize,
        scratch: &mut Vec<F128>,
    ) -> Result<(), VerifierError> {
        let mut equality = [F128::zero(); TILE_RECORDS];
        let equality = equality
            .get_mut(..count)
            .ok_or_else(|| failure("record projection tile exceeds its workspace"))?;
        for usage in &self.uses {
            // A use fixes the window width, so start order is also end order.
            let skip = usage
                .windows
                .partition_point(|window| window.records.end <= start);
            for windows in usage.windows[skip..].chunk_by(|a, b| a.records == b.records) {
                let window = &windows[0];
                let first = start.max(window.records.start);
                let end = (start + count).min(window.records.end);
                if first >= end {
                    break;
                }
                let base = window.records.start;
                let stride = 1 << usage.shift;
                let first_offset = tile_offset + (first - start);
                let end_offset = tile_offset + (end - start);
                if stride == 1 && windows.len() == 1 {
                    if let Coefficients::Rank(coefficient) = window.coefficients {
                        self.points.accumulate_rank(
                            usage.point,
                            first - base,
                            coefficient,
                            &mut outputs[window.gather][first_offset..end_offset],
                        );
                        continue;
                    }
                }
                let weights = if stride == 1 {
                    self.points
                        .range(usage.point, first - base..end - base, scratch)
                } else {
                    let mut record = first;
                    while record < end {
                        let global = record - base;
                        let next = (record + stride - (global & (stride - 1))).min(end);
                        let value = self.points.weight(usage.point, global >> usage.shift);
                        equality[record - first..next - first].fill(value);
                        record = next;
                    }
                    &equality[..end - first]
                };
                for window in windows {
                    let output = &mut outputs[window.gather][first_offset..end_offset];
                    window.accumulate(first, weights, output, &self.r_bit)?;
                }
            }
        }
        Ok(())
    }

    fn fill_tiles(
        &self,
        start: usize,
        count: usize,
        outputs: &mut [&mut [F128]],
    ) -> Result<(), VerifierError> {
        let mut scratch = Vec::new();
        for offset in (0..count).step_by(TILE_RECORDS) {
            self.fill_tile(
                start + offset,
                (count - offset).min(TILE_RECORDS),
                outputs,
                offset,
                &mut scratch,
            )?;
        }
        Ok(())
    }

    pub(in crate::bitz::bridge::sources) fn values(
        &self,
        live: Option<usize>,
    ) -> Result<Vec<F128>, VerifierError> {
        let len = live.unwrap_or(self.records);
        if len > self.records {
            return Err(failure("live prefix exceeds the record domain"));
        }
        let mut weights = vec![F128::zero(); len];
        self.fill(0, &mut weights)?;
        Ok(weights)
    }

    pub(crate) fn fill(&self, start: usize, output: &mut [F128]) -> Result<(), VerifierError> {
        if self.gathers != 1
            || start
                .checked_add(output.len())
                .is_none_or(|end| end > self.records)
        {
            return Err(failure("record projection output shape mismatch"));
        }
        let range_records = records_per_job(output.len());
        output
            .par_chunks_mut(range_records)
            .enumerate()
            .try_for_each(|(range, output)| {
                output.fill(F128::zero());
                self.fill_tiles(start + range * range_records, output.len(), &mut [output])
            })
    }

    #[cfg(test)]
    fn cached_fold_bytes(&self) -> usize {
        let mut seen = Vec::new();
        let mut bytes = 0;
        for usage in &self.uses {
            for window in &usage.windows {
                if let Coefficients::Tensor {
                    folded: Some(values),
                    ..
                } = &window.coefficients
                {
                    let pointer = Arc::as_ptr(values);
                    if !seen.contains(&pointer) {
                        seen.push(pointer);
                        bytes += values.capacity() * size_of::<F128>();
                    }
                }
            }
        }
        bytes
    }

    fn build_compiled(
        &self,
        live: usize,
        full_live: bool,
    ) -> Result<Arc<CompiledWeights>, VerifierError> {
        let mut bounds = Vec::new();
        for usage in &self.uses {
            for window in &usage.windows {
                if window.records.start < live {
                    bounds.push(window.records.start);
                    bounds.push(window.records.end.min(live));
                }
            }
        }
        bounds.sort_unstable();
        bounds.dedup();
        let num_segs = bounds.len().saturating_sub(1);
        let mut seg_lists = vec![Vec::new(); num_segs];
        let mut windows = Vec::new();
        for usage in &self.uses {
            for group in usage.windows.chunk_by(|a, b| a.records == b.records) {
                let records = &group[0].records;
                if records.start >= live {
                    continue;
                }
                let mut terms = Vec::with_capacity(group.len());
                for window in group {
                    let coeff = match &window.coefficients {
                        Coefficients::Rank(c) => Coeff::Rank(*c),
                        Coefficients::Tensor { tensor, folded } => match folded {
                            Some(values) => Coeff::Folded(Arc::clone(values)),
                            None => Coeff::Folded(Arc::new(tensor.fold_bits(&self.r_bit)?)),
                        },
                    };
                    terms.push((window.gather, coeff));
                }
                let win_idx = windows.len();
                windows.push(WindowEval {
                    point: usage.point,
                    shift: usage.shift,
                    base: records.start,
                    terms,
                });
                let seg_lo = bounds.partition_point(|&b| b < records.start);
                let seg_hi = bounds.partition_point(|&b| b < records.end.min(live));
                for list in &mut seg_lists[seg_lo..seg_hi] {
                    list.push(win_idx);
                }
            }
        }
        let mut seg_offsets = Vec::with_capacity(num_segs + 1);
        let mut seg_windows = Vec::new();
        seg_offsets.push(0);
        for list in seg_lists {
            seg_windows.extend(list);
            seg_offsets.push(seg_windows.len());
        }
        let supports = (0..self.gathers)
            .map(|gather| self.support(gather, live))
            .collect();
        Ok(Arc::new(CompiledWeights {
            points: self.points.tables(),
            bounds,
            seg_offsets,
            seg_windows,
            windows,
            supports,
            full_live: full_live.then_some(live),
        }))
    }

    /// Returns each gather's compiled weights and factored record reads.
    pub(in crate::bitz::bridge) fn compile_pushed(
        &self,
        pointers: &Pointers,
        scales: &[Option<CycleScale>],
        sources: usize,
        full_live: bool,
    ) -> Result<(Arc<CompiledWeights>, Vec<PushedRead>), VerifierError> {
        if self.gathers != scales.len()
            || pointers.live() > self.records
            || scales.iter().flatten().any(|scale| scale.source >= sources)
        {
            return Err(failure("integer cycle gather output shape mismatch"));
        }
        let _storage = tracing::info_span!("bitz.bridge.cycle_weight_storage").entered();
        let compiled = self.build_compiled(pointers.live(), full_live)?;
        let pushed = (0..self.gathers)
            .map(|gather| PushedRead {
                cycles: Arc::clone(&pointers.cycles),
                spans: Vec::new(),
                factored: Some(FactoredRead::new(Arc::clone(&compiled), gather)),
            })
            .collect::<Vec<_>>();
        Ok((compiled, pushed))
    }

    /// Returns each gather's factored record weights and each source's sparse cycle support.
    #[cfg(test)]
    pub(in crate::bitz::bridge) fn push(
        &self,
        pointers: &Pointers,
        tiles: &[DyadicTile<MOpcode>],
        scales: &[Option<CycleScale>],
        sources: usize,
        full_live: bool,
    ) -> Result<(Vec<PushedRead>, Vec<CycleSupport>), VerifierError> {
        let ranges = CycleOrder::tile_ranges(tiles).unwrap_or_default();
        let (compiled, pushed) = self.compile_pushed(pointers, scales, sources, full_live)?;
        let entries = compiled.build_supports(
            &pointers.cycles,
            &ranges,
            scales,
            sources,
            Some((&self.visits, &self.touched)),
        )?;
        Ok((pushed, entries))
    }

    fn support(&self, gather: usize, live: usize) -> Vec<Range<usize>> {
        merge_ranges(
            self.uses
                .iter()
                .flat_map(|usage| &usage.windows)
                .filter(|window| window.gather == gather && window.records.start < live)
                .map(|window| window.records.start..window.records.end.min(live))
                .collect(),
        )
    }
}

fn merge_ranges(mut ranges: Vec<Range<usize>>) -> Vec<Range<usize>> {
    ranges.sort_unstable_by_key(|range| range.start);
    ranges.dedup_by(|next, current| {
        if next.start > current.end {
            return false;
        }
        current.end = current.end.max(next.end);
        true
    });
    ranges
}

/// Splits the live prefix wherever the active set of reads changes.
fn record_ranges(reads: &[PushedRead], live: usize) -> impl Iterator<Item = Range<usize>> {
    let mut points = vec![0, live];
    let mut seen: Vec<*const CompiledWeights> = Vec::new();
    for read in reads.iter().filter_map(|read| read.factored.as_ref()) {
        let ptr = Arc::as_ptr(&read.weights);
        if !seen.contains(&ptr) {
            seen.push(ptr);
            points.extend(read.weights.bounds.iter().copied());
        }
    }
    for span in reads.iter().flat_map(|read| &read.spans) {
        let range = span.range();
        points.extend([range.start, range.end]);
    }
    points.retain(|&p| p <= live);
    points.sort_unstable();
    points.dedup();
    points
        .into_iter()
        .skip(1)
        .scan(0, |start, end| Some(std::mem::replace(start, end)..end))
}

/// The live records' cycles and the reads pushed onto them.
pub(crate) struct EndpointPlan {
    cycles: Arc<Vec<usize>>,
    trace: usize,
    reads: usize,
}

pub(crate) struct CycleEndpoints {
    pub(crate) reads: Vec<F128>,
    pub(crate) coverage: F128,
}

pub(crate) struct EndpointBatch {
    plan: EndpointPlan,
    result: OnceLock<Result<CycleEndpoints, VerifierError>>,
}

impl EndpointBatch {
    pub(crate) fn cycles(&self) -> &[usize] {
        &self.plan.cycles
    }

    pub(crate) fn new(plan: EndpointPlan) -> Self {
        Self {
            plan,
            result: OnceLock::new(),
        }
    }

    pub(in crate::bitz::bridge) fn evaluate(
        &self,
        pushed: &[PushedRead],
        equality: &TensorEqTable<F128>,
    ) -> Result<&CycleEndpoints, &VerifierError> {
        self.result
            .get_or_init(|| self.plan.evaluate(pushed, equality))
            .as_ref()
    }

    pub(crate) fn complete_from_device(
        &self,
        reads: &[F128],
        coverage: F128,
    ) -> Result<(), VerifierError> {
        if reads.len() != self.plan.reads {
            return Err(failure("integer endpoint read count mismatch"));
        }
        self.result
            .set(Ok(CycleEndpoints {
                reads: reads.to_vec(),
                coverage,
            }))
            .map_err(|_| failure("integer endpoint was already completed"))
    }

    pub(crate) fn completed(&self) -> Option<Result<&CycleEndpoints, &VerifierError>> {
        self.result.get().map(Result::as_ref)
    }
}

impl EndpointPlan {
    pub(in crate::bitz::bridge) fn read(
        read: &PushedRead,
        equality: &TensorEqTable<F128>,
    ) -> Result<F128, VerifierError> {
        if read.cycles.iter().any(|&cycle| cycle >= equality.len()) {
            return Err(failure("a pushed read leaves the native trace"));
        }
        let plan = Self {
            cycles: Arc::clone(&read.cycles),
            trace: equality.len(),
            reads: 1,
        };
        Ok(plan.evaluate(std::slice::from_ref(read), equality)?.reads[0])
    }

    pub(crate) fn new(pointers: &Pointers, reads: usize) -> Self {
        Self {
            cycles: Arc::clone(&pointers.cycles),
            trace: pointers.trace,
            reads,
        }
    }

    pub(in crate::bitz::bridge) fn evaluate(
        &self,
        reads: &[PushedRead],
        equality: &TensorEqTable<F128>,
    ) -> Result<CycleEndpoints, VerifierError> {
        if reads.len() != self.reads {
            return Err(failure("integer endpoint read count mismatch"));
        }
        if equality.len() != self.trace {
            return Err(failure("native equality domain mismatch"));
        }
        if reads
            .iter()
            .any(|read| !Arc::ptr_eq(&read.cycles, &self.cycles))
        {
            return Err(failure("integer endpoint read class mismatch"));
        }
        let mut compiled_groups: Vec<(&CompiledWeights, Vec<(usize, usize)>)> = Vec::new();
        for (i, read) in reads.iter().enumerate() {
            let Some(factored) = read.factored.as_ref() else {
                continue;
            };
            let weights = factored.weights.as_ref();
            if let Some((_, terms)) = compiled_groups
                .iter_mut()
                .find(|(w, _)| std::ptr::eq(*w, weights))
            {
                terms.push((i, factored.gather));
            } else {
                compiled_groups.push((weights, vec![(i, factored.gather)]));
            }
        }
        let range_records = records_per_job(self.cycles.len());
        let tasks = record_ranges(reads, self.cycles.len())
            .flat_map(|range| {
                (range.start..range.end)
                    .step_by(range_records)
                    .map(move |start| start..(start + range_records).min(range.end))
            })
            .collect::<Vec<_>>();
        let sums = tasks
            .into_par_iter()
            .map(|range| {
                let active = reads
                    .iter()
                    .enumerate()
                    .filter_map(|(read, weights)| {
                        weights.spans.iter().find_map(|span| {
                            span.local(&range).map(|local| (read, &span.weights[local]))
                        })
                    })
                    .collect::<Vec<_>>();
                let mut active_compiled = compiled_groups
                    .iter()
                    .filter_map(|(weights, group_terms)| {
                        let seg = segment_index(&weights.bounds, range.start)?;
                        let s = weights.seg_offsets[seg];
                        let e = weights.seg_offsets[seg + 1];
                        let wins: Vec<_> = weights.seg_windows[s..e]
                            .iter()
                            .filter_map(|&win_idx| {
                                let win = &weights.windows[win_idx];
                                let mut ranks = Vec::new();
                                let mut folded = Vec::new();
                                for (gather, coeff) in &win.terms {
                                    for &(read_idx, term_gather) in group_terms {
                                        if term_gather != *gather {
                                            continue;
                                        }
                                        match coeff {
                                            Coeff::Rank(c) => ranks.push((read_idx, *c)),
                                            Coeff::Folded(low) => {
                                                folded.push((read_idx, low.as_slice()));
                                            }
                                        }
                                    }
                                }
                                (!ranks.is_empty() || !folded.is_empty()).then_some((
                                    win,
                                    ranks,
                                    folded,
                                    F128::zero(),
                                ))
                            })
                            .collect();
                        (!wins.is_empty()).then_some((&weights.points, wins))
                    })
                    .collect::<Vec<_>>();
                let mut sums = vec![F128::zero(); reads.len() + 1];
                for (record, &cycle) in self.cycles[range.clone()].iter().enumerate() {
                    let weight = equality.evaluate_index(cycle);
                    sums[reads.len()] += weight;
                    let global = range.start + record;
                    for (points, wins) in &mut active_compiled {
                        for (win, ranks, folded, contraction) in wins {
                            let local = global - win.base;
                            let w = points.weight(win.point, local >> win.shift) * weight;
                            if !ranks.is_empty() {
                                *contraction += w;
                            }
                            for &(read_idx, low) in folded.iter() {
                                sums[read_idx] += low[local & (low.len() - 1)] * w;
                            }
                        }
                    }
                    for &(read, weights) in &active {
                        sums[read] += weights[record] * weight;
                    }
                }
                for (_, wins) in active_compiled {
                    for (_, ranks, _, contraction) in wins {
                        for (read_idx, c) in ranks {
                            sums[read_idx] += c * contraction;
                        }
                    }
                }
                sums
            })
            .reduce(
                || vec![F128::zero(); reads.len() + 1],
                |mut left, right| {
                    for (left, right) in left.iter_mut().zip(right) {
                        *left += right;
                    }
                    left
                },
            );
        let coverage = sums[reads.len()];
        Ok(CycleEndpoints {
            reads: sums[..reads.len()].to_vec(),
            coverage,
        })
    }
}

#[cfg(test)]
mod tests;
