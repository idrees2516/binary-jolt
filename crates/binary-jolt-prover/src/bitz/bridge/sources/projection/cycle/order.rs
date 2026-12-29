use super::{failure, CycleSupport, DyadicTile, MOpcode};
use binary_jolt_kernels::router::cycle::Gathered;
use jolt_field::F128;
use jolt_utils::par_collect_windows;
use jolt_verifier::VerifierError;
use rayon::prelude::*;
use std::borrow::Cow;
use std::ops::Range;
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};

/// Live records sorted by the cycle they point at.
pub(super) struct CycleOrder<'a> {
    cycles: &'a [usize],
    /// `cycle << 32 | record`, ascending within and across parts.
    pub(super) keys: Vec<Vec<u64>>,
    /// Keys and records that restricted views consumed.
    #[cfg(test)]
    pub(super) touched: AtomicUsize,
}

/// The records of one support in cycle order, as consecutive parts.
pub(super) struct CycleView<'a> {
    pub(super) parts: Vec<Cow<'a, [u64]>>,
    /// Cumulative key count at the end of each part.
    ends: Vec<usize>,
    /// Searches of `ends`, one per gather job.
    #[cfg(test)]
    pub(super) searches: AtomicUsize,
}

/// A walk through a view's keys from a candidate index.
struct Cursor {
    part: usize,
    local: usize,
}

impl<'a> CycleOrder<'a> {
    /// Keys per parallel task when filtering the order.
    pub(super) const CHUNK: usize = 1 << 14;

    pub(super) fn new(cycles: &'a [usize]) -> Result<Self, VerifierError> {
        let mut keys = par_collect_windows(cycles.len(), |record| key(cycles, record))?;
        keys.par_sort_unstable();
        Ok(Self {
            cycles,
            keys: vec![keys],
            #[cfg(test)]
            touched: AtomicUsize::new(0),
        })
    }

    pub(super) fn tile_ranges(tiles: &[DyadicTile<MOpcode>]) -> Option<Vec<Range<usize>>> {
        tiles
            .iter()
            .map(|tile| {
                let start = tile.global_start as usize;
                let end = 1usize
                    .checked_shl(tile.log_size)
                    .and_then(|len| start.checked_add(len))?;
                Some(start..end)
            })
            .collect()
    }

    pub(super) fn from_ranges(
        cycles: &'a [usize],
        ranges: &[Range<usize>],
    ) -> Result<Self, VerifierError> {
        let Some((runs, last)) = sorted_runs(cycles, ranges, Self::CHUNK) else {
            return Self::new(cycles);
        };
        // Each run is ordered within one producer tile, so each bucket merges
        // its already-sorted cycle slices directly into ascending key order.
        let (buckets, width) = bucket_plan(cycles.len(), last);
        let keys = (0..buckets)
            .into_par_iter()
            .map(|b| BucketMerge::for_bucket(&runs, b, width).collect())
            .collect();
        Ok(Self {
            cycles,
            keys,
            #[cfg(test)]
            touched: AtomicUsize::new(0),
        })
    }

    /// The records in `support`, disjoint ascending ranges within the live
    /// prefix. A support of every record borrows the order. A support whose
    /// own sort costs less than reading the order sorts only its covered
    /// keys, so a singleton never touches the other records; a denser one
    /// filters the order in parallel parts, which needs no sort or copy.
    pub(super) fn view(&self, support: &[Range<usize>]) -> Result<CycleView<'_>, VerifierError> {
        let covered: usize = support.iter().map(Range::len).sum();
        if covered == self.cycles.len() {
            return Ok(CycleView::new(
                self.keys
                    .iter()
                    .map(|keys| Cow::Borrowed(keys.as_slice()))
                    .collect(),
            ));
        }
        if covered * (covered.bit_width() as usize) < self.cycles.len() {
            let ends: Vec<usize> = support
                .iter()
                .scan(0, |end, range| {
                    *end += range.len();
                    Some(*end)
                })
                .collect();
            let mut keys = par_collect_windows(covered, |index| {
                #[cfg(test)]
                let _ = self.touched.fetch_add(1, Ordering::Relaxed);
                let range = ends.partition_point(|&end| end <= index);
                key(self.cycles, support[range].end - (ends[range] - index))
            })?;
            keys.par_sort_unstable();
            return Ok(CycleView::new(vec![Cow::Owned(keys)]));
        }
        Ok(CycleView::new(
            self.keys
                .iter()
                .flat_map(|keys| keys.chunks(Self::CHUNK))
                .collect::<Vec<_>>()
                .into_par_iter()
                .map(|keys| {
                    Cow::Owned(
                        keys.iter()
                            .copied()
                            .filter(|&key| {
                                #[cfg(test)]
                                let _ = self.touched.fetch_add(1, Ordering::Relaxed);
                                in_support(support, record(key))
                            })
                            .collect(),
                    )
                })
                .collect(),
        ))
    }
}

impl<'a> CycleView<'a> {
    fn new(parts: Vec<Cow<'a, [u64]>>) -> Self {
        let ends = parts
            .iter()
            .scan(0, |end, part| {
                *end += part.len();
                Some(*end)
            })
            .collect();
        Self {
            parts,
            ends,
            #[cfg(test)]
            searches: AtomicUsize::new(0),
        }
    }

    /// Keys walked after each search of `ends`.
    pub(super) const WINDOW: usize = 1 << 12;

    /// A cursor at `index < len`.
    fn seek(&self, index: usize) -> Cursor {
        #[cfg(test)]
        let _ = self.searches.fetch_add(1, Ordering::Relaxed);
        let part = self.ends.partition_point(|&end| end <= index);
        let local = index
            - part
                .checked_sub(1)
                .map_or(0, |previous| self.ends[previous]);
        Cursor { part, local }
    }

    pub(super) fn gather(
        &self,
        columns: usize,
        accumulate: impl Fn(usize, &mut [F128]) + Sync,
    ) -> Vec<CycleSupport> {
        let len = self.ends.last().map_or(0, |&len| len);
        let mut windows = Vec::with_capacity(len.div_ceil(Self::WINDOW));
        let mut start = 0;
        let mut cursor = Cursor { part: 0, local: 0 };
        while start < len {
            let mut end = (start + Self::WINDOW).min(len);
            let mut next = self.seek(end - 1);
            let last = next.next(&self.parts) >> 32;
            // Extend through a tie, even when it crosses several parts.
            while let Some(part) = self.parts.get(next.part) {
                let tied = part[next.local..].partition_point(|&key| key >> 32 == last);
                next.local += tied;
                end += tied;
                if next.local < part.len() {
                    break;
                }
                next.part += 1;
                next.local = 0;
            }
            windows.push((cursor, end - start));
            start = end;
            cursor = next;
        }
        let jobs = windows.into_par_iter().map(|(mut cursor, count)| {
            (0..count).map(move |_| {
                let key = cursor.next(&self.parts);
                ((key >> 32) as u32, record(key))
            })
        });
        CycleSupport::gather_sorted(jobs, columns, accumulate)
            .into_iter()
            .map(Gathered::into_support)
            .collect()
    }
}

impl Cursor {
    /// Reads the current key and advances. The cursor must be in bounds.
    fn next(&mut self, parts: &[Cow<'_, [u64]>]) -> u64 {
        while self.local == parts[self.part].len() {
            self.part += 1;
            self.local = 0;
        }
        let key = parts[self.part][self.local];
        self.local += 1;
        key
    }
}

fn key(cycles: &[usize], record: usize) -> Result<u64, VerifierError> {
    match (u32::try_from(cycles[record]), u32::try_from(record)) {
        (Ok(cycle), Ok(record)) => Ok(u64::from(cycle) << 32 | u64::from(record)),
        _ => Err(failure("a record cycle pointer exceeds 32 bits")),
    }
}

fn record(key: u64) -> usize {
    (key & u64::from(u32::MAX)) as usize
}

fn is_sorted_par(values: &[usize]) -> bool {
    const CHECK_CHUNK: usize = 1 << 16;
    if values.len() <= CHECK_CHUNK {
        return values.is_sorted();
    }
    values
        .par_chunks(CHECK_CHUNK)
        .enumerate()
        .all(|(i, chunk)| chunk.is_sorted() && (i == 0 || values[i * CHECK_CHUNK - 1] <= chunk[0]))
}

#[inline]
fn in_support(support: &[Range<usize>], record: usize) -> bool {
    match support {
        [range] => range.contains(&record),
        ranges if ranges.len() <= 4 => ranges.iter().any(|range| range.contains(&record)),
        ranges => ranges
            .get(ranges.partition_point(|range| range.end <= record))
            .is_some_and(|range| range.start <= record),
    }
}

fn sift_down(heap: &mut [(u64, usize, &[usize])], mut i: usize) {
    let len = heap.len();
    loop {
        let left = 2 * i + 1;
        if left >= len {
            break;
        }
        let right = left + 1;
        let smallest = if right < len && heap[right].0 < heap[left].0 {
            right
        } else {
            left
        };
        if heap[i].0 <= heap[smallest].0 {
            break;
        }
        heap.swap(i, smallest);
        i = smallest;
    }
}

/// Gathers one sparse cycle support directly from per-tile sorted cycle runs,
/// avoiding a separate `CycleOrder` key buffer.
pub(in crate::bitz::bridge) fn gather_runs(
    cycles: &[usize],
    ranges: &[Range<usize>],
    accumulate: impl Fn(usize, &mut [F128]) + Sync,
) -> Option<CycleSupport> {
    if cycles.is_empty() {
        return Some(CycleSupport::default());
    }
    let (runs, last) = sorted_runs(cycles, ranges, 0)?;
    let (buckets, width) = bucket_plan(cycles.len(), last);
    let jobs = (0..buckets).into_par_iter().map(|b| {
        BucketMerge::for_bucket(&runs, b, width).map(|key| ((key >> 32) as u32, record(key)))
    });
    CycleSupport::gather_sorted(jobs, 1, accumulate)
        .pop()
        .map(Gathered::into_support)
}

type CycleRun<'a> = (usize, &'a [usize]);

fn sorted_runs<'a>(
    cycles: &'a [usize],
    ranges: &[Range<usize>],
    min_len: usize,
) -> Option<(Vec<CycleRun<'a>>, u32)> {
    if cycles.len() <= min_len || ranges.is_empty() || u32::try_from(cycles.len() - 1).is_err() {
        return None;
    }
    let mut runs = Vec::with_capacity(ranges.len());
    let mut next = 0;
    for range in ranges {
        let run = cycles.get(range.clone()).filter(|_| range.start == next)?;
        if !run.is_empty() {
            runs.push((range.start, run));
        }
        next = range.end;
    }
    if next != cycles.len() || !runs.par_iter().all(|(_, run)| is_sorted_par(run)) {
        return None;
    }
    let last = runs
        .iter()
        .filter_map(|(_, run)| run.last())
        .copied()
        .max()
        .and_then(|cycle| u32::try_from(cycle).ok())?;
    Some((runs, last))
}

fn bucket_plan(len: usize, last: u32) -> (usize, u64) {
    let buckets = len
        .div_ceil(CycleOrder::CHUNK)
        .min(4 * rayon::current_num_threads())
        .max(1);
    (buckets, (u64::from(last) + 1).div_ceil(buckets as u64))
}

struct BucketMerge<'a> {
    heap: Vec<(u64, usize, &'a [usize])>,
    remaining: usize,
}

impl<'a> BucketMerge<'a> {
    fn for_bucket(runs: &[CycleRun<'a>], bucket: usize, width: u64) -> Self {
        let (first, end) = ((bucket as u64) * width, (bucket as u64 + 1) * width);
        let mut remaining = 0;
        let mut heap: Vec<_> = runs
            .iter()
            .filter_map(|&(base, run)| {
                let lo = run.partition_point(|&c| (c as u64) < first);
                let hi = lo + run[lo..].partition_point(|&c| (c as u64) < end);
                if lo == hi {
                    return None;
                }
                remaining += hi - lo;
                let (part, pos) = (&run[lo..hi], base + lo);
                Some(((part[0] as u64) << 32 | pos as u64, pos, part))
            })
            .collect();
        for i in (0..heap.len() / 2).rev() {
            sift_down(&mut heap, i);
        }
        Self { heap, remaining }
    }
}

impl Iterator for BucketMerge<'_> {
    type Item = u64;

    #[inline]
    fn next(&mut self) -> Option<u64> {
        let &(head, base, part) = self.heap.first()?;
        self.remaining -= 1;
        if part.len() > 1 {
            let rest = &part[1..];
            self.heap[0] = ((rest[0] as u64) << 32 | (base + 1) as u64, base + 1, rest);
        } else {
            let _ = self.heap.swap_remove(0);
        }
        if self.heap.len() > 1 {
            sift_down(&mut self.heap, 0);
        }
        Some(head)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}
