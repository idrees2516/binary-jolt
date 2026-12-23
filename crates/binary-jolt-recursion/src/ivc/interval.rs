//! The Bentley–Saxe interval set: the merge rule and the partitions
//! (Guan, ePrint 2026/3552 §2.1, Part 2A).
//!
//! An interval `(u, v]` certifies `C^(v-u)(z_u) = z_v`. The scheduler
//! works on the power-of-two grid: for each `N = 2, 4, 8, ...` the
//! intervals `(0, N], (N, 2N], ...` are the rungs. An interval ending at
//! `v` becomes *ready* at `v + N/2` — the prover needs `N/2` updates to
//! produce its proof after the interval completes.
//!
//! At step `t` the verifier checks the **maximal ready intervals
//! partitioning `(0, t]`** — [`ready_partition`] — plus single steps it
//! evaluates directly. The partition is derived from `t`'s set bits: the
//! interval for set bit `k` is `(X - 2^k, X]` with
//! `X = t & !((1 << k) - 1)`; if it is not yet ready it splits
//! recursively into its two halves. Two structural facts the paper proves
//! and the tests pin:
//!
//! * only the last two completed intervals of each length appear (so the
//!   verifier makes `O(log t)` calls, not `t`);
//! * every interval of length `N > 1` in the partition satisfies the
//!   readiness rule `t >= end + N/2`, and every interval is grid-aligned
//!   (`start` is a multiple of its length).
//!
//! [`capped_partition`] caps interval lengths at `2^cap_log` so the
//! prover's peak RAM stays flat at `B(2^cap_log)` across arbitrarily long
//! executions — the trade is `O(t / 2^cap_log)` verifier calls instead of
//! `O(log t)`.

/// An interval `(start, end]` of a deterministic step circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Interval {
    /// The first covered step is `start + 1`.
    pub start: usize,
    /// The last covered step is `end`.
    pub end: usize,
}

impl Interval {
    /// `(start, end]`.
    pub fn new(start: usize, end: usize) -> Self {
        assert!(start < end, "an interval needs end > start");
        Self { start, end }
    }

    /// The interval's length `end - start`.
    pub fn len(&self) -> usize {
        self.end - self.start
    }

    /// Intervals are never empty by construction.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// The step at which this interval's proof is ready: `end + len / 2`.
    pub fn ready_at(&self) -> usize {
        self.end + self.len() / 2
    }

    /// Whether the proof is ready by step `t` (units are always ready:
    /// the verifier evaluates one step of `C` directly).
    pub fn is_ready_by(&self, t: usize) -> bool {
        self.len() == 1 || t >= self.ready_at()
    }

    /// Grid alignment: the interval's length divides its start.
    pub fn is_aligned(&self) -> bool {
        self.start % self.len() == 0
    }

    /// The two halves, `(start, mid]` and `(mid, end]`.
    pub fn halves(&self) -> (Interval, Interval) {
        let mid = (self.start + self.end) / 2;
        (Interval::new(self.start, mid), Interval::new(mid, self.end))
    }
}

/// The maximal ready intervals partitioning `(0, t]`.
///
/// Every returned interval is grid-aligned, has power-of-two length, and
/// (unless it is a single step) satisfies the readiness rule
/// `t >= end + len/2`; together they cover every step in `1..=t` exactly
/// once.
pub fn ready_partition(t: usize) -> Vec<Interval> {
    let mut out = Vec::new();
    // Walk t's set bits from the top down; the interval for bit k ends at
    // X = t with the bits below k cleared.
    for k in (0..usize::BITS).rev() {
        if t & (1usize << k) == 0 {
            continue;
        }
        let end = t & !((1usize << k) - 1);
        emit_ready(Interval::new(end - (1usize << k), end), t, &mut out);
    }
    out.sort_by_key(|interval| interval.start);
    out
}

/// The length-capped partition: interval lengths never exceed
/// `2^cap_log`, so the prover's live state stays at `B(2^cap_log)`.
///
/// The prefix of `(0, t]` covered by whole capped blocks uses the block
/// grid of length `2^cap_log`; the remainder uses the un-capped rule. The
/// verifier calls the argument once per ready interval — `O(t / 2^cap_log
/// + cap_log)` calls, the flat-RAM trade.
pub fn capped_partition(t: usize, cap_log: usize) -> Vec<Interval> {
    let cap = 1usize << cap_log;
    let full_blocks = t / cap;
    let mut out: Vec<Interval> = (0..full_blocks)
        .map(|block| Interval::new(block * cap, (block + 1) * cap))
        .collect();
    // Interior blocks are old enough to be ready; the last one may not
    // be, so it goes through the recursive readiness split.
    if full_blocks > 0 {
        let last = out.pop().expect("full_blocks > 0 checked");
        let mut rerun = Vec::new();
        emit_ready(last, t, &mut rerun);
        out.append(&mut rerun);
    }
    let covered = full_blocks * cap;
    let mut tail = ready_partition(t - covered);
    for interval in &mut tail {
        interval.start += covered;
        interval.end += covered;
    }
    out.append(&mut tail);
    out
}

/// Emits `interval`, recursively splitting halves while it is not ready
/// by `t`.
fn emit_ready(interval: Interval, t: usize, out: &mut Vec<Interval>) {
    if interval.is_ready_by(t) {
        out.push(interval);
        return;
    }
    let (first, second) = interval.halves();
    emit_ready(first, t, out);
    emit_ready(second, t, out);
}

#[cfg(test)]
mod tests {
    use super::{capped_partition, ready_partition, Interval};

    fn covers_exactly(partition: &[Interval], t: usize) -> bool {
        let mut cover = vec![false; t];
        for interval in partition {
            for step in (interval.start + 1)..=interval.end {
                if step == 0 || step > t || cover[step - 1] {
                    return false;
                }
                cover[step - 1] = true;
            }
        }
        cover.iter().all(|c| *c)
    }

    #[test]
    fn partitions_cover_exactly_and_are_aligned() {
        for t in 1..257 {
            let partition = ready_partition(t);
            assert!(covers_exactly(&partition, t), "t = {t}");
            for interval in &partition {
                assert!(interval.is_aligned(), "t = {t}, {interval:?}");
                assert!(interval.len().is_power_of_two(), "t = {t}, {interval:?}");
                assert!(
                    interval.is_ready_by(t),
                    "t = {t}, {interval:?} not ready"
                );
            }
            // At most two intervals of each length: the last-two rule.
            let mut lengths: Vec<usize> = partition.iter().map(|i| i.len()).collect();
            lengths.sort_unstable();
            for window in lengths.windows(3) {
                assert!(
                    !(window[0] == window[1] && window[1] == window[2]),
                    "three intervals of length {} at t = {t}",
                    window[0]
                );
            }
        }
    }

    #[test]
    fn the_paper_examples_match() {
        // Figure 1: step 4 checks the 1-2 proof plus steps 3 and 4
        // directly; step 6 checks the 1-4 proof plus steps 5 and 6.
        assert_eq!(
            ready_partition(4),
            vec![
                Interval::new(0, 2),
                Interval::new(2, 3),
                Interval::new(3, 4)
            ]
        );
        assert_eq!(
            ready_partition(6),
            vec![
                Interval::new(0, 4),
                Interval::new(4, 5),
                Interval::new(5, 6)
            ]
        );
        assert_eq!(
            ready_partition(7),
            vec![
                Interval::new(0, 4),
                Interval::new(4, 6),
                Interval::new(6, 7)
            ]
        );
        // Step 5: the 1-2 and 3-4 proofs plus step 5 directly.
        assert_eq!(
            ready_partition(5),
            vec![
                Interval::new(0, 2),
                Interval::new(2, 4),
                Interval::new(4, 5)
            ]
        );
    }

    #[test]
    fn partition_size_grows_logarithmically() {
        for t in [1usize, 2, 3, 7, 64, 100, 1000, 1 << 20, (1 << 20) + 3] {
            let partition = ready_partition(t);
            let bound = 2 * usize::BITS as usize + 2;
            assert!(
                partition.len() <= bound,
                "t = {t} has {} intervals, bound {bound}",
                partition.len()
            );
        }
    }

    #[test]
    fn next_step_refines_the_partition() {
        for t in 1..128 {
            let current = ready_partition(t);
            let next = ready_partition(t + 1);
            // Refinement: every boundary of the next partition is a
            // boundary of the current partition or the new step t + 1 —
            // the merge only combines intervals, it never cuts across an
            // old interval.
            let mut boundaries: Vec<usize> = vec![0];
            for interval in &current {
                boundaries.push(interval.start);
                boundaries.push(interval.end);
            }
            for interval in &next {
                assert!(
                    boundaries.contains(&interval.start) || interval.start == 0,
                    "t = {t}: {interval:?} starts off a current boundary"
                );
                assert!(
                    boundaries.contains(&interval.end) || interval.end == t + 1,
                    "t = {t}: {interval:?} ends off a current boundary"
                );
            }
        }
    }

    #[test]
    fn capped_partitions_cover_and_respect_the_cap() {
        for cap_log in [2usize, 3, 4] {
            for t in 1..200 {
                let partition = capped_partition(t, cap_log);
                assert!(covers_exactly(&partition, t), "t = {t}, cap_log = {cap_log}");
                for interval in &partition {
                    assert!(
                        interval.len() <= 1 << cap_log,
                        "t = {t}, cap_log = {cap_log}, {interval:?} exceeds the cap"
                    );
                    assert!(
                        interval.is_aligned(),
                        "t = {t}, cap_log = {cap_log}, {interval:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn capped_partition_count_trades_flatly() {
        // O(t / 2^cap_log + cap_log): at cap_log 4 and t 200, at most
        // 200/16 + 4 + slack intervals.
        let partition = capped_partition(200, 4);
        assert!(partition.len() <= 200 / 16 + 8, "{}", partition.len());
    }
}
