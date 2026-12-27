//! The Bentley–Saxe online interval-merging scheduler of the Guan IVC
//! compiler.
//!
//! The scheduler is the compiler's online bookkeeping: every increment of
//! the chain is one unit interval `[i, i+1)`, and equal-height adjacent
//! segments merge the moment both stand complete — two height-`h` segments
//! fold into one height-`h+1` segment. This is Bentley–Saxe's trick of
//! keeping a static merge structure online, and what it buys the IVC lane
//! is the frontier: at any `n` increments the open segments are exactly
//! the binary expansion of `n`, so
//!
//! - the frontier holds at most `⌊log2 n⌋ + 1` open segments,
//! - an increment triggers at most `⌊log2 n⌋` folds, and amortized one,
//! - the total fold count over `n` increments is `n − frontier(n)`, and
//! - the deepest segment a proof ever recurses through has depth
//!   `⌊log2 n⌋` — the fold tree is balanced, not a linear chain.
//!
//! The scheduler is pure bookkeeping — exact invariants, no assumption —
//! and the module tests the laws above as identities over sweeps of `n`.
//! The eager merging buys the balanced fold tree outright, and on the
//! streaming lane it buys the retention shape too: a step's witness
//! releases with the first fold covering it — at the latest the very
//! next step's pair-fold — so the eager schedule itself holds at most
//! the one dangling step's witness; the budget guard in
//! [`crate::host`] is the backstop against oversized arrivals.

use crate::error::SchedulerError;

/// The tallest open segment the scheduler supports: a chain of `2^63`
/// increments is out of scope, and the bound keeps the merge metrics dense.
pub const MAX_SEGMENT_HEIGHT: u32 = 63;

/// The merge policy of the interval scheduler — the Bentley–Saxe
/// retention-versus-depth trade.
///
/// The eager policy is the reference one: equal-height adjacent segments
/// fold the moment both stand, so the frontier is exactly the binary
/// expansion of the push count, the fold tree is balanced `⌊log2 n⌋`
/// deep, and a step's witness releases with the first fold covering it.
/// The deferred policy folds only when the frontier would exceed its
/// `max_open` segments — the lazy-counter form — so the standing
/// frontier holds up to `max_open` segments and the fold count for an
/// unfinished chain drops to `n − max_open`-ish, at the price of the
/// skewed fold tree: the tallest segment's height tracks the merge
/// count (one growth per fold), not `log2 n`, and a step's witness
/// stays pending until one of the deferred folds closes it — the
/// retention-versus-depth trade, both sides real.
///
/// The policy is bookkeeping, not cryptography: both policies keep the
/// coverage law (the open segments contiguously cover the pushes), and
/// the walk replays whichever policy the material pins. Deferred
/// heights are not bounded by [`MAX_SEGMENT_HEIGHT`]: the bound is the
/// admitted segments' guard; a deferred chain's own parents may rise as
/// high as its merge count, and the merge metrics' per-height table
/// grows with them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MergePolicy {
    /// Fold the moment two adjacent open segments share a height.
    Eager,
    /// Fold only when the frontier would exceed `max_open` segments;
    /// the two smallest segments fold, the taller skewed parent staying
    /// on the stack.
    Deferred {
        /// The most open segments the frontier may hold.
        max_open: usize,
    },
}

impl MergePolicy {
    /// The policy's label, for reports and annotations.
    #[must_use]
    pub fn label(self) -> &'static str {
        match self {
            Self::Eager => "eager",
            Self::Deferred { .. } => "deferred",
        }
    }

    /// The codec's discriminant.
    #[must_use]
    pub fn discriminant(self) -> u8 {
        match self {
            Self::Eager => 0,
            Self::Deferred { .. } => 1,
        }
    }

    /// The deferred cap, or `None` on the eager policy.
    #[must_use]
    pub fn max_open(self) -> Option<usize> {
        match self {
            Self::Eager => None,
            Self::Deferred { max_open } => Some(max_open),
        }
    }
}

/// One interval segment of the chain: the half-open step range
/// `[start, end)` it covers and its height — a height-`h` segment spans
/// `2^h` increments of the pure push chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Segment {
    /// The first covered step.
    pub start: u64,
    /// One past the last covered step.
    pub end: u64,
    /// The segment's height: leaves are zero, folds add one.
    pub height: u32,
}

impl Segment {
    /// The covered increment count.
    #[must_use]
    pub fn len(self) -> u64 {
        self.end - self.start
    }

    /// Whether the segment covers no increment.
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.end <= self.start
    }
}

/// One performed merge: the two consumed segments and the parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MergeEvent {
    /// The earlier (left) segment consumed.
    pub left: Segment,
    /// The later (right) segment consumed.
    pub right: Segment,
    /// The parent produced.
    pub parent: Segment,
}

/// The scheduler's counters, for the benchmark manifest and the lane's
/// audits.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SchedulerMetrics {
    /// Increments pushed.
    pub pushes: u64,
    /// Merges performed.
    pub merges: u64,
    /// Merges by parent height.
    pub merges_by_height: Vec<u64>,
    /// The tallest parent height seen.
    pub max_height: u32,
    /// The open segments standing now.
    pub open_segments: usize,
    /// The steps the frontier covers.
    pub covered: u64,
}

impl SchedulerMetrics {
    /// The merge count at `height`, zero if untouched.
    #[must_use]
    pub fn merges_at(&self, height: u32) -> u64 {
        self.merges_by_height
            .get(height as usize)
            .copied()
            .unwrap_or(0)
    }
}

/// The online interval-merging scheduler.
#[derive(Clone, Debug)]
pub struct IntervalScheduler {
    origin: u64,
    next: u64,
    /// The open segments, bottom (largest) first — heights strictly
    /// decreasing to the top under the eager policy.
    stack: Vec<Segment>,
    /// The merge policy the chain runs.
    policy: MergePolicy,
    pushes: u64,
    merges: u64,
    merges_by_height: Vec<u64>,
    max_height: u32,
}

impl IntervalScheduler {
    /// A scheduler whose chain starts at step zero, merging eagerly.
    #[must_use]
    pub fn new() -> Self {
        Self::resume(0)
    }

    /// A scheduler whose chain starts at step zero under `policy`.
    #[must_use]
    pub fn new_with_policy(policy: MergePolicy) -> Self {
        Self::resume_with_policy(0, policy)
    }

    /// A scheduler whose chain starts at `origin` — the resume point of a
    /// standalone segment's replay — merging eagerly.
    #[must_use]
    pub fn resume(origin: u64) -> Self {
        Self::resume_with_policy(origin, MergePolicy::Eager)
    }

    /// A scheduler whose chain starts at `origin` under `policy` — the
    /// replay form for a material that pins its policy. A deferred cap
    /// below one is normalized to one: the frontier always holds at
    /// least the just-pushed segment.
    #[must_use]
    pub fn resume_with_policy(origin: u64, policy: MergePolicy) -> Self {
        let policy = match policy {
            MergePolicy::Deferred { max_open: 0 } => MergePolicy::Deferred { max_open: 1 },
            other => other,
        };
        Self {
            origin,
            next: origin,
            stack: Vec::new(),
            policy,
            pushes: 0,
            merges: 0,
            merges_by_height: Vec::new(),
            max_height: 0,
        }
    }

    /// The merge policy the scheduler runs.
    #[must_use]
    pub fn policy(&self) -> MergePolicy {
        self.policy
    }

    /// Push the next unit interval; the returned events are the merges it
    /// triggers, in performance order.
    pub fn push_leaf(&mut self) -> Vec<MergeEvent> {
        let leaf = Segment {
            start: self.next,
            end: self.next + 1,
            height: 0,
        };
        self.next += 1;
        self.pushes += 1;
        self.settle(leaf)
    }

    /// Push an open segment — an adopted frontier entry — that must start
    /// where the chain stands; the returned events are the merges it
    /// triggers.
    pub fn push_open(&mut self, segment: Segment) -> Result<Vec<MergeEvent>, SchedulerError> {
        if segment.is_empty() {
            return Err(SchedulerError::OpenEmpty);
        }
        if segment.start != self.next {
            return Err(SchedulerError::OpenStart);
        }
        if segment.height > MAX_SEGMENT_HEIGHT {
            return Err(SchedulerError::OpenHeight);
        }
        self.next = segment.end;
        Ok(self.settle(segment))
    }

    /// Merge the remaining frontier into one root, smallest heights first —
    /// the finalization of an unfinished chain into a single-claim
    /// artifact. The root's height is one above the taller child of each
    /// merge, not the balanced rule, so the final folds are skewed.
    pub fn flush_to_root(&mut self) -> Vec<MergeEvent> {
        let mut events = Vec::new();
        while self.stack.len() >= 2 {
            let n = self.stack.len();
            let right = self.stack.remove(n - 1);
            let left = self.stack.remove(n - 2);
            let parent = Segment {
                start: left.start,
                end: right.end,
                height: left.height.max(right.height) + 1,
            };
            self.record_merge(parent.height);
            events.push(MergeEvent {
                left,
                right,
                parent,
            });
            self.stack.push(parent);
        }
        events
    }

    /// The open segments, bottom (largest) first.
    #[must_use]
    pub fn frontier(&self) -> &[Segment] {
        &self.stack
    }

    /// The steps covered so far.
    #[must_use]
    pub fn covered(&self) -> u64 {
        self.next
    }

    /// The chain's first step.
    #[must_use]
    pub fn origin(&self) -> u64 {
        self.origin
    }

    /// The scheduler's counters.
    #[must_use]
    pub fn metrics(&self) -> SchedulerMetrics {
        SchedulerMetrics {
            pushes: self.pushes,
            merges: self.merges,
            merges_by_height: self.merges_by_height.clone(),
            max_height: self.max_height,
            open_segments: self.stack.len(),
            covered: self.next,
        }
    }

    /// The invariants that always hold: under the eager policy no two
    /// adjacent open segments share a height (push-only chains keep the
    /// stronger strictly-decreasing shape, the binary expansion); under
    /// the deferred policy the frontier holds at most `max_open`
    /// segments. Both policies keep the intervals contiguously covering
    /// `[origin, covered)`.
    ///
    /// # Errors
    /// The first violated invariant, for tests and audits. The error's
    /// variant is only a signal — the violated law is in the docs above.
    pub fn check_invariants(&self) -> Result<(), SchedulerError> {
        let mut cursor = self.origin;
        if self.policy == MergePolicy::Eager {
            for window in self.stack.windows(2) {
                if window[0].height == window[1].height {
                    return Err(SchedulerError::OpenEmpty);
                }
            }
        } else if let Some(max_open) = self.policy.max_open() {
            if self.stack.len() > max_open {
                return Err(SchedulerError::OpenHeight);
            }
        }
        for segment in &self.stack {
            if segment.start != cursor {
                return Err(SchedulerError::OpenStart);
            }
            cursor = segment.end;
        }
        if cursor != self.next {
            return Err(SchedulerError::OpenStart);
        }
        Ok(())
    }

    /// The binomial law of the pure push chain: the frontier is the binary
    /// expansion of `n` — one open segment per height, `n`'s set bits, and
    /// the total merge count is `n − frontier.len()`.
    ///
    /// # Errors
    /// The first violated law, for tests; adoptions break the
    /// one-segment-per-height shape, so the law holds for push-only chains.
    pub fn check_binomial(&self) -> Result<(), SchedulerError> {
        self.check_invariants()?;
        let mut covered: u64 = 0;
        for segment in &self.stack {
            covered += segment.len();
        }
        if covered != self.next {
            return Err(SchedulerError::OpenEmpty);
        }
        if self.merges + u64::try_from(self.stack.len()).unwrap_or(u64::MAX) != self.pushes {
            return Err(SchedulerError::OpenEmpty);
        }
        Ok(())
    }

    /// Settle a freshly pushed segment under the chain's policy: the
    /// eager rule folds while the two top segments share a height — the
    /// binary-expansion shape on push-only chains — and the deferred rule
    /// folds the two top segments, whatever their heights, only while the
    /// frontier exceeds its cap.
    fn settle(&mut self, segment: Segment) -> Vec<MergeEvent> {
        let mut events = Vec::new();
        self.stack.push(segment);
        match self.policy {
            MergePolicy::Eager => {
                while self.stack.len() >= 2 {
                    let n = self.stack.len();
                    if self.stack[n - 2].height != self.stack[n - 1].height {
                        break;
                    }
                    let event = self.merge_top_two();
                    events.push(event);
                }
            }
            MergePolicy::Deferred { max_open } => {
                while self.stack.len() > max_open {
                    let event = self.merge_top_two();
                    events.push(event);
                }
            }
        }
        events
    }

    /// Merge the two top segments into one parent — the parent height is
    /// `max(left, right) + 1`: the balanced rule when the two children
    /// share a height (the eager policy's equal pair) and the skewed rule
    /// of the deferred folds and the final flush otherwise.
    fn merge_top_two(&mut self) -> MergeEvent {
        let n = self.stack.len();
        let right = self.stack.remove(n - 1);
        let left = self.stack.remove(n - 2);
        let height = left.height.max(right.height) + 1;
        let parent = Segment {
            start: left.start,
            end: right.end,
            height,
        };
        self.record_merge(parent.height);
        let event = MergeEvent {
            left,
            right,
            parent,
        };
        self.stack.push(parent);
        event
    }

    /// Count one merge at the parent's height.
    fn record_merge(&mut self, height: u32) {
        let index = height as usize;
        while self.merges_by_height.len() <= index {
            self.merges_by_height.push(0);
        }
        if let Some(slot) = self.merges_by_height.get_mut(index) {
            *slot += 1;
        }
        self.merges += 1;
        if height > self.max_height {
            self.max_height = height;
        }
    }
}

impl Default for IntervalScheduler {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use super::{IntervalScheduler, MergeEvent, MergePolicy, Segment};

    #[test]
    fn the_frontier_is_the_binary_expansion() {
        let mut scheduler = IntervalScheduler::new();
        for n in 1u64..=1024 {
            let _ = scheduler.push_leaf();
            let frontier = scheduler.frontier();
            // n's binary digits, largest bit first: one segment per set
            // bit, bottom (largest) first.
            let bits: Vec<u32> = (0..u64::BITS).filter(|b| n >> b & 1 == 1).collect();
            let mut bits = bits;
            bits.reverse();
            let heights: Vec<u32> = frontier.iter().map(|s| s.height).collect();
            assert_eq!(heights, bits, "frontier heights after {n} pushes");
            scheduler.check_binomial().unwrap();
        }
    }

    #[test]
    fn total_merges_are_pushes_minus_frontier() {
        let mut scheduler = IntervalScheduler::new();
        for _ in 0..100 {
            let _ = scheduler.push_leaf();
        }
        let metrics = scheduler.metrics();
        let frontier = metrics.open_segments as u64;
        assert_eq!(metrics.merges, 100 - frontier);
        assert_eq!(metrics.max_height, 6);
        // Merges at height h are n/2^h: 50 at 1, 25 at 2, 12 at 3, 1 at 6.
        assert_eq!(metrics.merges_at(1), 50);
        assert_eq!(metrics.merges_at(2), 25);
        assert_eq!(metrics.merges_at(3), 12);
        assert_eq!(metrics.merges_at(6), 1);
    }

    #[test]
    fn flush_leaves_one_root() {
        let mut scheduler = IntervalScheduler::new();
        for _ in 0..100 {
            let _ = scheduler.push_leaf();
        }
        // 100 = 0b1100100: three open segments, 97 merges behind them.
        assert_eq!(scheduler.metrics().open_segments, 3);
        let events = scheduler.flush_to_root();
        // The two remaining folds close the frontier into one root.
        assert_eq!(events.len(), 2);
        assert_eq!(scheduler.frontier().len(), 1);
        let root = scheduler.frontier()[0];
        assert_eq!((root.start, root.end), (0, 100));
        // Every merge but the last two is balanced; the flush's are skewed.
        assert_eq!(scheduler.metrics().merges, 99);
    }

    #[test]
    fn push_open_continues_and_settles() {
        let mut scheduler = IntervalScheduler::new();
        let adopted = Segment {
            start: 0,
            end: 4,
            height: 2,
        };
        let events = scheduler.push_open(adopted).unwrap();
        assert_eq!(events, [] as [MergeEvent; 0]);
        assert_eq!(scheduler.covered(), 4);
        // A leaf on top of a height-2 segment: no equal top pair, no fold.
        let leaf_events = scheduler.push_leaf();
        assert_eq!(leaf_events, [] as [MergeEvent; 0]);
        scheduler.check_invariants().unwrap();
        assert_eq!(scheduler.frontier().len(), 2);
        // An adopted height-0 segment beside the open height-0 leaf: the
        // equal top pair folds to height 1.
        let next = Segment {
            start: 5,
            end: 6,
            height: 0,
        };
        let first = scheduler.push_open(next).unwrap();
        assert_eq!(first.len(), 1);
        assert_eq!(scheduler.frontier().len(), 2);
        assert_eq!(scheduler.frontier()[1].height, 1);
        // An adopted height-1 segment folds against the height-1 below it,
        // and the parent folds against the adopted height-2: one root of
        // height 3.
        let last = Segment {
            start: 6,
            end: 7,
            height: 1,
        };
        let second = scheduler.push_open(last).unwrap();
        assert_eq!(second.len(), 2);
        assert_eq!(scheduler.frontier().len(), 1);
        assert_eq!(scheduler.frontier()[0].height, 3);
        assert_eq!(
            (scheduler.frontier()[0].start, scheduler.frontier()[0].end),
            (0, 7)
        );
        scheduler.check_invariants().unwrap();
    }

    #[test]
    fn a_gap_open_push_is_rejected() {
        let mut scheduler = IntervalScheduler::new();
        let stray = Segment {
            start: 3,
            end: 7,
            height: 1,
        };
        let rejected = scheduler.push_open(stray);
        assert!(rejected.is_err());
    }

    #[test]
    fn the_deferred_policy_holds_the_cap_and_covers() {
        let mut scheduler =
            IntervalScheduler::new_with_policy(MergePolicy::Deferred { max_open: 4 });
        for n in 1u64..=1024 {
            let _ = scheduler.push_leaf();
            scheduler.check_invariants().unwrap();
            assert!(scheduler.frontier().len() <= 4, "cap after {n} pushes");
            assert_eq!(scheduler.covered(), n);
        }
        // The deferred frontier is not the binary expansion: at 1024
        // pushes it holds four segments, not one.
        assert_eq!(scheduler.frontier().len(), 4);
        // The fold count for the standing frontier: merges = n − 4 here,
        // against the eager policy's n − 1 at the power of two.
        assert_eq!(scheduler.metrics().merges, 1024 - 4);
        // The deferred fold tree is skewed, not balanced: the tallest
        // segment grew one height per fold, so the height tracks the
        // merge count — the depth side of the retention-versus-depth
        // trade, measured.
        assert_eq!(scheduler.metrics().max_height, 1024 - 4);
    }

    #[test]
    fn the_deferred_policy_replays_deterministically() {
        let one = {
            let mut scheduler =
                IntervalScheduler::new_with_policy(MergePolicy::Deferred { max_open: 3 });
            for _ in 0..200 {
                let _ = scheduler.push_leaf();
            }
            scheduler.frontier().to_vec()
        };
        let other = {
            let mut scheduler =
                IntervalScheduler::new_with_policy(MergePolicy::Deferred { max_open: 3 });
            for _ in 0..200 {
                let _ = scheduler.push_leaf();
            }
            scheduler.frontier().to_vec()
        };
        assert_eq!(one, other);
        // A different cap is a different schedule.
        let wider = {
            let mut scheduler =
                IntervalScheduler::new_with_policy(MergePolicy::Deferred { max_open: 8 });
            for _ in 0..200 {
                let _ = scheduler.push_leaf();
            }
            scheduler.frontier().to_vec()
        };
        assert_ne!(one, wider);
    }

    #[test]
    fn the_deferred_policy_flushes_to_one_root() {
        let mut scheduler =
            IntervalScheduler::new_with_policy(MergePolicy::Deferred { max_open: 5 });
        for _ in 0..100 {
            let _ = scheduler.push_leaf();
        }
        let events = scheduler.flush_to_root();
        assert_eq!(scheduler.frontier().len(), 1);
        let root = scheduler.frontier()[0];
        assert_eq!((root.start, root.end), (0, 100));
        // The deferred frontier held five segments, so the flush closes
        // four of them behind.
        assert_eq!(events.len(), 4);
        scheduler.check_invariants().unwrap();
    }

    #[test]
    fn a_zero_cap_is_normalized_to_one() {
        let mut scheduler =
            IntervalScheduler::new_with_policy(MergePolicy::Deferred { max_open: 0 });
        for _ in 0..8 {
            let _ = scheduler.push_leaf();
        }
        // Every push beyond the first folds into the single standing
        // segment: the frontier holds one skewed segment.
        assert_eq!(scheduler.frontier().len(), 1);
        assert_eq!(scheduler.frontier()[0].height, 7);
        assert_eq!(scheduler.metrics().merges, 7);
        scheduler.check_invariants().unwrap();
    }
}
