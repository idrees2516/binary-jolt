//! The interval-merging IVC scheduler (Part 2A/2B).
//!
//! The compiler of Guan's Theorem 5.1 (ePrint 2026/3552): a
//! time-AND-space-efficient interval prover becomes an anytime IVC for
//! deterministic computations. At every step `t` the scheduler:
//!
//! 1. advances every unfinished interval prover from its saved
//!    configuration, spending a fixed per-step work budget;
//! 2. for each power of two `N >= 2` dividing `t` (and `N <= 2^cap_log`
//!    when capped), starts a new prover for `(t - N, t]`;
//! 3. when a run completes, its interval becomes ready and replaces the
//!    shorter intervals it covers (the online merge).
//!
//! **Host-only pending state (guardrail G4):** the unfinished runs'
//! configurations live in [`IntervalProver::Pending`] and are never
//! serialized into any proof artifact. The type carries no `Serialize`
//! impl by design, and the proof encoder (Phase 4) accepts only ready
//! artifacts. The negative compile-time assertion lands with the serde
//! seam; until then the invariant is enforced by construction.
//!
//! The verifier's anytime view is [`Scheduler::verifiable`]: the maximal
//! ready partition of `(0, t]` with each ready interval's proof, plus the
//! single-step tail the verifier evaluates directly — `O(log t)` calls, or
//! `O(t / 2^cap_log + cap_log)` when capped. With the paper's budget of
//! two work units per step, a rung of length `N` started at its end
//! finishes exactly at its readiness step `end + N/2`.

use crate::ivc::interval::{capped_partition, ready_partition, Interval};
use std::collections::BTreeMap;

/// The pluggable interval prover (Part 2B): the SHA-256/Keccak GKR
/// provers implement this behind the cached/low-memory mode selector.
pub trait IntervalProver {
    /// The host-only continuation state of an unfinished proof run.
    /// Never serialized; never part of a proof artifact.
    type Pending;

    /// The ready proof artifact for one interval; this is what the
    /// verifier consumes and what a proof serializes.
    type Proof;

    /// Begins proving the interval `(start, end]`.
    fn start(&mut self, interval: Interval) -> Self::Pending;

    /// Advances a pending configuration by one work unit; `true` when the
    /// proof is complete.
    fn advance(&mut self, pending: &mut Self::Pending) -> bool;

    /// Consumes a finished configuration and produces the proof artifact.
    fn finish(&mut self, pending: Self::Pending) -> Self::Proof;
}

/// One step's outcome: the anytime view after the step.
#[derive(Clone, Debug)]
pub struct StepView<'a, P: IntervalProver> {
    /// The step just executed.
    pub step: usize,
    /// The maximal ready intervals covering `(0, step]`, with proofs.
    pub ready: Vec<(Interval, &'a P::Proof)>,
    /// The single-step tail the verifier evaluates directly.
    pub tail: Vec<Interval>,
}

/// The Bentley–Saxe scheduler over a pluggable interval prover.
pub struct Scheduler<P: IntervalProver> {
    prover: P,
    /// Unfinished interval runs: host-only state, never serialized.
    pending: Vec<(Interval, P::Pending)>,
    /// Ready proofs by interval.
    ready: BTreeMap<Interval, P::Proof>,
    /// The log2 of the maximum interval length, if capped.
    cap_log: Option<usize>,
    /// Per-step budget of prover work units per pending run.
    work_units_per_step: usize,
}

impl<P: IntervalProver> Scheduler<P> {
    /// An uncapped scheduler: `O(log t)` verifier calls, RAM `B(t)`.
    pub fn new(prover: P) -> Self {
        Self {
            prover,
            pending: Vec::new(),
            ready: BTreeMap::new(),
            cap_log: None,
            work_units_per_step: 2,
        }
    }

    /// A K-capped scheduler: interval lengths stay at or below
    /// `2^cap_log`, keeping peak RAM flat at `B(2^cap_log)`.
    pub fn with_cap(prover: P, cap_log: usize) -> Self {
        Self {
            prover,
            pending: Vec::new(),
            ready: BTreeMap::new(),
            cap_log: Some(cap_log),
            work_units_per_step: 2,
        }
    }

    /// Sets the per-step work budget per pending run (the compiler's
    /// `2 B(N)` rule; the default is 2 units per step).
    pub fn with_work_units(mut self, units: usize) -> Self {
        self.work_units_per_step = units.max(1);
        self
    }

    /// The number of unfinished runs (all host-only state).
    pub fn pending_count(&self) -> usize {
        self.pending.len()
    }

    /// The largest pending interval length, for RAM accounting.
    pub fn largest_pending(&self) -> Option<usize> {
        self.pending.iter().map(|(interval, _)| interval.len()).max()
    }

    /// Runs one step of the computation and returns the anytime view.
    ///
    /// `t` is the step just executed (one-based: the first call passes
    /// `t = 1`).
    pub fn step(&mut self, t: usize) -> StepView<'_, P> {
        // Advance every pending run by the budget; collect completions.
        let mut still_pending = Vec::with_capacity(self.pending.len());
        let mut completed: Vec<(Interval, P::Pending)> = Vec::new();
        for (interval, mut pending) in std::mem::take(&mut self.pending) {
            let mut done = false;
            for _ in 0..self.work_units_per_step {
                if self.prover.advance(&mut pending) {
                    done = true;
                    break;
                }
            }
            if done {
                completed.push((interval, pending));
            } else {
                still_pending.push((interval, pending));
            }
        }
        self.pending = still_pending;

        // Start a run for each power-of-two rung dividing t, under the
        // cap. The first call (t = 1) starts nothing: step 1 is a
        // length-one interval the verifier checks directly.
        let mut rung = 2usize;
        while rung <= t && rung <= usize::MAX / 2 {
            if t % rung == 0 && self.under_cap(rung) {
                let interval = Interval::new(t - rung, t);
                let pending = self.prover.start(interval);
                self.pending.push((interval, pending));
            }
            rung *= 2;
        }

        // Finish the completed runs and retire the intervals they cover.
        for (interval, pending) in completed {
            let proof = self.prover.finish(pending);
            self.ready.insert(interval, proof);
        }
        self.retire_covered(t);

        self.verifiable(t)
    }

    /// The verifier's anytime view at step `t` without running a step.
    pub fn verifiable(&self, t: usize) -> StepView<'_, P> {
        let partition = self.partition_for(t);
        StepView {
            step: t,
            ready: partition
                .iter()
                .filter_map(|interval| {
                    self.ready
                        .get(interval)
                        .map(|proof| (*interval, proof))
                })
                .collect(),
            tail: partition
                .into_iter()
                .filter(|interval| interval.len() == 1)
                .collect(),
        }
    }

    /// Whether a rung's interval fits under the cap.
    fn under_cap(&self, rung: usize) -> bool {
        match self.cap_log {
            Some(cap_log) => rung <= 1usize << cap_log,
            None => true,
        }
    }

    /// The partition the verifier sees at step `t`.
    fn partition_for(&self, t: usize) -> Vec<Interval> {
        match self.cap_log {
            Some(cap_log) => capped_partition(t, cap_log),
            None => ready_partition(t),
        }
    }

    /// Drops ready proofs whose intervals a longer ready interval covers.
    fn retire_covered(&mut self, t: usize) {
        let keep: Vec<Interval> = self
            .partition_for(t)
            .into_iter()
            .filter(|interval| interval.len() > 1)
            .collect();
        let covered: Vec<Interval> = self
            .ready
            .keys()
            .copied()
            .filter(|ready_interval| ready_interval.len() > 1 && !keep.contains(ready_interval))
            .collect();
        for interval in covered {
            self.ready.remove(&interval);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{IntervalProver, Scheduler};
    use crate::ivc::interval::{capped_partition, ready_partition, Interval};

    /// A deterministic mock interval prover: `len(interval)` work units,
    /// counting starts, advances, and finishes.
    #[derive(Default)]
    struct MockProver {
        starts: Vec<usize>,
        advances: usize,
        finishes: usize,
    }

    impl MockProver {
        fn cost(interval: Interval) -> usize {
            interval.len()
        }
    }

    impl IntervalProver for MockProver {
        type Pending = usize;

        type Proof = usize;

        fn start(&mut self, interval: Interval) -> Self::Pending {
            self.starts.push(interval.len());
            Self::cost(interval)
        }

        fn advance(&mut self, pending: &mut Self::Pending) -> bool {
            self.advances += 1;
            *pending = pending.saturating_sub(1);
            *pending == 0
        }

        fn finish(&mut self, pending: Self::Pending) -> Self::Proof {
            self.finishes += 1;
            // The mock returns the interval's remaining work, which is 0
            // for finished runs; identify by the starts log instead.
            let _ = pending;
            self.starts.len()
        }
    }

    #[test]
    fn every_step_yields_a_complete_verifiable_view() {
        // The anytime property: after every step, the ready intervals
        // plus the direct tail cover (0, t] exactly, with no overlaps.
        let mut scheduler = Scheduler::new(MockProver::default());
        for t in 1..64 {
            let view = scheduler.step(t);
            let mut covered = vec![false; t];
            for (interval, _proof) in view.ready {
                assert!(interval.len() > 1, "t = {t}: units belong to the tail");
                for step in (interval.start + 1)..=interval.end {
                    assert!(!covered[step - 1], "double cover at {step}");
                    covered[step - 1] = true;
                }
            }
            for interval in view.tail {
                assert_eq!(interval.len(), 1);
                assert!(!covered[interval.end - 1]);
                covered[interval.end - 1] = true;
            }
            assert!(covered.iter().all(|c| *c), "step {t} uncovered");
        }
    }

    #[test]
    fn the_scheduler_proves_every_partition_interval() {
        // Every multi-step interval of the ready partition carries a
        // proof at the step it appears (the rungs and the 2-unit budget
        // line up with the readiness rule).
        let mut scheduler = Scheduler::new(MockProver::default());
        for t in 1..48 {
            let view = scheduler.step(t);
            let partition = ready_partition(t);
            let with_proofs: Vec<Interval> = view.ready.iter().map(|(i, _)| *i).collect();
            for interval in partition.iter().copied().filter(|i| i.len() > 1) {
                assert!(
                    with_proofs.contains(&interval),
                    "t = {t}: {interval:?} has no proof"
                );
            }
        }
    }

    #[test]
    fn capped_runs_stay_flat_and_bounded() {
        // With cap_log 3, no rung exceeds 8 and the pending count stays
        // at one rung per level plus the tail: flat RAM across a long
        // execution.
        let mut scheduler = Scheduler::with_cap(MockProver::default(), 3);
        for t in 1..256 {
            scheduler.step(t);
            assert!(
                scheduler.largest_pending().unwrap_or(0) <= 8,
                "t = {t}: pending exceeds the cap"
            );
            assert!(
                scheduler.pending_count() <= 4,
                "t = {t}: {} pending runs",
                scheduler.pending_count()
            );
        }
    }

    #[test]
    fn capped_partition_intervals_carry_proofs() {
        let mut scheduler = Scheduler::with_cap(MockProver::default(), 2);
        for t in 1..64 {
            let view = scheduler.step(t);
            let partition = capped_partition(t, 2);
            let with_proofs: Vec<Interval> = view.ready.iter().map(|(i, _)| *i).collect();
            for interval in partition.iter().copied().filter(|i| i.len() > 1) {
                assert!(
                    with_proofs.contains(&interval),
                    "t = {t}: {interval:?} has no proof"
                );
            }
        }
    }

    #[test]
    fn a_rung_finishes_within_its_readiness_window() {
        // The 2 B(N) rule: the length-8 rung started at t = 8 finishes
        // by t = 8 + 8/2 = 12 (8 units of work over 4 steps at 2 each).
        let mut scheduler = Scheduler::new(MockProver::default());
        for t in 1..=11 {
            scheduler.step(t);
        }
        // The last advance (step 12's) is what completes the rung: run
        // step 12 before asking for its view.
        scheduler.step(12);
        assert!(
            scheduler.verifiable(12).ready.iter().any(|(interval, _)| interval.len() == 8),
            "the 8-rung proof should be ready at step 12"
        );
        assert!(
            !scheduler
                .verifiable(11)
                .ready
                .iter()
                .any(|(interval, _)| interval.len() == 8),
            "the 8-rung proof should not be ready at step 11"
        );
    }

    #[test]
    fn single_step_tail_is_checked_directly() {
        // At t = 6 the view is the 1-4 proof plus steps 5 and 6 — the
        // paper's Figure 1 row.
        let mut scheduler = Scheduler::new(MockProver::default());
        for t in 1..6 {
            scheduler.step(t);
        }
        let view = scheduler.step(6);
        assert_eq!(
            view.ready.iter().map(|(i, _)| *i).collect::<Vec<_>>(),
            vec![Interval::new(0, 4)]
        );
        assert_eq!(view.tail, vec![Interval::new(4, 5), Interval::new(5, 6)]);
    }
}
