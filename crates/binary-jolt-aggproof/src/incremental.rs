//! The streaming aggregator: members arrive one at a time, the Guan
//! interval-merging scheduler owns the batch structure, and the lane's
//! proofs mirror its frontier.
//!
//! The scheduler's law is the binary expansion of the push count: every
//! increment is one unit interval, equal-height adjacent segments fold the
//! moment both stand, and the frontier stays the push count's binary
//! expansion — at most `⌊log₂ n⌋ + 1` open segments. This lane mirrors
//! the same law with real proofs: a push proves the member's singleton
//! batch, and every carry — two equal-height batches standing — re-proves
//! the union as one batch one level up, exactly the fold the scheduler
//! performs on its segments. The standing frontier is then one complete
//! aggregate proof per set bit of the push count, and at a power-of-two
//! count the single standing proof *is* the one-shot compact aggregate.
//!
//! The cost the mirroring pays is the binary counter's own: a member rides
//! one walk per carry it passes, so the streamed walk work is a `log₂ n`
//! factor over the one-shot batch of the same members. The scheduler
//! oracle — a [`DeterministicIvc`] over a static digest source, the
//! reference algebra — runs beside the lane's proofs with an
//! [`AggFoldHook`] counting its folds, and the two structures are checked
//! to agree after every push: the lane's standing batch count equals the
//! scheduler's frontier length, the lane's merges equal the scheduler's
//! folds.
//!
//! The members stay host-side — the re-prove needs them, the discipline
//! the Guan compiler's own host material carries: pending prover material
//! never serializes, only the standing proofs do.

use std::sync::{Arc, Mutex};

use binary_jolt_guan::{
    canary_from_seed, DeterministicIvc, FoldHook, FoldReceipt, MergeEvent, SeededDigestSource,
};

use crate::aggregate::{self, AggregateProof, Mode, ProveError};
use crate::profile::{Member, Profile};
use crate::statement::{AggParams, AggregateStatement};

/// The scheduler oracle's domain label.
pub const SCHEDULER_DOMAIN: &[u8] = b"binary-jolt-aggproof/frontier/v2";

/// The scheduler oracle's canary seed.
pub const SCHEDULER_CANARY: u64 = 0xA9;

/// The scheduler's fold accounting, shared between the hook and the
/// aggregator's metrics reader.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FoldMetrics {
    /// The folds the scheduler performed.
    pub folds: u64,
    /// The tallest parent height observed.
    pub tallest: u32,
}

/// The lane's fold hook: observes every scheduler fold through a shared
/// counter, so the aggregator reads the oracle's accounting without
/// touching the driver's hot path.
#[derive(Clone, Debug)]
pub struct AggFoldHook {
    shared: Arc<Mutex<FoldMetrics>>,
}

impl AggFoldHook {
    /// The hook sharing `metrics`.
    #[must_use]
    pub fn new(shared: Arc<Mutex<FoldMetrics>>) -> Self {
        Self { shared }
    }
}

impl FoldHook for AggFoldHook {
    fn on_fold(&mut self, event: &MergeEvent, _receipt: &FoldReceipt) {
        // A poisoned lock cannot happen — no panic holds this guard — and
        // a skipped count on an impossible poison is the safe direction.
        if let Ok(mut metrics) = self.shared.lock() {
            metrics.folds += 1;
            if event.parent.height > metrics.tallest {
                metrics.tallest = event.parent.height;
            }
        }
    }
}

/// One standing frontier batch: the members it covers, the statement, and
/// the aggregate proof.
#[derive(Clone, Debug)]
pub struct FrontierBatch {
    /// The members' host-side indices, in proof order.
    pub indices: Vec<usize>,
    /// The batch's statement.
    pub statement: AggregateStatement,
    /// The batch's proof.
    pub proof: AggregateProof,
}

/// The streaming aggregator's counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Metrics {
    /// The members pushed.
    pub pushes: u64,
    /// The members retained host-side for the carries' re-proves.
    pub retained_members: usize,
    /// The standing frontier batches.
    pub standing_batches: usize,
    /// The members the standing frontier covers.
    pub standing_members: usize,
    /// The batch proves the lane performed (singletons and merges).
    pub batch_proves: u64,
    /// The member-walks those proves spanned — the streamed work ledger.
    pub walked_members: u64,
    /// The scheduler oracle's fold accounting.
    pub scheduler: FoldMetrics,
}

/// The streaming aggregator: the Guan scheduler's frontier law with the
/// aggregate lane's proofs riding it.
#[derive(Debug)]
pub struct StreamingAggregator {
    params: AggParams,
    profile: Profile,
    mode: Mode,
    source: SeededDigestSource,
    chain: DeterministicIvc,
    scheduler_metrics: Arc<Mutex<FoldMetrics>>,
    slot: Vec<Option<FrontierBatch>>,
    members: Vec<Member>,
    pushes: u64,
    batch_proves: u64,
    walked_members: u64,
}

impl StreamingAggregator {
    /// The aggregator of one stream: every batch proves under `params`
    /// and `profile` in `mode`, and the scheduler oracle runs beside under
    /// `scheduler_seed`.
    ///
    /// # Errors
    /// Returns [`ProveError::Shape`] when the profile is not batchable.
    pub fn new(
        params: AggParams,
        profile: Profile,
        scheduler_seed: [u8; 32],
        mode: Mode,
    ) -> Result<Self, ProveError> {
        profile.check_shape()?;
        let source = SeededDigestSource::new(scheduler_seed);
        let scheduler_metrics = Arc::new(Mutex::new(FoldMetrics::default()));
        let chain = DeterministicIvc::new(
            SCHEDULER_DOMAIN,
            source.seed(),
            canary_from_seed(SCHEDULER_CANARY),
        )
        .with_hook(Box::new(AggFoldHook::new(Arc::clone(&scheduler_metrics))));
        Ok(Self {
            params,
            profile,
            mode,
            source,
            chain,
            scheduler_metrics,
            slot: Vec::new(),
            members: Vec::new(),
            pushes: 0,
            batch_proves: 0,
            walked_members: 0,
        })
    }

    /// Pushes one member: the singleton batch proves, then the carries —
    /// two equal-height batches standing — re-prove the unions one level
    /// up, mirroring the scheduler's folds.
    ///
    /// # Errors
    /// Returns [`ProveError`] when the member does not carry the profile's
    /// shape, its residuals do not vanish or its claims are not true
    /// evaluations, or when the scheduler oracle rejects the push, which a
    /// static source cannot cause.
    pub fn push(&mut self, member: Member) -> Result<(), ProveError> {
        member.check_shape(&self.profile)?;
        let index = self.members.len();
        self.members.push(member);
        let _ = self
            .chain
            .push(&self.source)
            .map_err(|_| ProveError::Scheduler)?;
        self.pushes += 1;

        let mut batch = self.prove_batch(&[index])?;
        let mut level = 0;
        loop {
            let standing = self.slot.get(level).and_then(Option::as_ref);
            match standing {
                Some(existing) => {
                    // The carry: the standing batch and the incoming batch
                    // cover the same member count — the fold's two equal
                    // segments — and re-prove as one union batch.
                    let existing = existing.clone();
                    let mut indices = existing.indices;
                    indices.extend_from_slice(&batch.indices);
                    if let Some(slot) = self.slot.get_mut(level) {
                        *slot = None;
                    }
                    batch = self.prove_batch(&indices)?;
                    level += 1;
                }
                None => {
                    if self.slot.len() == level {
                        self.slot.push(None);
                    }
                    self.slot[level] = Some(batch);
                    break;
                }
            }
        }
        Ok(())
    }

    /// The standing frontier: one complete batch per set bit of the push
    /// count, in level order.
    #[must_use]
    pub fn frontier(&self) -> Vec<FrontierBatch> {
        self.slot.iter().flatten().cloned().collect()
    }

    /// Whether the lane's frontier structure agrees with the scheduler
    /// oracle's: the standing batch count equals the oracle's frontier
    /// length. The structure law is the scheduler's; a disagreement is a
    /// lane bug.
    #[must_use]
    pub fn scheduler_agrees(&self) -> bool {
        self.standing_batches() == self.chain.frontier().len()
    }

    /// The standing batch count.
    fn standing_batches(&self) -> usize {
        self.slot.iter().flatten().count()
    }

    /// The aggregator's counters.
    #[must_use]
    pub fn metrics(&self) -> Metrics {
        let scheduler = self
            .scheduler_metrics
            .lock()
            .map(|metrics| *metrics)
            .unwrap_or_default();
        Metrics {
            pushes: self.pushes,
            retained_members: self.members.len(),
            standing_batches: self.standing_batches(),
            standing_members: self.slot.iter().flatten().map(|b| b.indices.len()).sum(),
            batch_proves: self.batch_proves,
            walked_members: self.walked_members,
            scheduler,
        }
    }

    /// Proves the batch over `indices` under the stream's parameters.
    fn prove_batch(&mut self, indices: &[usize]) -> Result<FrontierBatch, ProveError> {
        let members: Vec<Member> = indices
            .iter()
            .filter_map(|&index| self.members.get(index).cloned())
            .collect();
        if members.len() != indices.len() {
            return Err(ProveError::Shape);
        }
        let outcome = aggregate::prove(self.mode, &self.profile, &members, &self.params)?;
        self.batch_proves += 1;
        self.walked_members += indices.len() as u64;
        Ok(FrontierBatch {
            indices: indices.to_vec(),
            statement: outcome.statement,
            proof: outcome.proof,
        })
    }
}
