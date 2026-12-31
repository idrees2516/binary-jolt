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
//! The cost the mirroring pays is the binary counter's own: a member
//! rides one walk per carry it passes, so the streamed walk work is a
//! `log₂ n` factor over the one-shot batch of the same members. The
//! scheduler oracle — a [`DeterministicIvc`] over a static digest source,
//! the reference algebra — runs beside the lane's proofs with a
//! [`AggFoldHook`] counting its folds, and the two structures are checked
//! to agree after every push: the lane's standing batch count equals the
//! scheduler's frontier length, the lane's merges equal the scheduler's
//! folds.
//!
//! The member tables stay host-side — the re-prove needs them, the
//! discipline the Guan compiler's own host material carries: pending
//! prover material never serializes, only the standing proofs do.

use std::sync::{Arc, Mutex};

use binary_jolt_guan::{
    canary_from_seed, DeterministicIvc, FoldHook, FoldReceipt, MergeEvent, SeededDigestSource,
};
use binary_jolt_twist::F128;

use crate::aggregate::{self, AggregateProof, Mode, ProveError};
use crate::statement::{AggParams, AggregateStatement};

/// The scheduler oracle's domain label.
pub const SCHEDULER_DOMAIN: &[u8] = b"binary-jolt-aggproof/frontier/v1";

/// The scheduler oracle's canary seed.
pub const SCHEDULER_CANARY: u8 = 0xA9;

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
    mode: Mode,
    source: SeededDigestSource,
    chain: DeterministicIvc<SeededDigestSource>,
    scheduler_metrics: Arc<Mutex<FoldMetrics>>,
    slot: Vec<Option<FrontierBatch>>,
    tables: Vec<Vec<F128>>,
    points: Vec<Vec<F128>>,
    values: Vec<F128>,
    pushes: u64,
    batch_proves: u64,
    walked_members: u64,
}

impl StreamingAggregator {
    /// The aggregator of one stream: every batch proves under `params` in
    /// `mode`, and the scheduler oracle runs beside under `scheduler_seed`.
    #[must_use]
    pub fn new(params: AggParams, scheduler_seed: [u8; 32], mode: Mode) -> Self {
        let source = SeededDigestSource::new(scheduler_seed);
        let scheduler_metrics = Arc::new(Mutex::new(FoldMetrics::default()));
        let chain = DeterministicIvc::new(
            SCHEDULER_DOMAIN,
            source.seed(),
            canary_from_seed(SCHEDULER_CANARY),
        )
        .with_hook(Box::new(AggFoldHook::new(Arc::clone(&scheduler_metrics))));
        Self {
            params,
            mode,
            source,
            chain,
            scheduler_metrics,
            slot: Vec::new(),
            tables: Vec::new(),
            points: Vec::new(),
            values: Vec::new(),
            pushes: 0,
            batch_proves: 0,
            walked_members: 0,
        }
    }

    /// Pushes one member: the singleton batch proves, then the carries —
    /// two equal-height batches standing — re-prove the unions one level
    /// up, mirroring the scheduler's folds.
    ///
    /// # Errors
    /// Returns [`ProveError`] when the batch prove rejects the member — a
    /// claimed value that is not its table's true evaluation — or when the
    /// scheduler oracle rejects the push, which a static source cannot
    /// cause.
    pub fn push(&mut self, table: Vec<F128>, point: Vec<F128>, value: F128) -> Result<(), ProveError> {
        let index = self.tables.len();
        self.tables.push(table);
        self.points.push(point);
        self.values.push(value);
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
            standing_batches: self.standing_batches(),
            standing_members: self.slot.iter().flatten().map(|b| b.indices.len()).sum(),
            batch_proves: self.batch_proves,
            walked_members: self.walked_members,
            scheduler,
        }
    }

    /// Proves the batch over `indices` under the stream's parameters.
    fn prove_batch(&mut self, indices: &[usize]) -> Result<FrontierBatch, ProveError> {
        let tables: Vec<&[F128]> = indices
            .iter()
            .filter_map(|&index| self.tables.get(index))
            .map(Vec::as_slice)
            .collect();
        let points: Vec<&[F128]> = indices
            .iter()
            .filter_map(|&index| self.points.get(index))
            .map(Vec::as_slice)
            .collect();
        let values: Vec<F128> = indices
            .iter()
            .filter_map(|&index| self.values.get(index).copied())
            .collect();
        let outcome = aggregate::prove(self.mode, &tables, &points, &values, &self.params)?;
        self.batch_proves += 1;
        self.walked_members += indices.len() as u64;
        Ok(FrontierBatch {
            indices: indices.to_vec(),
            statement: outcome.statement,
            proof: outcome.proof,
        })
    }
}
