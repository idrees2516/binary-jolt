use std::sync::Arc;

use binary_jolt_arith::{LOG_ROW_WORDS, MAX_CHUNKS};
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::continuation::Role;
use binary_jolt_verifier::preprocessing::VerifierPreprocessing;
use binary_jolt_verifier::statement::FamilyDescriptor;
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_verifier::whir::wire::WhirCommitment;
use binary_jolt_verifier::whir::WhirBits;
use thiserror::Error;

use crate::backend::bitz::{BitzError, BitzLayouts};
use crate::backend::{JointBatch, MemoryLayouts, ReduceLayouts, RouterLayouts};
use crate::device::advice::AdviceLayout;
use crate::device::expand::{ExpandLayout, StreamInputs};
use crate::device::schedule::router_cycles::ResidentProgram;
use crate::device::schedule::ScheduleError;
use crate::device::whir::snapshot::ContinuationSlots;
use crate::CapabilityMiss;

use super::mixed::{
    arena::Arena as MixedArena,
    declaration::{Cut as MixedCut, MixedPlan},
};
use super::{
    check_rule49_fit, ExpandRefusal, PlanError, Refusal, Rule49Bounds, Rule49Fit, Shape, Storage,
};

/// Continuation budget caps and transfer bounds.
pub const RAM25_SNAPSHOT_SLOT_BYTES: u64 = 1_428_959_232;
pub const ADVICE_SLOT_BYTES: u64 = 512 << 20;
pub const WARM_CONTROL_CAP_BYTES: u64 = 65_536;
pub const X_WARM_CONTROL_SHARE_BYTES: u64 = 4_096;
pub const WORKER_AUTH_BYTES: u64 = 32;
pub const MAX_SOURCE_COPY_NODES: usize = 6;
pub const MAX_CHECKPOINTS_PER_CUT: usize = 65_539;
pub const SOURCE_EXTENSION_BYTES: u64 = 224 << 20;

const FIRST_EXTERNAL_INGRESS_BOUND: u64 = 695_103_792;
const MIDDLE_EXTERNAL_INGRESS_BOUND: u64 = 688_818_032;
const LAST_EXTERNAL_INGRESS_BOUND: u64 = 481_014_360;

/// Aligned device bytes for one continuation snapshot slot of `2^log_words` words,
/// sized through the single [`ContinuationSlots`] placement owner.
pub fn snapshot_slot_bytes(log_words: u8) -> Result<u64, Refusal> {
    if !(5..=31).contains(&log_words) {
        return Err(Refusal::ContinuationSnapshotShape);
    }
    let shape = CheckedCommitShape::snapshot(BitsGeometry {
        log_rows: usize::from(log_words) - LOG_ROW_WORDS,
    })
    .map_err(|_| Refusal::ContinuationSnapshotShape)?;
    ContinuationSlots::slot_bytes(&shape).map_err(|_| Refusal::Overflow)
}

/// Aligned device bytes for one genesis advice slot sized through the single
/// [`AdviceRegion`] and [`ContinuationSlots`] owners.
pub fn advice_slot_bytes(region: AdviceRegion) -> Result<u64, Refusal> {
    let parameters = region.parameters().map_err(|_| Refusal::AdviceWhirShape)?;
    let shape = CheckedCommitShape::trace(region.geometry(), parameters, AdviceRegion::OPENING)
        .map_err(|_| Refusal::AdviceWhirShape)?;
    ContinuationSlots::slot_bytes(&shape).map_err(|_| Refusal::Overflow)
}

/// Scheduled WHIR identity bytes (`32 + 16 * commit_samples()`) for framed
/// untrusted advice, consuming [`AdviceRegion::schedule`] and
/// [`WhirCommitment::canonical_length`] directly.
pub fn advice_identity_bytes(region: AdviceRegion) -> Result<usize, Refusal> {
    let schedule = region.schedule().map_err(|_| Refusal::AdviceWhirShape)?;
    Ok(WhirCommitment::canonical_length(&schedule))
}

/// Scheduled WHIR identity bytes (`32 + 16 * commit_samples()`) for a snapshot
/// of `2^log_words` words, consuming [`WhirCommitment::canonical_length`].
pub fn snapshot_identity_bytes(log_words: u8) -> Result<usize, Refusal> {
    if !(5..=31).contains(&log_words) {
        return Err(Refusal::ContinuationSnapshotShape);
    }
    let schedule = Schedule::snapshot(usize::from(log_words) - LOG_ROW_WORDS)
        .map_err(|_| Refusal::ContinuationSnapshotShape)?;
    Ok(WhirCommitment::canonical_length(&schedule))
}

/// Combined identity-graph bytes transferred for one cut's newly committed
/// oracles. Incoming snapshot identities are reused without transfer; `Last`
/// has no identity graph.
pub fn scheduled_identity_bytes(
    role: Role,
    advice: Option<AdviceRegion>,
    outgoing_snapshot_log_words: Option<u8>,
) -> Result<usize, Refusal> {
    if role.has_input() && advice.is_some() {
        return Err(Refusal::AdviceWhirShape);
    }
    if role.has_output() != outgoing_snapshot_log_words.is_some() {
        return Err(Refusal::ContinuationSnapshotShape);
    }
    let advice = advice.map(advice_identity_bytes).transpose()?.unwrap_or(0);
    let snapshot = outgoing_snapshot_log_words
        .map(snapshot_identity_bytes)
        .transpose()?
        .unwrap_or(0);
    Ok(advice + snapshot)
}

/// Production external ingress ceiling for one cut role.
pub const fn role_external_ingress_bound(role: Role) -> u64 {
    match role {
        Role::Single | Role::First => FIRST_EXTERNAL_INGRESS_BOUND,
        Role::Middle => MIDDLE_EXTERNAL_INGRESS_BOUND,
        Role::Last => LAST_EXTERNAL_INGRESS_BOUND,
    }
}

/// Receipt from admitting a mixed continuation stream under the device fit check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamFitReceipt {
    pub cuts: usize,
    pub peak_bytes: u64,
    pub fit: Rule49Fit,
}

/// Validates a full mixed continuation stream against verifier joint admission,
/// the shared mixed arena, and the single device fit check, returning both the
/// stream fit receipt and the declared [`MixedPlan`] for `cuts[cut_index]`.
pub(crate) fn admit_mixed_stream_cut(
    pp: &VerifierPreprocessing<WhirBits>,
    cuts: &[MixedCut],
    cut_index: usize,
    bounds: Rule49Bounds,
) -> Result<(StreamFitReceipt, MixedPlan), ContinuationPlanError> {
    if cuts.is_empty() {
        return Err(ContinuationPlanError::NoCuts);
    }
    if cut_index >= cuts.len() {
        return Err(ContinuationPlanError::CutGeometry { index: cut_index });
    }
    let mut plans = Vec::with_capacity(cuts.len());
    for (index, cut) in cuts.iter().enumerate() {
        let plan = MixedPlan::declare(pp, cut)
            .map_err(|_| ContinuationPlanError::CutGeometry { index })?;
        plans.push(plan);
    }
    let peak_bytes =
        MixedArena::stream(&plans).map_err(|_| ContinuationPlanError::CutGeometry {
            index: plans.len() - 1,
        })?;
    let fit = check_rule49_fit(peak_bytes, bounds)?;
    let selected = plans.swap_remove(cut_index);
    Ok((
        StreamFitReceipt {
            cuts: cuts.len(),
            peak_bytes,
            fit,
        },
        selected,
    ))
}

/// Validates a full mixed continuation stream against verifier joint admission,
/// the shared mixed arena, and the single device fit check.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "consumed by mixed stream budget tests")
)]
pub(crate) fn admit_mixed_stream(
    pp: &VerifierPreprocessing<WhirBits>,
    cuts: &[MixedCut],
    bounds: Rule49Bounds,
) -> Result<StreamFitReceipt, ContinuationPlanError> {
    admit_mixed_stream_cut(pp, cuts, 0, bounds).map(|(receipt, _)| receipt)
}

#[derive(Debug, Error)]
pub enum ContinuationPlanError {
    #[error(transparent)]
    Capability(#[from] CapabilityMiss),
    #[error("a continuation shape requires at least one cut")]
    NoCuts,
    #[error("continuation cut {index} disagrees with the stream or commitment geometry")]
    CutGeometry { index: usize },
    #[error("cannot plan live cut {index}: {reason}")]
    StreamCut { index: usize, reason: String },
    #[error(
        "continuation cuts {first} and {second} require different layouts for the same families"
    )]
    AmbiguousCut { first: usize, second: usize },
    #[error(transparent)]
    Capacity(#[from] Refusal),
    #[error(transparent)]
    Expand(#[from] ExpandRefusal),
    #[error(transparent)]
    Plan(#[from] PlanError),
    #[error(transparent)]
    Schedule(#[from] ScheduleError),
    #[error(transparent)]
    Bitz(#[from] BitzError),
}

#[derive(Debug)]
pub(super) struct ContinuationLayouts {
    pub(super) outer_products: Option<Arc<JointBatch>>,
    pub(super) families: FamilyDescriptor,
    pub(super) memory: MemoryLayouts,
    pub(super) routers: RouterLayouts,
    pub(super) reduce: ReduceLayouts,
    pub(super) bitz: Option<BitzLayouts>,
}

impl Shape {
    fn continuation_cut(&self, families: &FamilyDescriptor) -> Option<&ContinuationLayouts> {
        self.continuation_cuts
            .iter()
            .find(|cut| &cut.families == families)
    }

    pub(crate) fn outer_products_for(&self, families: &FamilyDescriptor) -> Option<&JointBatch> {
        match self.continuation_cut(families) {
            Some(cut) => cut.outer_products.as_deref(),
            None => self.outer_products.as_deref(),
        }
    }

    pub(crate) fn memory_layouts_for(&self, families: &FamilyDescriptor) -> &MemoryLayouts {
        self.continuation_cut(families)
            .map_or(self.memory_layouts(), |cut| &cut.memory)
    }

    pub(crate) fn continuation_memory_layouts(&self) -> impl Iterator<Item = &MemoryLayouts> {
        self.continuation_cuts.iter().map(|cut| &cut.memory)
    }

    pub(crate) fn router_layouts_for(&self, families: &FamilyDescriptor) -> &RouterLayouts {
        self.continuation_cut(families)
            .map_or(self.router_layouts(), |cut| &cut.routers)
    }

    pub(crate) fn reduce_layouts_for(&self, families: &FamilyDescriptor) -> &ReduceLayouts {
        self.continuation_cut(families)
            .map_or(self.reduce_layouts(), |cut| &cut.reduce)
    }

    pub(crate) fn has_reduce_cycles(&self) -> bool {
        self.reduce.cycles.is_some() || !self.continuation_cuts.is_empty()
    }

    pub(crate) fn bitz_layouts_for(&self, families: &FamilyDescriptor) -> Option<&BitzLayouts> {
        if let Some(cut) = self.continuation_cut(families) {
            cut.bitz.as_ref()
        } else {
            self.bitz_layouts()
        }
    }

    pub(crate) fn router_programs(&self) -> impl Iterator<Item = &Arc<ResidentProgram>> {
        self.continuation_cuts
            .iter()
            .filter_map(|cut| Some(&cut.routers.cycles.as_ref()?.program))
    }

    pub(crate) fn stream_inputs(&self) -> Option<StreamInputs> {
        let program = self.router_programs().next().or_else(|| {
            self.release
                .is_some()
                .then(|| self.routers.cycles.as_ref().map(|cycles| &cycles.program))
                .flatten()
        })?;
        Some(StreamInputs::new(program.shared_rows(), program.origin()))
    }

    pub(crate) fn expand_layout_for(&self, _families: &FamilyDescriptor) -> Option<&ExpandLayout> {
        self.expand_layout()
    }

    pub(crate) fn has_bitz_layouts(&self) -> bool {
        self.bitz_layouts().is_some() || self.continuation_cuts.iter().any(|cut| cut.bitz.is_some())
    }

    /// Declares one resident genesis advice oracle and its reduction scratch.
    pub fn continuation_advice(&mut self, region: AdviceRegion) -> Result<(), Refusal> {
        if self.continuation_advice.is_some() {
            return Err(Refusal::AdviceWhirDeclared);
        }
        self.continuation_advice =
            Some(self.declaring(|shape| AdviceLayout::declare(shape, region))?);
        Ok(())
    }

    pub(crate) fn advice_layout(&self) -> Option<&AdviceLayout> {
        self.continuation_advice.as_ref()
    }

    /// Reserves snapshot slots for streaming continuations. Three slots cover
    /// the incoming cut, the outgoing cut and the certificate worker. The
    /// producer waits at a cut only when a certificate can release a slot.
    pub fn continuation_snapshots(
        &mut self,
        max_log_words: u8,
        slots: usize,
    ) -> Result<(), Refusal> {
        if !(3..=MAX_CHUNKS).contains(&slots) {
            return Err(Refusal::ContinuationSnapshotShape);
        }
        self.declare_snapshots(max_log_words, slots)
    }

    pub(crate) fn release_snapshot_slot(max_log_words: u8) -> Result<Self, Refusal> {
        let mut shape = Self::new(0, 1, Vec::new());
        shape.storage = Storage::Oracles;
        shape.declare_snapshots(max_log_words, 1)?;
        Ok(shape)
    }

    pub(crate) fn declare_snapshots(
        &mut self,
        max_log_words: u8,
        slots: usize,
    ) -> Result<(), Refusal> {
        if self.continuation_snapshots.is_some() {
            return Err(Refusal::ContinuationSnapshotsDeclared);
        }
        if !(5..=31).contains(&max_log_words) || !(1..=MAX_CHUNKS).contains(&slots) {
            return Err(Refusal::ContinuationSnapshotShape);
        }
        let shape = CheckedCommitShape::snapshot(BitsGeometry {
            log_rows: usize::from(max_log_words) - LOG_ROW_WORDS,
        })
        .map_err(|_| Refusal::ContinuationSnapshotShape)?;
        self.continuation_snapshots = Some(ContinuationSlots::declare(self, &shape, slots)?);
        Ok(())
    }

    pub(crate) fn continuation_snapshot_slots(&self) -> Option<&ContinuationSlots> {
        self.continuation_snapshots.as_ref()
    }
}
