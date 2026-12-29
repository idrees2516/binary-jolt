use std::sync::Arc;

use binary_jolt_arith::{LOG_ROW_WORDS, MAX_CHUNKS};
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::statement::FamilyDescriptor;
use thiserror::Error;

use crate::backend::bitz::{BitzError, BitzLayouts};
use crate::backend::{JointBatch, MemoryLayouts, ReduceLayouts, RouterLayouts};
use crate::device::advice::AdviceLayout;
use crate::device::expand::{ExpandLayout, StreamInputs};
#[cfg(feature = "cuda")]
use crate::device::plan::TableId;
use crate::device::schedule::router_cycles::ResidentProgram;
use crate::device::schedule::ScheduleError;
use crate::device::whir::snapshot::ContinuationSlots;
use crate::CapabilityMiss;

use super::{ExpandRefusal, PlanError, Refusal, Shape, Storage};

/// Continuation budget caps and transfer bounds.
pub const RAM25_SNAPSHOT_SLOT_BYTES: u64 = 1_428_959_232;
pub const WORKER_AUTH_BYTES: u64 = 32;
pub const MAX_CHECKPOINTS_PER_CUT: usize = 65_539;

#[derive(Debug, Error)]
pub enum ContinuationPlanError {
    #[error(transparent)]
    Capability(#[from] CapabilityMiss),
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
    #[cfg(feature = "cuda")]
    pub(super) keccak: Option<(TableId<u8>, usize)>,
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

    #[cfg(feature = "cuda")]
    pub(crate) fn keccak_for(&self, families: &FamilyDescriptor) -> Option<(TableId<u8>, usize)> {
        match self.continuation_cut(families) {
            Some(cut) => cut.keccak,
            None => self.keccak,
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
