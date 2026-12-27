//! Strict release generation tracking, positive device completion checks,
//! and resident WHIR close enforcement.

use std::collections::BTreeSet;
use std::sync::PoisonError;

use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_verifier::statement::FamilyDescriptor;

#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
use super::bitz::shared::Completed;
use super::bitz::{AbsenceReceipt, BridgeExit, RegistrationReceipt};
use super::{device, CudaSession};
use crate::device::whir::FoldedWhirError;
use crate::CapabilityMiss;

/// Positive device completion counters recorded for one strict release generation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StrictReleaseCompletions {
    pub generation: u64,
    pub front: usize,
    pub shared_ticks: usize,
    /// Synchronized device endpoints in completed shared reductions.
    pub keccak_layers: usize,
    pub reduce_family: usize,
    pub whir_commit: usize,
    pub whir_open: usize,
    pub whir_aux_open: usize,
    pub published: bool,
}

#[derive(Debug, Default)]
pub(super) struct StrictReleaseTracker {
    current: StrictReleaseCompletions,
    active_cut: Option<FamilyDescriptor>,
    bridge_exit: Option<BridgeExit>,
    poisoned: BTreeSet<u64>,
}

impl StrictReleaseTracker {
    pub(super) fn reset_for_generation(&mut self, generation: u64) -> Result<(), FoldedWhirError> {
        if generation == 0 || self.poisoned.contains(&generation) {
            return Err(FoldedWhirError::Binding);
        }
        self.current = StrictReleaseCompletions {
            generation,
            ..StrictReleaseCompletions::default()
        };
        self.active_cut = None;
        self.bridge_exit = None;
        Ok(())
    }

    pub(super) fn poison(&mut self, generation: u64) {
        let _ = self.poisoned.insert(generation);
        if self.current.generation == generation {
            self.current.published = false;
            self.bridge_exit = None;
        }
    }

    pub(super) fn is_poisoned(&self, generation: u64) -> bool {
        self.poisoned.contains(&generation)
    }

    pub(super) fn record_cut_started(&mut self, generation: u64, families: FamilyDescriptor) {
        if self.current.generation == generation {
            self.active_cut = Some(families);
        }
    }

    pub(super) fn record_front(&mut self, generation: u64) {
        if self.current.generation == generation {
            self.current.front += 1;
        }
    }

    #[cfg(any(feature = "cuda", test))]
    fn record_shared_ticks(&mut self, generation: u64, layers: usize) {
        if self.current.generation == generation {
            self.current.shared_ticks += 1;
            self.current.keccak_layers += layers;
        }
    }

    pub(super) fn record_bridge_exit(&mut self, generation: u64, exit: BridgeExit) {
        if self.current.generation == generation {
            self.bridge_exit = Some(exit);
        }
    }

    pub(super) fn active_cut(&self) -> Option<&FamilyDescriptor> {
        self.active_cut.as_ref()
    }

    pub(super) fn bridge_exit(&self) -> Option<BridgeExit> {
        self.bridge_exit
    }

    pub(super) fn record_whir_commit(&mut self, generation: u64) {
        if self.current.generation == generation {
            self.current.whir_commit += 1;
        }
    }

    pub(super) fn record_reduce_family(&mut self, generation: u64) {
        if self.current.generation == generation {
            self.current.reduce_family += 1;
        }
    }

    pub(super) fn record_whir_main_open(&mut self, generation: u64) {
        if self.current.generation == generation {
            self.current.whir_open += 1;
        }
    }

    pub(super) fn record_whir_aux_open(&mut self, generation: u64) {
        if self.current.generation == generation {
            self.current.whir_aux_open += 1;
        }
    }

    pub(super) fn mark_published(&mut self, generation: u64) {
        if self.current.generation == generation {
            self.current.published = true;
        }
    }

    pub(super) fn snapshot(&self) -> StrictReleaseCompletions {
        self.current
    }
}

impl CudaSession<'_> {
    /// Positive device completion counters for the session's active strict release proof.
    pub fn strict_release_completions(&self) -> StrictReleaseCompletions {
        self.release_completions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .snapshot()
    }

    /// Active cut's family descriptor bound to the current strict release generation.
    pub(crate) fn active_strict_release_cut(&self) -> Option<FamilyDescriptor> {
        self.release_completions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .active_cut()
            .cloned()
    }

    /// Starts a fresh strict release generation on host-staged ingress so every
    /// cut's real device receipts are tracked and enforced on `open_trace`.
    pub(super) fn begin_strict_release_cut(
        &self,
        families: FamilyDescriptor,
    ) -> Result<u64, BinaryJoltProverError> {
        self.clear_resident_bigint();
        self.clear_resident_k2_headers();
        self.clear_all_compact_ports();
        let generation = self
            .resident_session_binding()
            .active_generation
            .saturating_add(1)
            .max(1);
        let _ = self
            .begin_resident_generation(generation, generation)
            .map_err(device)?;
        self.release_completions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .record_cut_started(generation, families);
        Ok(generation)
    }

    /// Verifies that the active strict release generation recorded positive
    /// device completions across front (when planned), shared ticks (when planned),
    /// bridge exit (when arithmetic is planned), `reduce_family` (when planned),
    /// WHIR commit, main WHIR open, and auxiliary WHIR open (when planned).
    /// Marks the generation published on success or poisons the active generation
    /// on any missing stage.
    pub fn verify_strict_release_completions(
        &self,
    ) -> Result<StrictReleaseCompletions, CapabilityMiss> {
        let generation = self.resident_session_binding().active_generation;
        let check = {
            let mut tracker = self
                .release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let active_cut = tracker.active_cut().cloned();
            let expect = self
                .shape
                .strict_release_expectations_for(active_cut.as_ref())
                .ok_or(CapabilityMiss::Stage {
                    stage: "release.close",
                })?;
            let snap = tracker.snapshot();
            let bridge_ok = if !expect.has_arithmetic {
                true
            } else {
                let needs_bigint = active_cut
                    .as_ref()
                    .is_some_and(FamilyDescriptor::has_bigint_records);
                match tracker.bridge_exit() {
                    Some(BridgeExit::Registered(receipt)) if needs_bigint => {
                        receipt.generation() == generation
                    }
                    Some(BridgeExit::Absent(receipt)) if !needs_bigint => {
                        receipt.generation() == generation
                    }
                    _ => false,
                }
            };
            if generation == 0
                || snap.generation != generation
                || tracker.is_poisoned(generation)
                || (expect.has_arithmetic && snap.front == 0)
                || (expect.has_shared_ticks && snap.shared_ticks == 0)
                || !bridge_ok
                || (expect.has_reduce_family && snap.reduce_family == 0)
                || snap.whir_commit == 0
                || snap.whir_open == 0
                || (expect.has_whir_auxiliary && snap.whir_aux_open == 0)
            {
                Err(CapabilityMiss::Stage {
                    stage: "release.completions",
                })
            } else {
                tracker.mark_published(generation);
                Ok(tracker.snapshot())
            }
        };
        self.clear_resident_bigint();
        self.clear_resident_k2_headers();
        self.clear_all_compact_ports();
        if check.is_err() && generation != 0 {
            self.poison_resident_generation(generation);
        }
        check
    }

    /// Verifies pre-auxiliary completions right after main WHIR opening (`open_trace`).
    /// Cuts without a planned auxiliary WHIR opening close and publish immediately;
    /// cuts with an auxiliary WHIR opening enforce all pre-auxiliary stages now and
    /// defer auxiliary completion + publication until `open_bitz_auxiliary`.
    pub(super) fn verify_strict_release_after_main_open(&self) -> Result<(), CapabilityMiss> {
        let generation = self.resident_session_binding().active_generation;
        let active_cut = self.active_strict_release_cut();
        let expect = self
            .shape
            .strict_release_expectations_for(active_cut.as_ref())
            .ok_or(CapabilityMiss::Stage {
                stage: "release.close",
            })?;
        if !expect.has_whir_auxiliary {
            return self.verify_strict_release_completions().map(|_| ());
        }
        let check = {
            let tracker = self
                .release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let snap = tracker.snapshot();
            let bridge_ok = if !expect.has_arithmetic {
                true
            } else {
                let needs_bigint = active_cut
                    .as_ref()
                    .is_some_and(FamilyDescriptor::has_bigint_records);
                match tracker.bridge_exit() {
                    Some(BridgeExit::Registered(receipt)) if needs_bigint => {
                        receipt.generation() == generation
                    }
                    Some(BridgeExit::Absent(receipt)) if !needs_bigint => {
                        receipt.generation() == generation
                    }
                    _ => false,
                }
            };
            if generation == 0
                || snap.generation != generation
                || tracker.is_poisoned(generation)
                || (expect.has_arithmetic && snap.front == 0)
                || (expect.has_shared_ticks && snap.shared_ticks == 0)
                || !bridge_ok
                || (expect.has_reduce_family && snap.reduce_family == 0)
                || snap.whir_commit == 0
                || snap.whir_open == 0
            {
                Err(CapabilityMiss::Stage {
                    stage: "release.completions",
                })
            } else {
                Ok(())
            }
        };
        self.clear_resident_bigint();
        self.clear_resident_k2_headers();
        self.clear_all_compact_ports();
        if check.is_err() && generation != 0 {
            self.poison_resident_generation(generation);
        }
        check
    }

    pub(super) fn note_front_completion(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_front(generation);
        }
    }

    #[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
    pub(super) fn note_shared_ticks_completion(&self, receipt: Completed) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_shared_ticks(generation, receipt.layers());
        }
    }

    pub(super) fn note_bridge_registered(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_bridge_exit(
                    generation,
                    BridgeExit::Registered(RegistrationReceipt::new(generation)),
                );
        }
    }

    pub(super) fn note_bridge_absent(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_bridge_exit(
                    generation,
                    BridgeExit::Absent(AbsenceReceipt::new(generation)),
                );
        }
    }

    pub(super) fn note_reduce_family_completion(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_reduce_family(generation);
        }
    }

    pub(super) fn note_whir_main_open_completion(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_whir_main_open(generation);
        }
    }

    pub(super) fn note_whir_aux_open_completion(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_whir_aux_open(generation);
        }
    }

    pub(super) fn note_whir_commit_completion(&self) {
        let generation = self.resident_session_binding().active_generation;
        if generation != 0 {
            self.release_completions
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .record_whir_commit(generation);
        }
    }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures assert checked setup")]
mod tests;
