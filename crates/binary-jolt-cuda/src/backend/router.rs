mod cycles;
mod schedule;
mod slots;
#[cfg(test)]
mod tests;

use std::sync::atomic::Ordering;
use std::sync::PoisonError;

use binary_jolt_arith::straddle::Family;
#[cfg(feature = "test-utils")]
use binary_jolt_arith::Bytecode;
use binary_jolt_arith::Layout;
use binary_jolt_kernels::memory::ports::RamPortEvents;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::state::ProofScope;
use binary_jolt_transcript::event::Action;
use binary_jolt_transcript::schedule::{
    replay_filtered, Failure, FieldSource, Output as WireOutput, ReducedClaim, Run, Schedule,
    ValueRange, Values,
};
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use jolt_field::F128;
use jolt_sumcheck::SumcheckError;
use jolt_transcript::{protocol_tag, ProverState};

use crate::device::schedule::router_cycles::bridge::{BridgeProjectionLayout, CompactBridgeLayout};
use crate::device::schedule::router_slots::{
    CrossingUploadLayout, ResidentPrefixTables, TraceOrigin,
};
use crate::device::schedule::ScheduleError;
use crate::device::ExpandedTrace;
use crate::CudaSession;
#[cfg(feature = "test-utils")]
use crate::Shape;

pub(crate) use cycles::CyclesLayout;
pub use cycles::{ResidentCycleAttachment, ResidentCycleKind, ResidentCycleProducer};
pub(crate) use slots::SlotsLayout;

const SLOTS: usize = 5;
const CYCLES: usize = 6;

#[derive(Debug, Default)]
pub(crate) struct RouterLayouts {
    pub(crate) slots: Option<SlotsLayout>,
    pub(crate) cycles: Option<CyclesLayout>,
    pub(crate) crossings: Option<CrossingUploadLayout>,
    pub(crate) bridge_projection: Option<BridgeProjectionLayout>,
    pub(crate) bridge_compact: Option<CompactBridgeLayout>,
}

#[cfg(feature = "test-utils")]
impl Shape {
    /// Checks both router declarations against the layout and bytecode of an expanded trace.
    pub fn matches_router_trace(&self, layout: &Layout, bytecode: &Bytecode) -> bool {
        let origin = TraceOrigin::new(layout, bytecode.rows());
        let routers = self.router_layouts();
        matches!((&routers.slots, &routers.cycles), (Some(slots), Some(cycles))
            if slots.origin == origin && cycles.origin == origin)
    }
}

impl RouterLayouts {
    pub(crate) fn covers_binary(&self, layout: &Layout, occupied: bool) -> bool {
        self.cycles
            .as_ref()
            .is_some_and(|cycles| cycles.origin.layout == *layout && cycles.binary == occupied)
    }
}

pub(super) fn straddle_dimensions_from_ports(
    declared: [Option<usize>; 2],
    ram_ports: &RamPortEvents,
) -> [Option<(usize, usize)>; 2] {
    let mut counts = [0_usize; 2];
    let load_id = Family::StraddleLoad.ram_port_id();
    let store_id = Family::StraddleStore.ram_port_id();
    for (_, words) in ram_ports.records() {
        for word in words {
            if word.id.lane != 0 {
                continue;
            }
            if word.id.family == load_id {
                counts[0] += 1;
            } else if word.id.family == store_id {
                counts[1] += 1;
            }
        }
    }
    [0, 1].map(|i| declared[i].map(|exp| (exp, counts[i])))
}

impl CudaSession<'_> {
    /// Number of slot batches completed on the device.
    pub fn router_slots_work(&self) -> usize {
        self.work[SLOTS].load(Ordering::Relaxed)
    }

    /// Number of cycle batches completed on the device.
    pub fn router_cycles_work(&self) -> usize {
        self.work[CYCLES].load(Ordering::Relaxed)
    }

    /// Binds device-resident prefix gather tables for `router.slots` under `proof`.
    pub fn stage_resident_slots_prefix(&self, proof: ProofScope, tables: ResidentPrefixTables) {
        *self
            .resident_slots_prefix
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some((proof, tables));
    }

    pub(crate) fn take_resident_slots_prefix(
        &self,
        proof: ProofScope,
    ) -> Option<ResidentPrefixTables> {
        let mut slot = self
            .resident_slots_prefix
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let matches = slot.as_ref().is_some_and(|(scope, _)| *scope == proof);
        matches
            .then(|| slot.take().map(|(_, tables)| tables))
            .flatten()
    }

    /// Binds device-resident hosted cycle producers for `router.cycles` under `proof`.
    pub fn stage_resident_cycles(
        &self,
        proof: ProofScope,
        attachments: Vec<ResidentCycleAttachment>,
    ) {
        *self
            .resident_cycles
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some((proof, attachments));
    }

    pub(super) fn take_resident_cycles(
        &self,
        proof: ProofScope,
    ) -> Option<Vec<ResidentCycleAttachment>> {
        let mut slot = self
            .resident_cycles
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let matches = slot.as_ref().is_some_and(|(scope, _)| *scope == proof);
        matches
            .then(|| slot.take().map(|(_, attachments)| attachments))
            .flatten()
    }

    fn admits_router_trace(
        &self,
        proof: ProofScope,
        origin: &TraceOrigin,
    ) -> Result<bool, BinaryJoltProverError> {
        self.with_proof_expansion(proof, |trace| {
            Ok(trace
                .and_then(ExpandedTrace::rows)
                .is_some_and(|rows| rows.origin == *origin))
        })
    }

    /// Rechecks ownership under the same lock that protects the graph's reads.
    fn with_router_trace<R>(
        &self,
        proof: ProofScope,
        run: impl FnOnce(&ExpandedTrace) -> Result<R, ScheduleError>,
    ) -> Result<R, BinaryJoltProverError> {
        self.with_proof_expansion(proof, |trace| {
            run(trace.ok_or_else(|| device(shape_error()))?).map_err(device)
        })
    }
}

fn shape_error() -> ScheduleError {
    ScheduleError::Op {
        op_index: 0,
        kind: Failure::TableShape,
    }
}

fn device(error: ScheduleError) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(Box::new(error))
}

fn prover(error: SumcheckError<F128>) -> BinaryJoltProverError {
    BinaryJoltProverError::Prover(error.into())
}

fn seed() -> BinaryJoltTranscript {
    let tag = protocol_tag(b"router schedule geometry");
    ProverState::<LaneKeccak>::new_with_seed(&tag.into(), &0_u64, [0; 32])
}

fn values(schedule: &Schedule, claims: &[F128]) -> Result<Values, ScheduleError> {
    let inputs = schedule.batch_claim().ok_or_else(shape_error)?.inputs;
    let mut fields = vec![None; schedule.slot_counts().0 as usize];
    let start = inputs.start as usize;
    let slots = fields
        .get_mut(start..start + inputs.len as usize)
        .filter(|slots| slots.len() == claims.len())
        .ok_or_else(shape_error)?;
    for (slot, claim) in slots.iter_mut().zip(claims) {
        *slot = Some(*claim);
    }
    Ok(Values::new(fields, Vec::new()))
}

/// Marks each run of skipped value slots derived, in slot order.
fn mark_skipped(slots: &[Action], values: &mut Values) -> Result<(), ScheduleError> {
    let mut start = 0;
    for group in slots.chunk_by(|a, b| a == b) {
        let len = group.len() as u32;
        if group.first() == Some(&Action::Skip) {
            values
                .mark_derived(ValueRange { start, len })
                .map_err(|_| shape_error())?;
        }
        start += len;
    }
    Ok(())
}

fn finish_and_replay(
    schedule: &Schedule,
    transcript: &mut BinaryJoltTranscript,
    values: &mut Values,
    run: &Run,
    out: &mut WireOutput,
    send: impl FnMut(FieldSource, u32) -> bool,
) -> Result<ReducedClaim, ScheduleError> {
    let wire = run
        .records
        .rounds
        .iter()
        .flat_map(|round| &round.compressed)
        .copied()
        .collect::<Vec<_>>();
    let mut computed = run.records.computed.iter().copied();
    replay_filtered(
        schedule,
        transcript,
        values,
        run,
        &wire,
        |_, _| computed.next().ok_or(Failure::UnsetValue),
        (out, send),
    )
    .map_err(|mismatch| ScheduleError::Op {
        op_index: mismatch.0.op_index,
        kind: mismatch.0.kind,
    })?
    .ok_or_else(shape_error)
}
