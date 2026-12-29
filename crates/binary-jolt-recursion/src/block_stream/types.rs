use binary_jolt_arith::{Configuration, TraceExponent};
#[cfg(feature = "test-utils")]
use binary_jolt_prover::continuation::capacity::CapacityRule;
use binary_jolt_prover::{
    continuation::{
        AssembledChunk, ChunkBuilder, ChunkSealer, DeclarationRule, OverlappedStream, PlannedChunk,
        RunProfile, StreamChunk,
    },
    prover::{ClearSends, ProverPreprocessing, ProvingBackend},
};
use binary_jolt_verifier::{
    advice::CheckedAdvisedExecution,
    join::ChunkProof,
    statement::Statement,
    verifier::VerifiedChunk,
    whir::{params::ParameterSet, WhirBits},
};
use common::jolt_device::MemoryConfig;
use std::{
    sync::{
        atomic::{AtomicU64, Ordering},
        OnceLock,
    },
    time::{Duration, Instant},
};
use tracing::span::EnteredSpan;

use crate::{
    guest::{fixture::FixtureExecution, AcceptedChunk},
    PipelineResult,
};

use super::StreamResult;

/// Select RAM automatically, pin the whole run, or reproduce a heterogeneous schedule.
#[derive(Clone, Copy, Debug, Default)]
pub enum RamPlan<'a> {
    #[default]
    Automatic,
    Pinned(u8),
    PerChunk(&'a [u8]),
}

impl<'a> RamPlan<'a> {
    pub(super) fn builder(
        self,
        preprocessing: &'a ProverPreprocessing<WhirBits>,
        genesis: &'a Statement,
        log_T: u8,
        parameters: &'a ParameterSet,
    ) -> StreamResult<ChunkBuilder<'a, WhirBits>> {
        let schedule = match self {
            Self::PerChunk(pins) => Some(pins),
            Self::Automatic | Self::Pinned(_) => None,
        };
        let builder = ChunkBuilder::new(
            preprocessing,
            genesis,
            TraceExponent::try_from(u64::from(log_T))?,
            schedule,
            parameters,
        )?;
        Ok(match self {
            Self::Pinned(exponent) => builder.with_ram_exponent(exponent)?,
            _ => builder,
        })
    }
}

pub(crate) fn advised_block_memory(mut memory: MemoryConfig) -> MemoryConfig {
    if memory.max_untrusted_advice_size == 0 {
        memory.max_untrusted_advice_size = std::mem::take(&mut memory.max_input_size);
    }
    memory
}

pub(crate) struct ChunkPublication<'a> {
    pub(crate) configuration: Configuration,
    pub(crate) key: &'a [u8],
    pub(crate) genesis: &'a Statement,
    pub(crate) advice: &'a CheckedAdvisedExecution,
    pub(crate) chunks: &'a mut [AcceptedChunk],
    pub(crate) proofs: &'a [ChunkProof],
    pub(crate) last: bool,
    pub(crate) cpu_prove_seconds: Option<f64>,
    pub(crate) timing: BlockChunkTiming,
}

impl ChunkPublication<'_> {
    pub(crate) fn proof(&self, index: usize) -> PipelineResult<&[u8]> {
        Ok(self
            .proofs
            .get(index)
            .ok_or("missing chunk proof")?
            .proof
            .as_slice())
    }

    pub(crate) fn statement(&self, index: usize) -> PipelineResult<&Statement> {
        Ok(&self
            .proofs
            .get(index)
            .ok_or("missing chunk statement")?
            .statement)
    }

    pub(crate) fn certificate(&self, index: usize) -> PipelineResult<Option<&[u8]>> {
        Ok(self
            .chunks
            .get(index)
            .ok_or("missing accepted chunk")?
            .certificate
            .as_deref())
    }

    pub(crate) fn receipt(&self, index: usize) -> PipelineResult<&VerifiedChunk> {
        self.chunks
            .get(index)
            .ok_or("missing accepted chunk")?
            .receipt()
    }

    /// Drops the serialized seam certificate for `index` and any verification
    /// receipt that no subsequent chunk can consume.
    pub(crate) fn release_chunk(&mut self, index: usize) {
        let is_final_chunk = self.last && index + 1 == self.chunks.len();
        if let Some(chunk) = self.chunks.get_mut(index) {
            chunk.certificate = None;
            if is_final_chunk {
                chunk.receipt = None;
            }
        }
        if let Some(previous) = index
            .checked_sub(1)
            .and_then(|prior| self.chunks.get_mut(prior))
        {
            previous.receipt = None;
        }
    }
}

/// Wall times for sealing, worker wait, wire handling, and verification of one block chunk.
#[derive(Clone, Copy, Debug)]
pub struct BlockChunkTiming {
    pub index: usize,
    pub last: bool,
    pub prove: Duration,
    pub wire: Duration,
    pub verify: Duration,
    pub certificate_wire: Option<Duration>,
    pub certificate_wait: Option<Duration>,
}

/// Canonical wire bytes published with a verified chunk receipt.
pub struct BlockChunkWire<'a> {
    pub proof: &'a [u8],
    /// The incoming seam certificate, if the chunk has a predecessor.
    pub certificate: Option<&'a [u8]>,
}

pub(crate) enum StreamEvent<'a> {
    Chunk(ChunkPublication<'a>),
    Released,
}

/// One cutting profile and the rule for declaring each admitted chunk.
pub struct ChunkProfile {
    pub run: RunProfile,
    pub declaration: DeclarationRule,
    #[cfg(feature = "test-utils")]
    pub trial: CapacityRule,
}

pub(crate) enum StreamPurpose<'a> {
    Flat(Option<&'a mut FixtureExecution>),
    Recursive,
    Profiled(&'a ChunkProfile),
}

pub(crate) struct BaseCounters {
    entry: Instant,
    execution_starts: AtomicU64,
    executed_rows: AtomicU64,
    first_cut_ready: OnceLock<Duration>,
    first_seal_start: OnceLock<Duration>,
}

impl BaseCounters {
    pub(crate) fn new(entry: Instant) -> Self {
        Self {
            entry,
            execution_starts: AtomicU64::new(0),
            executed_rows: AtomicU64::new(0),
            first_cut_ready: OnceLock::new(),
            first_seal_start: OnceLock::new(),
        }
    }

    pub(crate) fn record_execution_start(&self) {
        let _ = self.execution_starts.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_cut_ready(&self, rows: u64) {
        let _ = self.first_cut_ready.set(self.entry.elapsed());
        let _ = self.executed_rows.fetch_add(rows, Ordering::Relaxed);
    }

    pub(crate) fn record_seal_start(&self) {
        let _ = self.first_seal_start.set(self.entry.elapsed());
    }

    pub(crate) fn record_on_span(&self, span: &EnteredSpan, mode: &'static str) {
        let _ = span.record("base_mode", mode);
        let _ = span.record(
            "execution_starts",
            self.execution_starts.load(Ordering::Relaxed),
        );
        let _ = span.record("executed_rows", self.executed_rows.load(Ordering::Relaxed));
        if let Some(d) = self.first_cut_ready.get() {
            let _ = span.record("first_cut_ready_ms", d.as_secs_f64() * 1e3);
        }
        if let Some(d) = self.first_seal_start.get() {
            let _ = span.record("first_seal_start_ms", d.as_secs_f64() * 1e3);
        }
    }
}

pub(super) trait CutPlanner: Sync {
    type Plan: Send;
    const BUFFERED_CUTS: usize = 0;

    fn prepare(&self, _plan: &Self::Plan, _chunk: &AssembledChunk) {}

    fn plan_and_assemble(
        &self,
        preprocessing: &ProverPreprocessing<WhirBits>,
        genesis: &Statement,
        cut: PlannedChunk,
        assemble: impl FnOnce(PlannedChunk) -> StreamResult<AssembledChunk>,
    ) -> StreamResult<(Self::Plan, AssembledChunk)>;

    fn push(
        &self,
        plan: Self::Plan,
        preprocessing: &ProverPreprocessing<WhirBits>,
        stream: &mut OverlappedStream,
        sealer: &mut ChunkSealer<'_, WhirBits, impl ProvingBackend<Sink = ClearSends>>,
        witness: AssembledChunk,
        counters: Option<&BaseCounters>,
    ) -> StreamResult<Option<StreamChunk>>;
}

pub(super) struct Fixed;

impl CutPlanner for Fixed {
    type Plan = ();

    fn plan_and_assemble(
        &self,
        _: &ProverPreprocessing<WhirBits>,
        _: &Statement,
        cut: PlannedChunk,
        assemble: impl FnOnce(PlannedChunk) -> StreamResult<AssembledChunk>,
    ) -> StreamResult<((), AssembledChunk)> {
        Ok(((), assemble(cut)?))
    }

    fn push(
        &self,
        (): (),
        _: &ProverPreprocessing<WhirBits>,
        stream: &mut OverlappedStream,
        sealer: &mut ChunkSealer<'_, WhirBits, impl ProvingBackend<Sink = ClearSends>>,
        witness: AssembledChunk,
        counters: Option<&BaseCounters>,
    ) -> StreamResult<Option<StreamChunk>> {
        if let Some(counters) = counters {
            counters.record_seal_start();
        }
        Ok(stream.push(sealer, witness)?)
    }
}
