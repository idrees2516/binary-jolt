//! The CPU can run any driver. An explicitly supplied backend keeps its
//! existing oracle type and its overrides for schemes that implement the prover.
use super::*;
use crate::commitment::driver::Commitment;
use crate::plane::TraceRef;

pub(crate) struct TraceSource<'a, D: DigitWord> {
    pub rows: &'a Arc<[BitsRow]>,
    pub trace: TraceRef<'a, D>,
    pub rects: &'a [Rect],
    pub replay: Option<ResidentRowHandle>,
}

/// `E` is the sink of every sent element.
pub(crate) trait DriverBackend<S: BitsCommitmentDriver, E: StageSink = ClearSends>:
    Copy
{
    type Backend: ProvingBackend<Sink = E>;
    type Oracle;

    fn backend(&self) -> &Self::Backend;
    fn defer(&self, oracle: Self::Oracle) -> Self::Oracle;

    fn commit<D: DigitWord, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S::Scheme>,
        commit: TraceCommit<'_, S>,
        source: TraceSource<'_, D>,
        transcript: &mut T,
    ) -> Result<(Commitment<S>, Self::Oracle), PcsDispatchError>;

    fn open<T: PreparedTranscript>(
        &self,
        setup: &S::ProverSetup,
        oracle: Self::Oracle,
        request: LinearTraceRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut Output,
        sends: &mut E,
    ) -> Result<(), PcsDispatchError>;

    fn read<D: DigitWord, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S::Scheme>,
        kernels: &mut CpuKernels<'_, D>,
        channels: (&mut T, &mut VectorProver, &mut Output),
        inputs: MemoryReadInputs<'_>,
        sends: &mut E,
    ) -> Result<MemoryReadBatchOutput, BinaryJoltProverError> {
        memory_read::prove_stream(checked, kernels, channels, inputs, sends)
    }

    fn value<D: DigitWord, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S::Scheme>,
        kernels: &mut CpuKernels<'_, D>,
        channels: (&mut T, &mut Output),
        inputs: MemoryValueInputs<'_>,
        sends: &mut E,
    ) -> Result<MemoryValueBatchOutput, BinaryJoltProverError> {
        memory_value::prove_stream(checked, kernels, channels, inputs, sends)
    }
}

/// Any driver on the CPU with every sent element passed through `E`. The
/// driver writes the trace opening.
impl<S: BitsCommitmentDriver, E: StageSink> DriverBackend<S, E> for SinkBackend<'_, E> {
    type Backend = Self;
    type Oracle = S::TraceState;

    fn backend(&self) -> &Self {
        self
    }

    fn commit<D: DigitWord, T: PreparedTranscript>(
        &self,
        _checked: &CheckedInputs<'_, S::Scheme>,
        commit: TraceCommit<'_, S>,
        source: TraceSource<'_, D>,
        transcript: &mut T,
    ) -> Result<(Commitment<S>, Self::Oracle), PcsDispatchError> {
        if source.replay.is_some() {
            return Err(PcsDispatchError::MissingResidentLease);
        }
        S::commit_trace(commit, source.rows, transcript)
    }

    fn defer(&self, oracle: Self::Oracle) -> Self::Oracle {
        S::defer_trace(oracle)
    }

    fn open<T: PreparedTranscript>(
        &self,
        setup: &S::ProverSetup,
        oracle: Self::Oracle,
        request: LinearTraceRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut Output,
        _sends: &mut E,
    ) -> Result<(), PcsDispatchError> {
        S::open_linear_trace(setup, oracle, request, transcript, wire)
    }
}

impl<S: BitsCommitmentProver, B: ProvingBackend> DriverBackend<S, B::Sink> for &B {
    type Backend = B;
    type Oracle = B::Oracle<S>;

    fn backend(&self) -> &B {
        self
    }

    fn commit<D: DigitWord, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        commit: TraceCommit<'_, S>,
        source: TraceSource<'_, D>,
        transcript: &mut T,
    ) -> Result<(S::Commitment, Self::Oracle), PcsDispatchError> {
        if let Some(handle) = source.replay {
            self.commit_resident_trace(commit, handle, transcript)
        } else {
            self.ingress_and_commit_compact(
                checked,
                commit,
                source.rows,
                source.trace.compact_ingress_inputs(source.rows),
                source.rects,
                source.trace.try_reader(),
                transcript,
                CommitExecution::Cpu,
            )
        }
    }

    fn defer(&self, oracle: Self::Oracle) -> Self::Oracle {
        self.defer_trace::<S>(oracle)
    }

    fn open<T: PreparedTranscript>(
        &self,
        setup: &S::ProverSetup,
        oracle: Self::Oracle,
        request: LinearTraceRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut Output,
        sends: &mut B::Sink,
    ) -> Result<(), PcsDispatchError> {
        self.open_linear_trace_stream(setup, oracle, request, transcript, wire, sends)
    }

    fn read<D: DigitWord, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        channels: (&mut T, &mut VectorProver, &mut Output),
        inputs: MemoryReadInputs<'_>,
        sends: &mut B::Sink,
    ) -> Result<MemoryReadBatchOutput, BinaryJoltProverError> {
        self.memory_read_stream(checked, kernels, channels, inputs, sends)
    }

    fn value<D: DigitWord, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        channels: (&mut T, &mut Output),
        inputs: MemoryValueInputs<'_>,
        sends: &mut B::Sink,
    ) -> Result<MemoryValueBatchOutput, BinaryJoltProverError> {
        self.memory_value_stream(checked, kernels, channels, inputs, sends)
    }
}
