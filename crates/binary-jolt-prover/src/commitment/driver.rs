//! A driver can live in a different crate from its verifier scheme.
use super::{unsupported, BitsCommitmentProver, CommitExecution, PcsDispatchError};
use crate::prover::{LinearTraceRequest, TraceCommit, TraceOpeningRequest};
use binary_jolt_arith::linear::Unsupported;
use binary_jolt_arith::BitsRow;
use binary_jolt_transcript::schedule::Output;
use binary_jolt_verifier::{
    commitment::{BitsCommitmentScheme, StaticGeometry},
    hash_suite::HashSuite,
    transcript::PreparedTranscript,
};
use std::sync::Arc;

pub type Commitment<D> = <<D as BitsCommitmentDriver>::Scheme as BitsCommitmentScheme>::Commitment;
pub type SchemeError<D> = <<D as BitsCommitmentDriver>::Scheme as BitsCommitmentScheme>::Error;
pub type StaticKey<D> = <<D as BitsCommitmentDriver>::Scheme as BitsCommitmentScheme>::StaticKey;
pub type VerifierSetup<D> =
    <<D as BitsCommitmentDriver>::Scheme as BitsCommitmentScheme>::VerifierSetup;

/// Operations used by the proof runner. Implement this on a local prover type
/// when the verifier scheme belongs to a separate crate.
pub trait BitsCommitmentDriver: Sized {
    type Scheme: BitsCommitmentScheme;
    type ProverSetup;
    type TraceParameters;
    type StaticProverState;
    type TraceState;

    fn verifier_setup(setup: &Self::ProverSetup) -> &VerifierSetup<Self>;
    fn registered_parameters(id: u8) -> Option<Self::TraceParameters>;
    fn transcript_parameter_set(parameters: &Self::TraceParameters) -> u8;

    /// Commit once per program, retaining the state for subsequent joint openings.
    fn commit_static<T: PreparedTranscript>(
        setup: &Self::ProverSetup,
        suite: HashSuite,
        geometry: StaticGeometry,
        rows: &Arc<Vec<BitsRow>>,
        transcript: &mut T,
    ) -> Result<(StaticKey<Self>, Self::StaticProverState), SchemeError<Self>>;

    fn commit_trace<T: PreparedTranscript>(
        commit: TraceCommit<'_, Self>,
        rows: &Arc<[BitsRow]>,
        transcript: &mut T,
    ) -> Result<(Commitment<Self>, Self::TraceState), PcsDispatchError>;

    /// Releases regenerable trace storage during a continuation's native stages.
    fn defer_trace(state: Self::TraceState) -> Self::TraceState {
        state
    }

    fn open_trace<T: PreparedTranscript>(
        setup: &Self::ProverSetup,
        state: Self::TraceState,
        request: TraceOpeningRequest<'_, '_, Self>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), PcsDispatchError>;

    /// [`Self::open_trace`] proving the request's equations as well. A driver
    /// that proves no equation accepts only the empty list.
    fn open_linear_trace<T: PreparedTranscript>(
        setup: &Self::ProverSetup,
        state: Self::TraceState,
        request: LinearTraceRequest<'_, '_, Self>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), PcsDispatchError> {
        if !request.equations.is_empty() {
            return Err(unsupported(Unsupported::Scheme));
        }
        Self::open_trace(setup, state, request.request, transcript, wire)
    }
}

/// Clear schemes already implement both halves of the commitment protocol.
impl<S: BitsCommitmentProver> BitsCommitmentDriver for S {
    type Scheme = S;
    type ProverSetup = S::ProverSetup;
    type TraceParameters = S::TraceParameters;
    type StaticProverState = S::StaticProverState;
    type TraceState = S::DispatchState;

    fn verifier_setup(setup: &S::ProverSetup) -> &S::VerifierSetup {
        S::verifier_setup(setup)
    }

    fn registered_parameters(id: u8) -> Option<S::TraceParameters> {
        S::registered_parameters(id)
    }

    fn transcript_parameter_set(parameters: &S::TraceParameters) -> u8 {
        S::transcript_parameter_set(parameters)
    }

    fn commit_static<T: PreparedTranscript>(
        setup: &S::ProverSetup,
        suite: HashSuite,
        geometry: StaticGeometry,
        rows: &Arc<Vec<BitsRow>>,
        transcript: &mut T,
    ) -> Result<(S::StaticKey, S::StaticProverState), S::Error> {
        S::commit_static(setup, suite, geometry, rows, transcript)
    }

    fn commit_trace<T: PreparedTranscript>(
        commit: TraceCommit<'_, S>,
        rows: &Arc<[BitsRow]>,
        transcript: &mut T,
    ) -> Result<(S::Commitment, S::DispatchState), PcsDispatchError> {
        S::commit_dispatched(
            commit.setup,
            commit.suite,
            commit.parameters,
            commit.geometry,
            commit.trace_opening,
            rows,
            transcript,
            CommitExecution::Cpu,
        )
    }

    fn defer_trace(state: S::DispatchState) -> S::DispatchState {
        S::defer_trace_codeword(state)
    }

    fn open_trace<T: PreparedTranscript>(
        setup: &S::ProverSetup,
        state: S::DispatchState,
        request: TraceOpeningRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), PcsDispatchError> {
        Self::open_linear_trace(setup, state, request.into(), transcript, wire)
    }

    fn open_linear_trace<T: PreparedTranscript>(
        setup: &S::ProverSetup,
        state: S::DispatchState,
        LinearTraceRequest { request, equations }: LinearTraceRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), PcsDispatchError> {
        match request {
            TraceOpeningRequest::Public(trace) => {
                S::open_linear_dispatched_stream(setup, state, trace, equations, transcript, wire)
            }
            TraceOpeningRequest::Committed { .. } if !equations.is_empty() => {
                Err(unsupported(Unsupported::StaticJoin))
            }
            TraceOpeningRequest::Committed {
                trace,
                static_state,
                statics,
            } => S::open_committed_dispatched_stream(
                setup,
                state,
                static_state,
                trace,
                statics,
                transcript,
                wire,
            ),
        }
    }
}
