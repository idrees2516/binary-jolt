mod scheme;

use binary_jolt_arith::{BitsRow, Configuration};
use binary_jolt_prover::{
    backend::BinaryJoltBackend,
    commitment::{driver::BitsCommitmentDriver, PcsDispatchError},
    prover::{prove, TraceCommit, TraceOpeningRequest},
    test_programs::{program_words_fixture_with_facts, Program},
};
use binary_jolt_transcript::schedule::Output;
use binary_jolt_verifier::{
    admission::DescriptorPolicy,
    commitment::StaticGeometry,
    hash_suite::HashSuite,
    key::ProgramKey,
    program::ProgramMode,
    transcript::PreparedTranscript,
    whir::{error::WhirError, params::ParameterSet, wire::WhirCommitment, WhirBits},
};
use scheme::{verify_probe, ProbeBits};
use std::error::Error;
use std::sync::Arc;

struct ProbeDriver;

impl BitsCommitmentDriver for ProbeDriver {
    type Scheme = ProbeBits;
    type ProverSetup = ();
    type TraceParameters = ParameterSet;
    type StaticProverState = <WhirBits as BitsCommitmentDriver>::StaticProverState;
    type TraceState = <WhirBits as BitsCommitmentDriver>::TraceState;

    fn verifier_setup(setup: &()) -> &() {
        WhirBits::verifier_setup(setup)
    }

    fn registered_parameters(id: u8) -> Option<ParameterSet> {
        WhirBits::registered_parameters(id)
    }

    fn transcript_parameter_set(parameters: &ParameterSet) -> u8 {
        WhirBits::transcript_parameter_set(parameters)
    }

    fn commit_static<T: PreparedTranscript>(
        setup: &(),
        suite: HashSuite,
        geometry: StaticGeometry,
        rows: &Arc<Vec<BitsRow>>,
        transcript: &mut T,
    ) -> Result<(WhirCommitment, Self::StaticProverState), WhirError> {
        WhirBits::commit_static(setup, suite, geometry, rows, transcript)
    }

    fn commit_trace<T: PreparedTranscript>(
        commit: TraceCommit<'_, Self>,
        rows: &Arc<[BitsRow]>,
        transcript: &mut T,
    ) -> Result<(WhirCommitment, Self::TraceState), PcsDispatchError> {
        WhirBits::commit_trace(
            TraceCommit {
                setup: commit.setup,
                suite: commit.suite,
                parameters: commit.parameters,
                geometry: commit.geometry,
                trace_opening: commit.trace_opening,
            },
            rows,
            transcript,
        )
    }

    fn open_trace<T: PreparedTranscript>(
        setup: &(),
        state: Self::TraceState,
        request: TraceOpeningRequest<'_, '_, Self>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), PcsDispatchError> {
        let request = match request {
            TraceOpeningRequest::Public(trace) => TraceOpeningRequest::Public(trace),
            TraceOpeningRequest::Committed {
                trace,
                static_state,
                statics,
            } => TraceOpeningRequest::Committed {
                trace,
                static_state,
                statics,
            },
        };
        WhirBits::open_trace(setup, state, request, transcript, wire)
    }
}

// keep: (a) a downstream driver proves both program modes with the verifier's own key type
#[test]
fn downstream_rv64i() -> Result<(), Box<dyn Error>> {
    let program = Program::CountingLoop;
    for mode in [ProgramMode::Committed, ProgramMode::Public] {
        let (statement, preprocessing, witness, _) = program_words_fixture_with_facts::<ProbeDriver>(
            program,
            5,
            program.words(),
            3,
            mode,
            Configuration::RV64I,
        );
        let verifier = preprocessing.verifier();
        assert_eq!(
            verifier.admission().policy(),
            &DescriptorPolicy::experimental()
        );
        let key: Option<&Arc<ProgramKey<ProbeBits>>> = verifier.key();
        assert_eq!(key.is_some(), mode == ProgramMode::Committed);
        let proof = prove(
            &preprocessing,
            &statement,
            &witness,
            &BinaryJoltBackend::optimized(),
        )?;
        verify_probe(verifier, &statement, &proof)?;
        let (_, truncated) = proof.split_last().ok_or("empty proof")?;
        assert!(verify_probe(verifier, &statement, truncated).is_err());
    }
    Ok(())
}
