//! Verifier-only WHIR delegate for the downstream driver test.
use binary_jolt_arith::Configuration;
use binary_jolt_verifier::{
    admission::wire_bound::BackendWireBound,
    commitment::{
        BitsCommitmentScheme, BitsGeometry, BitsOpening, CommittedInput, OpeningRequest,
        StaticGeometry, StaticOpening,
    },
    error::{BinaryJoltVerifierError, ProofDecodeError},
    hash_suite::HashSuite,
    preprocessing::VerifierPreprocessing,
    proof::stream::Stream,
    statement::Statement,
    verifier::{verify, ByteAdmission, Single, VerifyRequest},
    whir::{merkle::MerkleScratch, params::TraceOpening, WhirBits},
};
use jolt_field::F128;
use jolt_transcript::FieldTranscript;

pub struct ProbeBits;

impl BitsCommitmentScheme for ProbeBits {
    const BACKEND_ID: Option<u16> = WhirBits::BACKEND_ID;
    type StaticKey = <WhirBits as BitsCommitmentScheme>::StaticKey;
    type StaticState = <WhirBits as BitsCommitmentScheme>::StaticState;
    type StaticOpeningProof = <WhirBits as BitsCommitmentScheme>::StaticOpeningProof;
    type CommittedOpeningProof = <WhirBits as BitsCommitmentScheme>::CommittedOpeningProof;
    type VerifierSetup = <WhirBits as BitsCommitmentScheme>::VerifierSetup;
    type Commitment = <WhirBits as BitsCommitmentScheme>::Commitment;
    type VerifierState = <WhirBits as BitsCommitmentScheme>::VerifierState;
    type OpeningProof = <WhirBits as BitsCommitmentScheme>::OpeningProof;
    type Error = <WhirBits as BitsCommitmentScheme>::Error;

    fn read_stream_commitment(
        stream: &mut Stream<'_>,
        geometry: BitsGeometry,
        opening: TraceOpening,
        parameter_set: u8,
    ) -> Result<Self::Commitment, BinaryJoltVerifierError> {
        WhirBits::read_stream_commitment(stream, geometry, opening, parameter_set)
    }

    fn verify_trace_stream<T: FieldTranscript<F128>>(
        setup: &Self::VerifierSetup,
        state: Self::VerifierState,
        static_state: Option<&Self::StaticState>,
        request: &OpeningRequest<'_>,
        stream: &mut Stream<'_>,
        session: (&mut T, &mut MerkleScratch),
    ) -> Result<(), BinaryJoltVerifierError> {
        WhirBits::verify_trace_stream(setup, state, static_state, request, stream, session)
    }

    fn trace_backend_bound(
        geometry: BitsGeometry,
        statics: Option<StaticGeometry>,
        config: Configuration,
        parameter_set: u8,
    ) -> Result<Option<BackendWireBound>, ProofDecodeError> {
        WhirBits::trace_backend_bound(geometry, statics, config, parameter_set)
    }

    fn write_committed_opening(
        proof: &Self::CommittedOpeningProof,
        out: &mut Vec<u8>,
        geometry: BitsGeometry,
        statics: StaticGeometry,
        config: Configuration,
        commitment: &Self::Commitment,
    ) -> Result<(), Self::Error> {
        WhirBits::write_committed_opening(proof, out, geometry, statics, config, commitment)
    }

    fn read_committed_opening(
        bytes: &[u8],
        geometry: BitsGeometry,
        statics: StaticGeometry,
        config: Configuration,
        commitment: &Self::Commitment,
    ) -> Option<Self::CommittedOpeningProof> {
        WhirBits::read_committed_opening(bytes, geometry, statics, config, commitment)
    }

    fn verify_committed_opening<T: FieldTranscript<F128>>(
        setup: &Self::VerifierSetup,
        state: Self::VerifierState,
        static_state: &Self::StaticState,
        opening: &BitsOpening<'_>,
        statics: &StaticOpening<'_>,
        proof: CommittedInput<'_, Self>,
        transcript: &mut T,
    ) -> Option<Result<(), Self::Error>> {
        let proof = match proof {
            CommittedInput::Owned(proof) => CommittedInput::Owned(proof),
            CommittedInput::Compact {
                bytes,
                configuration,
            } => CommittedInput::Compact {
                bytes,
                configuration,
            },
        };
        WhirBits::verify_committed_opening(
            setup,
            state,
            static_state,
            opening,
            statics,
            proof,
            transcript,
        )
    }

    fn read_opening(
        bytes: &[u8],
        geometry: BitsGeometry,
        opening: TraceOpening,
        commitment: &Self::Commitment,
    ) -> Option<Self::OpeningProof> {
        WhirBits::read_opening(bytes, geometry, opening, commitment)
    }

    fn verify_static_commit<T: FieldTranscript<F128>>(
        setup: &Self::VerifierSetup,
        suite: HashSuite,
        geometry: StaticGeometry,
        key: &Self::StaticKey,
        transcript: &mut T,
    ) -> Result<Self::StaticState, Self::Error> {
        WhirBits::verify_static_commit(setup, suite, geometry, key, transcript)
    }

    fn verify_commit<T: FieldTranscript<F128>>(
        setup: &Self::VerifierSetup,
        suite: HashSuite,
        geometry: BitsGeometry,
        opening: TraceOpening,
        commitment: &Self::Commitment,
        transcript: &mut T,
    ) -> Result<Self::VerifierState, Self::Error> {
        WhirBits::verify_commit(setup, suite, geometry, opening, commitment, transcript)
    }

    fn verify_opening<T: FieldTranscript<F128>>(
        setup: &Self::VerifierSetup,
        state: Self::VerifierState,
        opening: &BitsOpening<'_>,
        proof: &Self::OpeningProof,
        transcript: &mut T,
    ) -> Result<(), Self::Error> {
        WhirBits::verify_opening(setup, state, opening, proof, transcript)
    }
}

pub fn verify_probe(
    verifier: &VerifierPreprocessing<ProbeBits>,
    statement: &Statement,
    proof: &[u8],
) -> Result<(), BinaryJoltVerifierError> {
    verify(VerifyRequest::bytes(
        verifier,
        statement,
        proof,
        ByteAdmission::Execution,
        Single::default(),
    ))
}
