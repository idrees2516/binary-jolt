use super::plan_agreement::addi_chunks;
use super::sends::{Offsets, Unpad};
use crate::backend::BinaryJoltBackend;
use crate::commitment::BitsCommitmentProver;
use crate::error::BinaryJoltProverError;
use crate::plane::BinaryJoltWitness;
use crate::prover::wire_log::{Item, FIELD_KINDS};
use crate::prover::{prove, prove_with_sends, wire_log, ProverPreprocessing, StageSink};
use crate::witness_fixtures::bigint_fixture::Call;
use crate::witness_fixtures::{bigint_fixture, binary_fixture};
use binary_jolt_arith::{Addon, Configuration};
use binary_jolt_transcript::event::{EventId, Sends};
use binary_jolt_transcript::schedule::Output;
use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{PreparedTranscript, RecordedTranscript};
use binary_jolt_verifier::verifier::{
    replay_bytes_in, replay_chunk_bytes, ByteAdmission, Chunk, Single, VerifyRequest,
};
use jolt_field::F128;
use std::borrow::Cow;

/// The identities and bytes of the sends, and where the opening starts.
#[derive(Default)]
struct Sent(Vec<String>, Vec<u8>, Option<usize>);

impl StageSink for Sent {
    fn conclude<T: PreparedTranscript>(
        &mut self,
        _: &mut T,
        wire: &mut Output,
    ) -> Result<(), BinaryJoltProverError> {
        self.2 = Some(wire.position());
        Ok(())
    }
}

impl Sends<F128> for Sent {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        self.0.push(format!("{event:?}"));
        self.1
            .extend(fields.iter().flat_map(|f| f.to_raw().to_le_bytes()));
        Cow::Borrowed(fields)
    }
}

#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "a panic fails the test"
)]
fn sends_every_field<S: BitsCommitmentProver>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    chunk: bool,
) where
    S::TraceParameters: Default,
{
    let (mut sent, backend) = (Sent::default(), BinaryJoltBackend::optimized());
    let (proof, items) = wire_log::capture(|| {
        prove_with_sends(preprocessing, statement, witness, &backend, &mut sent).unwrap()
    });
    assert_eq!(
        proof,
        prove(preprocessing, statement, witness, &backend).unwrap()
    );
    let [items] = items.as_slice() else {
        panic!("one wire")
    };
    // The WHIR opening is not a stage: its computed values follow the conclusion.
    let opening = sent.2.unwrap();
    let opened = |i: &Item| i.label == "computed" && i.range.start >= opening;
    let wire = (items.iter())
        .filter(|i| FIELD_KINDS.contains(&i.kind) && !opened(i))
        .flat_map(|i| &proof[i.range.clone()]);
    assert!(wire.eq(&sent.1), "a stage field bypassed the sink");
    let mut ids = sent.0.clone();
    ids.sort_unstable();
    ids.dedup();
    assert_eq!(ids.len(), sent.0.len(), "two sends share an identity");
    let (verifier, mut replay) = (preprocessing.verifier(), Unpad::default());
    if chunk {
        let request = VerifyRequest::chunk_bytes(verifier, statement, &proof, Chunk::default());
        let _ = replay_chunk_bytes::<RecordedTranscript, _, _>(request, &mut replay).unwrap();
    } else {
        let admission = (ByteAdmission::Execution, Single::default());
        let request = VerifyRequest::bytes(verifier, statement, &proof, admission.0, admission.1);
        let _ = replay_bytes_in::<RecordedTranscript, _, _>(request, &mut replay).unwrap();
    }
    assert_eq!(
        replay.received, sent.0,
        "the receives differ from the sends"
    );
}

// keep: (c) every stage field of an M, Keccak and Xbigint, Keccak-only, BitZ
// and chunk proof leaves through the sink in wire order under a distinct
// identity, the replay receives exactly the sends, and the sink leaves the
// clear proof unchanged.
#[test]
fn every_stage_field_passes_through_the_sink() {
    let m = Configuration::RV64I
        .with(Addon::M)
        .with(Addon::Zbc)
        .with(Addon::Xgf128);
    let binary = binary_fixture::prepare(m.with(Addon::Zicclsm), ProgramMode::Public);
    sends_every_field(
        &binary.preprocessing,
        &binary.statement,
        &binary.witness,
        false,
    );

    let ticked = bigint_fixture::configuration(true).with(Addon::M);
    let native = Configuration::RV64I.with(Addon::Xkeccak);
    let calls = [Call::MulMod(0, [21, 0, 0, 0], [37, 0, 0, 0]), Call::Keccak];
    for (config, calls) in [(ticked, &calls[..]), (native, &calls[1..])] {
        let row = bigint_fixture::descriptor_with_configuration(config).encode();
        let admission = Admission::admit(DescriptorPolicy::experimental(), &row).unwrap();
        let bigint = bigint_fixture::trace_configured_calls(6, calls, config, &admission);
        sends_every_field(
            &bigint.preprocessing,
            &bigint.statement,
            &bigint.witness,
            false,
        );
    }

    let (preprocessing, chunks) = addi_chunks();
    let chunk = &chunks[0];
    let (statement, witness) = (&chunk.statement, &chunk.witness);
    sends_every_field(&preprocessing, statement, witness, true);
}

// keep: (c) a native Keccak proof whose lanes and flags, GKR fields or split
// pass through a transforming sink binds what it writes and computes with the
// clear values: the replay that removes the change accepts it, and each event
// takes exactly its own reads before the next opens.
#[test]
#[expect(clippy::unwrap_used, reason = "a panic fails the test")]
fn offset_keccak_sends_replay_event_by_event() {
    let config = Configuration::RV64I.with(Addon::Xkeccak);
    let row = bigint_fixture::descriptor_with_configuration(config).encode();
    let admission = Admission::admit(DescriptorPolicy::experimental(), &row).unwrap();
    let p = bigint_fixture::trace_configured_calls(6, &[Call::Keccak], config, &admission);
    let (key, statement, witness) = (&p.preprocessing, &p.statement, &p.witness);
    for stage in ["keccak.output", "keccak.gkr", "keccak.split"] {
        let (mut sends, mut replay) = (Offsets::default(), Unpad::default());
        (sends.stage, replay.stage) = (stage, stage);
        let backend = BinaryJoltBackend::optimized();
        let proof = prove_with_sends(key, statement, witness, &backend, &mut sends).unwrap();
        let admission = (ByteAdmission::Execution, Single::default());
        let request =
            VerifyRequest::bytes(key.verifier(), statement, &proof, admission.0, admission.1);
        let _ = replay_bytes_in::<RecordedTranscript, _, _>(request, &mut replay).unwrap();
        assert!(!sends.sent.is_empty() && replay.log.len() == sends.sent.len());
        assert!(replay.log.iter().all(|(_, _, width, reads)| width == reads));
    }
}
