//! Bytecode-hosted Keccak link replay through the memory batches and port wire.

use super::{transcript, Early};
use crate::memory_verify::{verify_read, verify_value};
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::transparent::TransparentBits;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::{BinaryJoltPlane, BinaryJoltWitness, TraceRef, WitnessTraceRef};
use binary_jolt_prover::prover::backend::PortPartition;
use binary_jolt_prover::prover::{CpuBackend, ProverPreprocessing};
use binary_jolt_prover::stages::link::keccak::framework::KeccakChain;
use binary_jolt_prover::stages::{memory, router, spartan};
use binary_jolt_prover::state::BinaryProofState;
use binary_jolt_prover::test_programs::{program_fixture, Program};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::{
    PhaseNonces, PhaseSite, PlannedPhase, VectorProver, VectorVerifier,
};
use binary_jolt_verifier::points::PointsError;
use binary_jolt_verifier::proof::{
    BatchProof, BytecodeAddressValues, ImageBatchProof, ReadCheckingValues, StaticColumns,
    ValEvaluationValues,
};
use binary_jolt_verifier::stages::engine::Decoded;
use binary_jolt_verifier::stages::link::keccak::framework as verifier;
use binary_jolt_verifier::stages::link::keccak_port::link::{EarlyLink, KeccakPortProof};
use binary_jolt_verifier::stages::memory::bytecode::verify::{
    self as bytecode_verify, Group, Shape,
};
use binary_jolt_verifier::stages::memory::image::verify as image_verify;
use binary_jolt_verifier::stages::memory::value::verify::SnapshotEvaluations;
use binary_jolt_verifier::stages::router::cycles::verify::Output as RouterCycles;
use binary_jolt_verifier::stages::router::slots::verify::Output as RouterSlots;
use binary_jolt_verifier::statement::{CheckedInputs, KeccakPortFamily, Statement};
use binary_jolt_verifier::transcript::RecordedTranscript;
use jolt_field::{One, F128};
use jolt_kernels::KernelContext;
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;

type Kernels<'a> =
    KernelContext<'a, F128, BinaryJoltBackend<F128>, BinaryJoltPlane, BinaryProofState>;

/// The counting loop at the guest's `log T`, which hosts `memory.bytecode`:
/// that batch reads the router shapes and claims a port fixture lacks.
struct Host {
    preprocessing: ProverPreprocessing<TransparentBits>,
    statement: Statement,
    witness: BinaryJoltWitness,
}

/// The host's proof from `memory.read` on: the transcript and vector state
/// it starts from, the router outputs it reads, its memory batches, the port
/// payload and the transcript's next challenge.
struct Hosted {
    start: RecordedTranscript,
    nonces: PhaseNonces,
    slots: RouterSlots,
    cycles: RouterCycles,
    read: BatchProof<ReadCheckingValues>,
    image: ImageBatchProof,
    value: BatchProof<ValEvaluationValues>,
    bytecode: BatchProof<BytecodeAddressValues>,
    port: KeccakPortProof,
    challenge: F128,
}

impl Host {
    fn new(log_T: usize) -> Self {
        let (statement, preprocessing, witness) =
            program_fixture(Program::CountingLoop, log_T as u8);
        Self {
            preprocessing,
            statement,
            witness,
        }
    }

    fn checked(&self) -> CheckedInputs<'_, TransparentBits> {
        let log_K_ram = self.witness.layout().log_K_ram() as u8;
        CheckedInputs::of_statement(
            &self.preprocessing,
            &self.statement,
            self.witness.trace_exponent().unwrap(),
            log_K_ram,
            self.witness.final_pc(),
        )
        .unwrap()
    }

    fn trace(&self) -> TraceRef<'_, u64> {
        let WitnessTraceRef::Narrow(trace) = self.witness.trace() else {
            panic!("the counting loop fits 64-bit digits");
        };
        trace
    }

    /// Batches `spartan.outer` and the two routers on a fresh transcript.
    fn upstream<'a>(
        &'a self,
        checked: &CheckedInputs<'_, TransparentBits>,
        backend: &'a BinaryJoltBackend<F128>,
    ) -> (Kernels<'a>, RecordedTranscript, RouterSlots, RouterCycles) {
        let routes = self.preprocessing.verifier();
        let routes = routes.route_tensors(self.witness.layout(), false).unwrap();
        let state = self
            .preprocessing
            .statics()
            .proof_state(self.trace(), &routes);
        let plane = Box::new(self.trace().plane_view());
        let mut kernels = KernelContext::with_plane(backend, plane, state.unwrap());
        let mut prover = transcript();
        let plan = checked
            .phase_plan()
            .unwrap()
            .into_iter()
            .filter(|phase| phase.site() == PhaseSite::F2)
            .collect();
        let mut vectors = VectorProver::for_statement(plan);
        let (_, spartan_outer_output) =
            spartan::lane::prove(checked, &mut kernels, &mut prover, &mut vectors).unwrap();
        let (_, slots) =
            router::slots::prove(checked, &mut kernels, &mut prover, &spartan_outer_output)
                .unwrap();
        let (_, cycles) = router::cycles::prove(
            checked,
            &mut kernels,
            (&mut prover, &mut vectors),
            &spartan_outer_output,
            &slots,
        )
        .unwrap();
        let _ = vectors.finish().unwrap();
        (kernels, prover, slots, cycles)
    }

    fn phases(
        checked: &CheckedInputs<'_, TransparentBits>,
        early: &Early,
    ) -> Result<Vec<PlannedPhase>, BinaryJoltVerifierError> {
        let mut plan = early.native_plan();
        plan.extend(
            checked.phase_plan()?.into_iter().filter(|phase| {
                matches!(phase.site(), PhaseSite::Output | PhaseSite::RegisterRead)
            }),
        );
        plan.extend(early.record_plan());
        Ok(plan)
    }

    /// The memory batches with `early`'s chain hosted by `memory.bytecode`
    /// under the public `groups`, then the port tail, on the upstream transcript.
    fn prove(
        &self,
        early: &Early,
        link: &EarlyLink<'_>,
        groups: &[Group],
    ) -> Result<Hosted, BinaryJoltProverError> {
        let checked = self.checked();
        let backend = BinaryJoltBackend::optimized();
        let (mut kernels, mut prover, slots, cycles) = self.upstream(&checked, &backend);
        let mut vectors = VectorProver::for_statement(Self::phases(&checked, early).unwrap());
        let start = prover.fork();
        let records = &early.records;
        let mut chain = KeccakChain::port(
            vec![PortPartition {
                shape: &early.shape,
                geometry: &early.geometry,
                records,
            }],
            &early.traced.events,
            (&mut prover, &mut vectors),
            &CpuBackend,
        )
        .unwrap();
        let (r_bit, r_3) = (link.r_bit, link.r_3);
        let read = memory::read::prove_with_ports(
            &checked,
            &mut kernels,
            &mut prover,
            &mut vectors,
            &slots,
            slots.memory.clone(),
            &cycles,
        )
        .unwrap();
        let (image, memory_image_output) =
            memory::image::prove(&checked, &mut kernels, &mut prover, &slots, &read.output)
                .unwrap();
        let (value, memory_value_output) = memory::value::prove_with_snapshots(
            &checked,
            &mut kernels,
            &mut prover,
            &slots,
            &read.output,
            Some(&memory_image_output),
            &SnapshotEvaluations::default(),
        )
        .unwrap();
        let (bytecode, _) = memory::bytecode::prove_hosting(
            &checked,
            &mut kernels,
            &mut prover,
            &slots,
            &cycles,
            &read.output,
            &memory_value_output,
            groups,
            |prover, kernels| {
                chain.prepare_host(
                    std::slice::from_ref(link),
                    r_bit,
                    r_3,
                    prover,
                    &mut vectors,
                    kernels,
                )
            },
        )?;
        chain.finish_host(r_3, &mut kernels).unwrap();
        let (port, _) = chain.finish().unwrap();
        Ok(Hosted {
            start,
            nonces: vectors.finish().unwrap(),
            slots,
            cycles,
            read: read.proof,
            image,
            value,
            bytecode,
            port,
            challenge: prover.challenge().unwrap(),
        })
    }

    /// The verifier's memory batches and tail of `hosted` with `port` as the
    /// payload, returning the transcript's next challenge.
    fn verify(
        &self,
        early: &Early,
        link: &EarlyLink<'_>,
        hosted: &Hosted,
        port: &KeccakPortProof,
    ) -> Result<F128, BinaryJoltVerifierError> {
        let checked = self.checked();
        let mut transcript = hosted.start.fork();
        let mut vectors =
            VectorVerifier::planned(hosted.nonces.clone(), Self::phases(&checked, early)?);
        let tables = [KeccakPortFamily {
            shape: early.shape.clone(),
            rects: early.geometry.port().rects.clone(),
        }];
        let mut chain = verifier::KeccakChain::port(
            &tables,
            std::slice::from_ref(&early.geometry),
            port,
            (&mut transcript, &mut vectors),
        )?;
        let (r_bit, r_3, slots) = (link.r_bit, link.r_3, &hosted.slots);
        let read = verify_read(
            &checked,
            &hosted.read,
            &mut transcript,
            &mut vectors,
            slots,
            &hosted.cycles,
        )?;
        let memory_read_output = &read;
        let memory_image_output = image_verify::verify(
            &checked,
            &hosted.image,
            &mut transcript,
            slots,
            memory_read_output,
        )?;
        let memory_value_output = verify_value(
            &checked,
            &hosted.value.values,
            &hosted.value.rounds,
            &mut transcript,
            slots,
            memory_read_output,
            Some(&memory_image_output),
            &SnapshotEvaluations::default(),
            Default::default(),
        )?;
        let inputs = bytecode_verify::from_upstream(
            &checked,
            slots,
            &hosted.cycles,
            memory_read_output,
            &memory_value_output,
            None,
        )?;
        let draws =
            bytecode_verify::draw_host_challenges(&checked, &inputs.batch, &mut transcript)?;
        let link = std::slice::from_ref(link);
        let early = chain.prepare_host(link, r_bit, r_3, &mut transcript, &mut vectors)?;
        let values = &hosted.bytecode.values;
        let columns = values.columns.as_ref().map(|columns| &columns.0);
        let mut fields = vec![values.address_claim];
        fields.extend(columns.into_iter().flatten());
        fields.extend(
            port.records
                .iter()
                .flat_map(|record| record.outputs.clone()),
        );
        let senders = early.senders().into_iter().map(|p| Box::new(p) as _);
        let shape = Shape {
            senders: senders.collect(),
            columns: Some(columns.map(Vec::len)),
        };
        let rounds = &hosted.bytecode.rounds;
        let mut evidence = Decoded::hosted("memory.bytecode", &mut transcript, rounds, fields);
        let domain = &mut ClearDomain;
        let (.., endpoints) = bytecode_verify::verify(
            &checked,
            inputs.view(),
            &draws,
            &shape,
            (&mut evidence, domain),
        )?;
        chain.finish_host(r_3, &endpoints)?;
        let _claims = chain.finish()?;
        Ok(transcript.challenge().unwrap())
    }
}

// keep: (e) the Bytecode-hosted early link binds the port address and the
// next challenge; a short record fails its partition's dimension check, a
// committed proof without static columns fails the typed
// column-mode check after the rounds, one with 257 the fold's dimension check,
// and one with none the terminal's opening check; the prover refuses members outside
// the public groups or with the LinkWeights and LinkCount checks in swapped places;
// and the structured read reports a missing final RAM claim after the rounds
// with main's error, behind an earlier round fault
#[test]
fn keccak_port_link_proves_in_bytecode() {
    let mut early = Early::new();
    let host = Host::new(early.traced.log_T);
    let checked = host.checked();
    let backend = BinaryJoltBackend::optimized();
    let (_, _, slots, cycles) = host.upstream(&checked, &backend);
    early.r_bit = slots.x[..6].to_vec();
    early.r_3 = cycles.r_3().to_vec();
    let inputs = early.inputs(&early.records);
    let link = early.link(&inputs);
    let groups = Group::records([&early.shape], None, &[]).unwrap();
    let mut hosted = host.prove(&early, &link, &groups).unwrap();
    let verify = |hosted: &Hosted, port: &_| host.verify(&early, &link, hosted, port);
    assert_eq!(verify(&hosted, &hosted.port).unwrap(), hosted.challenge);
    let mut perturbed = hosted.port.clone();
    perturbed.records[0].address += F128::one();
    assert!(verify(&hosted, &perturbed).is_err());
    let mut short = hosted.port.clone();
    let outputs = &mut short.records[0].outputs;
    outputs.truncate(outputs.len() - 1);
    assert!(
        matches!(verify(&hosted, &short), Err(BinaryJoltVerifierError::Verifier(
        VerifierError::StageClaimSumcheckFailed { reason, .. },
    )) if reason == "Keccak early link dimensions")
    );
    let columns = hosted.bytecode.values.columns.clone().unwrap().0;
    let long = [columns, vec![F128::one()]].concat();
    for (sent, reason) in [
        (
            None,
            "static columns differ from the program mode".to_owned(),
        ),
        (
            Some(long),
            PointsError::Dimension {
                expected: 256,
                actual: 257,
            }
            .to_string(),
        ),
        (Some(Vec::new()), String::new()),
    ] {
        hosted.bytecode.values.columns = sent.map(StaticColumns);
        let failure = verify(&hosted, &hosted.port);
        let expected = match &failure {
            Err(BinaryJoltVerifierError::Verifier(VerifierError::StageClaimSumcheckFailed {
                stage,
                reason: actual,
            })) => stage == "BytecodeReadAddress" && *actual == reason,
            Err(BinaryJoltVerifierError::Verifier(VerifierError::MissingOpeningClaim {
                ..
            })) => reason.is_empty(),
            _ => false,
        };
        assert!(expected, "{failure:?}");
    }
    let mut swapped = groups.clone();
    swapped[0].relations.swap(0, 1);
    for groups in [Group::for_checked(&checked).unwrap(), swapped] {
        let refused = host.prove(&early, &link, &groups);
        assert!(matches!(refused, Err(BinaryJoltProverError::Verifier(
            BinaryJoltVerifierError::Verifier(VerifierError::StageClaimSumcheckFailed { reason, .. }),
        )) if reason == "the queued members do not match the public groups"));
    }
    let error = |hosted: &Hosted| {
        let error = host
            .verify(&early, &link, hosted, &hosted.port)
            .unwrap_err();
        format!("{error:?}")
    };
    let failed = |reason: &str| {
        let (stage, reason) = ("memory.read".to_owned(), reason.to_owned());
        let error = VerifierError::StageClaimSumcheckFailed { stage, reason };
        format!("{:?}", BinaryJoltVerifierError::from(error))
    };
    hosted.read.values.ram_final = None;
    let reason = "a present member is missing a claim, point or challenge for its final claim";
    assert_eq!(error(&hosted), failed(reason));
    let rounds = &mut hosted.read.rounds.round_polynomials;
    let reason = format!(
        "expected {} rounds, proof contains {}",
        rounds.len(),
        rounds.len() - 1
    );
    let _ = rounds.pop();
    assert_eq!(error(&hosted), failed(&reason));
}
