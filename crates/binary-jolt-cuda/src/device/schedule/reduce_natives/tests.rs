#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::cell::Cell;

use super::*;
use crate::device::schedule::TailMode;
use crate::device::Device;
use binary_jolt_arith::{Addon, Configuration};
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::BitsCommitmentProver;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::optimized::source::SourcePreparation;
use binary_jolt_prover::plane::{BinaryJoltWitness, DigitWord};
use binary_jolt_prover::prover::backend::{
    BatchProof, BitsColumns, ReduceCyclesBatchOutput, ReduceCyclesInputs, TensorClaim,
};
use binary_jolt_prover::prover::{
    prove_admitted_in, ClearSends, CpuBackend, CpuKernels, ProverPreprocessing, ProvingBackend,
};
use binary_jolt_prover::recorder::ClaimRecorder;
use binary_jolt_prover::test_programs::{program_words_fixture_with_facts, Program};
use binary_jolt_transcript::schedule::{
    extract, replay_stream, Channel, ClaimChannels, EndState, Output as Wire, ProducerInputs, Run,
    Values,
};
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::program::{Isa, MachineConfig, ProgramMode};
use binary_jolt_verifier::stages::reduce::cycles::verify::from_upstream;
use binary_jolt_verifier::stages::reduce::cycles::{
    ReduceCyclesBatchChallenges, ReduceCyclesBatchInputClaims, ReduceCyclesBatchSumchecks,
};
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::transcript::PreparedTranscript;
use binary_jolt_verifier::verifier::{
    verify as verify_proof, ByteAdmission, Single, VerifyRequest,
};
use binary_jolt_verifier::whir::params::ParameterSet;
use binary_jolt_verifier::whir::WhirBits;
use jolt_field::One;
use jolt_poly::CompressedPoly;
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

type Batch = ReduceCyclesBatchSumchecks<F128>;
type Challenges = ReduceCyclesBatchChallenges<F128>;
type Claims = ReduceCyclesBatchInputClaims<F128>;
type Proved = (BatchProof<BitsColumns>, Vec<F128>);
type Relations<'a> = (&'a Batch, &'a Claims, &'a Challenges);
type Runner = fn(
    usize,
    &Layout,
    Relations<'_>,
    &[BitsRow],
    &mut ProverState<LaneKeccak>,
    &mut Wire,
) -> Proved;

const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded reduce natives");

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn schedule(batch: &Batch, challenges: &Challenges, claims: &Claims) -> Schedule {
    let channels = ClaimChannels {
        inputs: Channel::Private,
        outputs: Channel::Public,
    };
    let degrees = batch.degree_schedule().unwrap();
    extract(
        ClaimRecorder::default(),
        channels,
        &degrees,
        &[F128::one(); SHEET_COLUMNS],
        |rec, tape| {
            batch
                .begin_batch(claims, challenges, rec, tape)
                .map(|(head, _)| head)
        },
    )
    .unwrap()
}

fn values(schedule: &Schedule, claims: [F128; MEMBERS]) -> Values {
    let mut fields = vec![None; schedule.slot_counts().0 as usize];
    let inputs = schedule.batch_claim().unwrap().inputs;
    assert_eq!(inputs.len as usize, MEMBERS);
    for (k, claim) in claims.into_iter().enumerate() {
        fields[inputs.start as usize + k] = Some(claim);
    }
    let mut values = Values::new(fields, Vec::new());
    values.mark_derived(inputs).unwrap();
    values
}

fn natives<'a>(
    batch: &'a Batch,
    claims: &'a Claims,
    challenges: &'a Challenges,
) -> NativesInputs<'a> {
    NativesInputs {
        bytecode: &batch.bytecode_read_cycle,
        ram: &batch.ram_ra_product,
        ram_challenges: &challenges.ram_ra_product,
        bits: &batch.bits_reduction,
        bits_claims: &claims.bits_reduction,
        bits_challenges: &challenges.bits_reduction,
        mirror: &batch.chunk_mirror,
        mirror_challenges: &challenges.chunk_mirror,
    }
}

fn receipt(run: &Run, log_t: usize) -> Proved {
    let proof = BatchProof {
        rounds: CompressedSumcheckProof {
            round_polynomials: (run.records.rounds.iter())
                .map(|m| CompressedPoly::new(m.compressed.clone()))
                .collect(),
            pow_nonces: run.records.nonces.iter().flatten().copied().collect(),
        },
        values: BitsColumns(run.records.computed.clone()),
    };
    (
        proof,
        run.records.squeezed[MEMBERS..MEMBERS + log_t].to_vec(),
    )
}

fn run_on_device(
    schedule: &Schedule,
    layout: &Layout,
    inputs: &NativesInputs<'_>,
    rows: &[BitsRow],
    values: &Values,
    start: &EndState,
) -> Run {
    let mut shape = Shape::new(rows.len().trailing_zeros(), 1, Vec::new());
    let declaration = NativesDeclaration::new(&mut shape, schedule.clone(), layout, 0..=0).unwrap();
    let device = Device::new(0, &shape).unwrap();
    let ctx = device.begin().unwrap();
    let prepared = declaration.prepare(&ctx, inputs, rows).unwrap();
    assert_eq!(
        prepared.launches(TailMode::Auto).unwrap(),
        declaration.lowered.spans.len()
    );
    prepared.run(start, values, TailMode::Auto).unwrap()
}

fn prove_on_device(
    log_t: usize,
    layout: &Layout,
    (batch, claims, challenges): Relations<'_>,
    rows: &[BitsRow],
    transcript: &mut ProverState<LaneKeccak>,
    out: &mut Wire,
) -> Proved {
    let schedule = schedule(batch, challenges, claims);
    let inputs = natives(batch, claims, challenges);
    let (head, _) = batch
        .begin_batch(
            claims,
            challenges,
            &mut ClaimRecorder::default(),
            &mut tape(),
        )
        .unwrap();
    let input_claims: [F128; MEMBERS] = std::array::from_fn(|k| head.members[k].input_claim);
    let values = values(&schedule, input_claims);
    let start = EndState::capture(transcript).unwrap();
    let run = run_on_device(&schedule, layout, &inputs, rows, &values, &start);
    let wire: Vec<F128> = (run.records.rounds.iter())
        .flat_map(|m| m.compressed.clone())
        .collect();
    let first = (2 * MEMBERS + log_t) as u32;
    let columns = |slot: u32, _: ProducerInputs<'_>| {
        let column = slot.checked_sub(first);
        let value = column.and_then(|k| run.records.computed.get(k as usize));
        value.copied().ok_or(Failure::Sink)
    };
    let _ = replay_stream(
        &schedule,
        transcript,
        &mut values.clone(),
        &run,
        &wire,
        columns,
        out,
    )
    .unwrap();
    receipt(&run, log_t)
}

struct Tap(Runner, Cell<usize>);

impl ProvingBackend for Tap {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = S::DispatchState;
    type Resident = ();

    fn from_host_state<S: BitsCommitmentProver>(state: S::DispatchState) -> S::DispatchState {
        state
    }

    fn host_state<S: BitsCommitmentProver>(
        state: S::DispatchState,
    ) -> Result<S::DispatchState, S::DispatchState> {
        Ok(state)
    }

    fn reduce_cycles_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (transcript, wire): (&mut T, &mut Wire),
        inputs: ReduceCyclesInputs<'_>,
        families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
        host: impl FnOnce(
            Vec<TensorClaim>,
            &mut T,
            &mut CpuKernels<'_, D>,
        ) -> Result<(), BinaryJoltProverError>,
        _sends: &mut Self::Sink,
    ) -> Result<(BitsColumns, ReduceCyclesBatchOutput), BinaryJoltProverError> {
        let upstream = from_upstream(
            checked,
            inputs.router_slots,
            inputs.router_cycles,
            inputs.memory_read,
            inputs.memory_value,
            inputs.memory_bytecode,
        )?
        .with_bridge(inputs.bridge);
        let family_claims = families(transcript)?;
        let challenges =
            (upstream.batch.draw_challenges(transcript)).map_err(BinaryJoltVerifierError::from)?;
        host(family_claims, transcript, kernels)?;
        let claims = upstream.claims.concrete();
        let relations = (&upstream.batch, &claims, &challenges);
        let rows = inputs.witness.bits().unwrap();
        let native = transcript.integer_prover_transcript();
        let (proof, point) = (self.0)(
            checked.log_T(),
            checked.layout(),
            relations,
            rows,
            native,
            wire,
        );
        self.1.set(self.1.get() + 1);
        Ok((proof.values, ReduceCyclesBatchOutput { point }))
    }
}

fn prove(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    proving: &impl ProvingBackend<Sink = ClearSends>,
) -> Vec<u8> {
    let backend = BinaryJoltBackend::optimized();
    let proof = prove_admitted_in(
        preprocessing,
        statement,
        witness,
        None,
        &backend,
        proving,
        &ParameterSet::default(),
        SourcePreparation::Cpu,
        |_| {},
    )
    .unwrap();
    let verifier = preprocessing.verifier();
    verify_proof(VerifyRequest::bytes(
        verifier,
        statement,
        &proof,
        ByteAdmission::Execution,
        Single::default(),
    ))
    .unwrap();
    proof
}

// keep: (c) on a device, each configuration's native batch proves through ProofContext with the CPU's bytes
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn device_natives_prove_with_cpu_bytes() {
    let (rv64i, m) = (Configuration::RV64I, Configuration::RV64I.with(Addon::M));
    let mask = Configuration::from_mask(63).unwrap();
    for configuration in [rv64i, m, mask] {
        let program = Program::CountingLoop;
        let (statement, preprocessing, witness, _) = program_words_fixture_with_facts(
            program,
            7,
            program.words(),
            3,
            ProgramMode::Committed,
            configuration,
        );
        let check = |preprocessing: &ProverPreprocessing<WhirBits>| {
            let cpu = prove(preprocessing, &statement, &witness, &CpuBackend);
            let tap = Tap(prove_on_device, Cell::new(0));
            let folded = prove(preprocessing, &statement, &witness, &tap);
            assert_eq!(tap.1.get(), 1, "one native batch");
            assert!(
                folded == cpu,
                "{configuration:?}: proof bytes differ from the CPU's"
            );
        };
        check(&preprocessing);
        for suite in HashSuite::ALL.into_iter().filter(|_| configuration == mask) {
            let r = rows::fixture_for(configuration, 2, suite).unwrap();
            let machine = MachineConfig {
                program: ProgramMode::Committed,
                isa: Isa::default(),
            };
            let descriptor = ProverPreprocessing::new_descriptor(
                preprocessing.bytecode().clone(),
                preprocessing.image(),
                machine,
                (),
                r.digest(),
                &Admission::admit(DescriptorPolicy::experimental(), &r.encode()).unwrap(),
                preprocessing.program().metadata().entry_pc,
            );
            check(&descriptor.unwrap());
        }
    }
}
