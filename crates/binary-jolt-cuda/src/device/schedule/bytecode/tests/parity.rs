//! Real proofs with folded native bytecode or a replayed heterogeneous batch.

use std::sync::Arc;

use super::hosted::{RecordSchedule, Source};
use super::projection::{
    hosted_groups, Family, Group, ProjectionPlan, ResidentProjection, Sources,
};
use super::*;
use crate::device::fits;
use crate::test_fixture::prepare_elf;
use binary_jolt_arith::{Addon, Bytecode};
use binary_jolt_kernels::source::CycleSource;
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::BitsCommitmentProver;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::optimized::source::SourcePreparation;
use binary_jolt_prover::plane::{BinaryJoltWitness, DigitWord};
use binary_jolt_prover::prover::backend::{
    LinkWitness, MemoryBytecodeInputs, RouterCyclesBatchOutput, RouterSlotsBatchOutput,
    SpartanOuterBatchOutput,
};
use binary_jolt_prover::prover::{
    prove_admitted_in, wire_log, ClearSends, CpuBackend, CpuKernels, ProverPreprocessing,
    ProvingBackend,
};
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::state::{BinaryProofState, Host, PublishHosted, TakeHosted, WithState};
use binary_jolt_prover::test_programs::{asm, program_words_fixture_with_facts, Program};
use binary_jolt_transcript::event::Checked;
use binary_jolt_transcript::schedule::{run_host_stream, EndState, Output as Wire};
use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
use binary_jolt_verifier::bitz::bridge::ports::OwnedPortPrefix;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, Face};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::{
    GroupKind, PhaseNonces, PhaseSite, PhaseTable, VectorChallenges, VectorProver, VectorVerifier,
};
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::program::{Isa, MachineConfig, ProgramMode};
use binary_jolt_verifier::proof::PortBatchProof;
use binary_jolt_verifier::proof::RouterCycleValues;
use binary_jolt_verifier::public::bytecode::packed_bytecode_columns;
use binary_jolt_verifier::stages::engine::Decoded;
use binary_jolt_verifier::stages::memory::bytecode::verify::{
    self, Inputs, Output, Sender, Shape as Members,
};
use binary_jolt_verifier::stages::reduce::ports::{prepare_ports, LateInputs};
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::transcript::{static_columns, PreparedTranscript};
use binary_jolt_verifier::verifier::{
    verify as verify_proof, ByteAdmission, Single, VerifyRequest,
};
use binary_jolt_verifier::whir::params::ParameterSet;
use binary_jolt_verifier::whir::WhirBits;

use crate::backend::memory::composite::replay;
use jolt_transcript::ClearDomain;
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

const BATCH: Host = Host::Bytecode;

type Proved = (
    BatchProof<BytecodeAddressValues>,
    MemoryBytecodeBatchOutputClaims<F128>,
    MemoryBytecodeBatchOutputPoints<F128>,
);

enum Probe {
    Folded(Arc<Bytecode>),
    Hosted(Box<Reference>),
}

struct Reference {
    router: RefCell<Option<RouterCycleValues>>,
    rounds: CompressedSumcheckProof<F128>,
    outputs: Vec<F128>,
    ports: Vec<u64>,
}

#[derive(Debug)]
struct Scratch(usize);

impl ProjectionPlan for Scratch {
    fn scratch_fields(&self) -> usize {
        self.0
    }

    fn prepare<'a>(
        &'a self,
        _: Sources<'a>,
        _: &'a [Box<dyn HostedProver>],
    ) -> Result<Box<dyn ResidentProjection + 'a>, BinaryJoltProverError> {
        Err(BinaryJoltProverError::Device("planning only".into()))
    }
}

fn planned_bytes<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    members: &[Box<dyn HostedProver>],
    all: bool,
) -> u64 {
    let mut shape = Shape::new(checked.log_T() as u32, 1, vec![]);
    shape.memory_bytecode(checked.log_K_bytecode()).unwrap();
    shape
        .hosted_bytecode(checked, |_, group, _| {
            let scratch = all || matches!(group.family, Family::Binary { .. });
            Ok(Box::new(Scratch(if scratch { 1 << 24 } else { 0 })))
        })
        .unwrap();
    shape.validate_hosted_bytecode(checked, members).unwrap();
    fits(&shape).unwrap().bytes()
}

type Columns<'a> = Box<dyn FnOnce(&[F128]) -> Vec<F128> + 'a>;

struct CpuMessages<'a> {
    rounds: &'a [CompressedPoly<F128>],
    batch: BatchClaim,
    outputs: Vec<F128>,
    /// A public program's static columns at the drawn point, which its
    /// proof leaves out.
    columns: Option<Columns<'a>>,
}

impl OpSink for CpuMessages<'_> {
    fn round_message(
        &mut self,
        round: u32,
        inputs: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        let claims = inputs.values.read(self.batch.inputs)?;
        let (coeffs, point) = inputs.recorded.squeezed.split_at(claims.len());
        let initial = claims
            .iter()
            .zip(coeffs)
            .map(|(&x, &c)| x * c)
            .sum::<F128>();
        let claim = self
            .rounds
            .iter()
            .zip(point)
            .fold(initial, |claim, (p, &r)| p.decompress(claim).evaluate(r));
        let poly = &self.rounds[round as usize];
        Ok(RoundMessage {
            compressed: poly.coeffs_except_linear_term().to_vec(),
            omitted: poly
                .decompress(claim)
                .coefficients()
                .get(1)
                .copied()
                .unwrap_or_default(),
        })
    }

    fn computed_field(&mut self, _: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        let index = inputs.recorded.computed.len();
        if let Some(columns) = self.columns.take_if(|_| index == 1) {
            let columns = columns(inputs.recorded.squeezed);
            drop(self.outputs.splice(1..1, columns));
        }
        self.outputs.get(index).copied().ok_or(Failure::Sink)
    }
}

impl Probe {
    fn fold<S: BitsCommitmentScheme, D: DigitWord>(
        bytecode: &Bytecode,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (transcript, out): (&mut ProverState<LaneKeccak>, &mut Wire),
        admitted: &Inputs,
        challenges: &MemoryBytecodeBatchChallenges<F128>,
    ) -> Proved {
        let cycles = 1 << checked.log_T();
        let indices: Vec<u32> =
            kernels.apply_state(WithState(|state: &mut BinaryProofState<D>| {
                let trace = state.prepare_source().unwrap();
                let index = |cycle| u32::try_from(trace.source().bytecode_index(cycle)).unwrap();
                (0..cycles).map(index).collect()
            }));
        let translation = Translation::new(checked, admitted, challenges).unwrap();
        let (batch, claims) = (&admitted.batch, &admitted.claims);
        let job = BytecodeJob::new(batch, claims, challenges, bytecode, &indices)
            .unwrap()
            .for_plan(&translation)
            .unwrap();
        let plan = job.plan();
        let mut canonical = tape();
        canonical.duplex_sponge_state = transcript.duplex_sponge_state.clone();
        let (run, launches) = folded(&job, plan.lowered(), transcript).unwrap();
        assert_eq!(launches, super::launches(plan));
        // From the same sponge, the coalesced run replays on the recorder's
        // one-claim-per-absorb schedule to the run's end state, sending each
        // event of the verifier's plan once and in order.
        let mut sends = Checked::new(ClearSends, translation.events());
        let (reduced, _) =
            replay_plain(&job, &translation, &run, (&mut canonical, out, &mut sends)).unwrap();
        let ClearSends = sends.finish().unwrap();
        assert_eq!(EndState::capture(&canonical), EndState::capture(transcript));
        let committed = checked.preprocessing().key().is_some();
        receipt(&run, &reduced.point, committed).unwrap()
    }

    fn hosted<S: BitsCommitmentScheme, D: DigitWord>(
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (transcript, out): (&mut ProverState<LaneKeccak>, &mut Wire),
        (upstream, inputs): (&MemoryBytecodeInputs<'_>, &Inputs),
        (reference, mut prelude): (&Reference, ProverState<LaneKeccak>),
        challenges: &MemoryBytecodeBatchChallenges<F128>,
    ) -> Proved {
        let mut cpu = tape();
        cpu.duplex_sponge_state = transcript.duplex_sponge_state.clone();
        let members = kernels.apply_state(TakeHosted(BATCH)).unwrap();
        // Simultaneous requests by the three projections reserve one scratch table.
        assert_eq!(
            planned_bytes(checked, &members, true),
            planned_bytes(checked, &members, false)
        );
        let groups = hosted_groups(checked).unwrap();
        assert!(checked.families().has_integer_records());
        assert_eq!(checked.families().binary().len(), 1);
        assert_eq!(checked.port_families().families().len(), 2);
        let widths = groups.iter().flat_map(Group::widths).collect::<Vec<_>>();
        let schedule = RecordSchedule::from_hosting(
            checked.log_K_bytecode(),
            &checked.hosting().unwrap(),
            &widths,
        )
        .unwrap();
        let native = BytecodeSchedule::new(&inputs.batch, &inputs.claims, challenges).unwrap();
        let records = members.iter().map(|m| m.input_claim()).collect::<Vec<_>>();
        let mut values = schedule.values(native.input_claim, &records).unwrap();
        let translation = Translation::new(checked, inputs, challenges).unwrap();
        translation
            .derive(schedule.schedule(), &mut values)
            .unwrap();
        let router_values = reference.router.take().unwrap();
        let view = checked.bytecode_view().unwrap();
        let log_k = checked.log_K_bytecode();
        let columns = view.rows().is_some().then(|| {
            Box::new(move |squeezed: &[F128]| {
                let point = &squeezed[squeezed.len() - log_k..];
                packed_bytecode_columns(view.rows().unwrap(), point, view.configuration()).unwrap()
            }) as Columns
        });
        let mut messages = CpuMessages {
            rounds: &reference.rounds.round_polynomials,
            batch: schedule.schedule().batch_claim().unwrap(),
            outputs: reference.outputs.clone(),
            columns,
        };
        // The CPU's messages stand in for the device run, which the records
        // route sends on the verifier's plan and replays under its mask.
        let mut device = tape();
        device.duplex_sponge_state = transcript.duplex_sponge_state.clone();
        let mut run = run_host_stream(
            schedule.schedule(),
            &mut device,
            &mut values.clone(),
            &mut messages,
            &mut Wire::default(),
        )
        .unwrap();
        let mut sends = Checked::new(ClearSends, translation.events());
        let send = |rounds: &[F128], computed: &[F128]| {
            Ok(translation.send(&mut sends, (rounds, computed)).unwrap())
        };
        let _ = replay(
            schedule.schedule(),
            (transcript, out, send),
            &mut values,
            &run,
        )
        .unwrap();
        let ClearSends = sends.finish().unwrap();
        let binary_spec = members[1]
            .device_spec()
            .and_then(|spec| match spec {
                HostedDeviceSpec::BinaryRecord(spec) => Some(spec),
                _ => None,
            })
            .unwrap();
        let (coefficients, point) = run.records.squeezed.split_at(members.len() + 1);
        let spec = members
            .first()
            .and_then(|member| match member.device_spec() {
                Some(HostedDeviceSpec::RecordCheck(spec)) => Some(spec),
                _ => None,
            })
            .unwrap();
        let router = upstream.router_cycles;
        let late = LateInputs {
            draws: &router.ports,
            values: &router_values.ports,
            r_3: router.r_3(),
            keccak_addresses: &[],
        };
        let table = PhaseTable::hosted(
            checked.log_T(),
            checked.layout(),
            checked.program_shape().log_image_words(),
            &checked.hosting().unwrap(),
        )
        .unwrap();
        let nonces = reference.ports.clone();
        let plan = table
            .planned_phases()
            .into_iter()
            .filter(|p| matches!(p.site(), PhaseSite::BinaryRecords | PhaseSite::Ports))
            .collect::<Vec<_>>();
        let [mix, rounds, mirror]: [usize; 3] = plan[0]
            .groups()
            .iter()
            .copied()
            .map(GroupKind::len)
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let mut vectors = VectorVerifier::planned(PhaseNonces(nonces), plan);
        let tau = vectors
            .phase(&mut prelude, PhaseSite::BinaryRecords, |draws| {
                let _ = draws.linear_scalars(mix)?;
                let tau = draws.point_scalars(rounds)?;
                let _ = draws.linear_scalars(mirror)?;
                Ok::<_, BinaryJoltVerifierError>(tau)
            })
            .unwrap();
        assert_eq!(binary_spec.reduction.tau(), tau);
        let prefix = kernels
            .session()
            .port_replay()
            .and_then(|state| state.prefix.as_ref())
            .map(OwnedPortPrefix::as_prefix);
        let post_host = EndState::capture(&cpu).unwrap();
        let mut cursor = 2;
        let wires = groups
            .iter()
            .filter(|g| matches!(g.family, Family::Port { .. }))
            .map(|g| {
                let range = schedule
                    .outputs(Source::Record(cursor + g.sender), &values)
                    .unwrap();
                cursor += g.degrees.len();
                range
            })
            .collect::<Vec<_>>();
        let native = schedule.outputs(Source::Native, &values).unwrap();
        let public = checked.bytecode_view().unwrap().rows().is_some();
        let mut fields = native[..if public { 1 } else { native.len() }].to_vec();
        let records = [Source::Record(0), Source::Record(1)];
        fields.extend(
            records
                .map(|source| schedule.outputs(source, &values).unwrap())
                .concat(),
        );
        fields.extend(wires.concat());
        let proof = PortBatchProof {
            program_shape: Some(checked.program_shape()),
            fields: wires.iter().map(|wire| wire.to_vec()).collect(),
        };
        let (terminals, _) = prepare_ports(
            checked,
            (upstream.memory_read, upstream.memory_value),
            prefix.as_ref(),
            (&upstream.router_slots.x[..6], late, Some(router)),
            Some(&proof),
            &mut prelude,
            &mut vectors,
            |_, ports| {
                let records: [Box<dyn Sender<ClearDomain>>; 2] =
                    [Box::new(&spec.reduction), Box::new(binary_spec.reduction)];
                let ports = ports.iter().map(|port| Box::new(port) as _);
                let shape = Members {
                    senders: records.into_iter().chain(ports).collect(),
                    columns: None,
                };
                let mut evidence =
                    Decoded::hosted("memory.bytecode", &mut cpu, &reference.rounds, fields);
                let (_, _, spans, endpoints) = verify::verify_batch(
                    checked,
                    inputs.view(),
                    challenges,
                    &shape,
                    (&mut evidence, &mut ClearDomain),
                )?;
                Ok(schedule.terminals(&members, (&shape, &spans), endpoints, point, &values))
            },
        )
        .unwrap();
        vectors.finish().unwrap();
        assert_eq!(EndState::capture(&prelude).unwrap(), post_host);
        assert_eq!(run.end_state, EndState::capture(&cpu).unwrap());
        let terminals = terminals.unwrap();
        assert!(terminals
            .iter()
            .map(|t| t.coefficient)
            .eq(coefficients[1..].iter().copied()));
        kernels
            .apply_state(
                PublishHosted::from_device(BATCH, members, point, terminals, None).unwrap(),
            )
            .unwrap();
        run.records.computed.truncate(OUTPUTS);
        let native_point = &point[point.len() - checked.log_K_bytecode()..];
        receipt(&run, native_point, checked.preprocessing().key().is_some()).unwrap()
    }
}

impl ProvingBackend for Probe {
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

    fn router_cycles_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        witness: LinkWitness<'_>,
        channels: (&mut T, &mut VectorProver, &mut Wire),
        outer: &SpartanOuterBatchOutput,
        slots: &RouterSlotsBatchOutput,
        sends: &mut Self::Sink,
    ) -> Result<(RouterCycleValues, RouterCyclesBatchOutput), BinaryJoltProverError> {
        let (values, output) = CpuBackend
            .router_cycles_stream(checked, kernels, witness, channels, outer, slots, sends)?;
        if let Self::Hosted(reference) = self {
            assert!(reference.router.replace(Some(values.clone())).is_none());
        }
        Ok((values, output))
    }

    fn memory_bytecode_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (transcript, wire): (&mut T, &mut Wire),
        inputs: MemoryBytecodeInputs<'_>,
        host: impl FnOnce(
            &mut T,
            &mut CpuKernels<'_, D>,
            &mut Wire,
            &mut Self::Sink,
        ) -> Result<(), BinaryJoltProverError>,
        sends: &mut Self::Sink,
    ) -> Result<Output, BinaryJoltProverError> {
        let admitted = verify::from_upstream(
            checked,
            inputs.router_slots,
            inputs.router_cycles,
            inputs.memory_read,
            inputs.memory_value,
            inputs.bigint_lanes,
        )?;
        let batch = &admitted.batch;
        let challenges = verify::draw_host_challenges(checked, batch, transcript)?;
        let mut prelude = tape();
        prelude.duplex_sponge_state = transcript
            .integer_prover_transcript()
            .duplex_sponge_state
            .clone();
        host(transcript, kernels, wire, sends)?;
        let tape = transcript.integer_prover_transcript();
        let (_, claims, points) = match self {
            Self::Folded(bytecode) => {
                let members = kernels.apply_state(TakeHosted(BATCH)).unwrap();
                assert!(
                    members.is_empty(),
                    "the folded core proves no hosted member"
                );
                Self::fold(
                    bytecode,
                    checked,
                    kernels,
                    (tape, wire),
                    &admitted,
                    &challenges,
                )
            }
            Self::Hosted(reference) => Self::hosted(
                checked,
                kernels,
                (tape, wire),
                (&inputs, &admitted),
                (reference, prelude),
                &challenges,
            ),
        };
        let committed = checked.preprocessing().key().is_some();
        let column_point = committed
            .then(|| static_columns(transcript, Face::Bytecode))
            .transpose()
            .map_err(BinaryJoltVerifierError::from)?;
        let output = verify::finish(
            &ClearDomain,
            checked,
            batch,
            (claims.bytecode_read_address, points),
            &challenges,
            column_point,
        )?;
        Ok(output)
    }
}

/// Proves and verifies `statement`, returning the proof's bytes.
fn prove(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    proving: &impl ProvingBackend<Sink = ClearSends>,
) -> Vec<u8> {
    let proof = prove_admitted_in(
        preprocessing,
        statement,
        witness,
        None,
        &BinaryJoltBackend::optimized(),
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

/// `preprocessing`'s program in `mode` under the fixture row of `suite`.
fn descriptor(
    preprocessing: &ProverPreprocessing<WhirBits>,
    mode: ProgramMode,
    suite: HashSuite,
) -> ProverPreprocessing<WhirBits> {
    let configuration = preprocessing.bytecode().configuration();
    let rows = rows::fixture_for(configuration, 1 << mode as u8, suite).unwrap();
    let machine = MachineConfig {
        program: mode,
        isa: Isa::default(),
    };
    ProverPreprocessing::new_descriptor(
        preprocessing.bytecode().clone(),
        preprocessing.image(),
        machine,
        (),
        rows.digest(),
        &Admission::admit(DescriptorPolicy::experimental(), &rows.encode()).unwrap(),
        preprocessing.program().metadata().entry_pc,
    )
    .unwrap()
}

fn assert_cpu_bytes(
    preprocessing: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
) {
    let probe = Probe::Folded(Arc::clone(witness.bytecode()));
    let folded = prove(preprocessing, statement, witness, &probe);
    let cpu = prove(preprocessing, statement, witness, &CpuBackend);
    assert!(folded == cpu, "proof bytes differ");
}

// keep: (a) a proof whose memory.bytecode batch runs the coalesced schedule folded on the fake driver replays on the recorder's schedule and has the CPU's bytes: committed and public for RV64I, RV64IM and mask 63 under SHA3-256, and committed for mask 63 under Keccak-256
#[test]
fn folded_memory_bytecode_proofs_match_cpu_bytes() {
    let (rv64i, mask) = (Configuration::RV64I, Configuration::from_mask(63).unwrap());
    let program = Program::CountingLoop;
    for configuration in [rv64i, rv64i.with(Addon::M), mask] {
        for mode in [ProgramMode::Committed, ProgramMode::Public] {
            let (statement, preprocessing, witness, _) = program_words_fixture_with_facts(
                program,
                6,
                program.words(),
                3,
                mode,
                configuration,
            );
            assert_cpu_bytes(&preprocessing, &statement, &witness);
            if mode == ProgramMode::Committed && configuration == mask {
                let keccak = descriptor(&preprocessing, mode, HashSuite::Keccak256);
                assert_cpu_bytes(&keccak, &statement, &witness);
            }
        }
    }
}

// keep: (d) Occupied M, Zbc and both straddle families share one Bytecode
// transcript, committed and public, where the public proof skips the static
// columns and then sends the records' outputs
#[test]
fn hosted_memory_bytecode_proof_matches_cpu_bytes() {
    let configuration = Configuration::RV64I
        .with(Addon::M)
        .with(Addon::Zbc)
        .with(Addon::Zicclsm);
    let words = [
        asm::auipc(20, 0),
        asm::addi(20, 20, -8),
        asm::addi(2, 0, 3),
        asm::addi(4, 0, 5),
        0x0241_0433, // MUL
        0x0a41_1633, // CLMUL
        0x0a41_36b3, // CLMULH
        0x0a41_2733, // CLMULR
        asm::auipc(18, 1),
        asm::addi(19, 0, 7),
        asm::sd(18, 19, 7),
        asm::ld(19, 18, 7),
        asm::jolt_success(),
    ];
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let (f, _) = prepare_elf(&elf, configuration, 8).unwrap();
    let public = descriptor(&f.preprocessing, ProgramMode::Public, HashSuite::Sha3_256);
    for preprocessing in [&f.preprocessing, &public] {
        let (cpu, mut logs) =
            wire_log::capture(|| prove(preprocessing, &f.statement, &f.witness, &CpuBackend));
        let log = logs.pop().unwrap();
        let mut reference = Reference {
            router: RefCell::new(None),
            rounds: CompressedSumcheckProof {
                round_polynomials: Vec::new(),
                pow_nonces: Vec::new(),
            },
            outputs: Vec::new(),
            ports: Vec::new(),
        };
        for item in log {
            let bytes = &cpu[item.range];
            let fields = || {
                bytes
                    .as_chunks::<16>()
                    .0
                    .iter()
                    .map(|raw| F128::from_raw(u128::from_le_bytes(*raw)))
            };
            let nonce = || u64::from_le_bytes(bytes.try_into().unwrap());
            match (item.label, item.kind) {
                ("memory.bytecode", "fields") => reference
                    .rounds
                    .round_polynomials
                    .push(CompressedPoly::new(fields().collect())),
                ("memory.bytecode", "nonce") => reference.rounds.pow_nonces.push(nonce()),
                ("memory.bytecode", "output") => reference.outputs.extend(fields()),
                ("memory.bytecode.ports" | "binary.records", "nonce") => {
                    reference.ports.push(nonce());
                }
                _ => {}
            }
        }
        let hosted = Probe::Hosted(Box::new(reference));
        let hosted = prove(preprocessing, &f.statement, &f.witness, &hosted);
        assert!(hosted == cpu, "hosted proof bytes differ");
    }
}
