#![expect(
    clippy::unwrap_used,
    reason = "fixture setup and parity failures fail the test"
)]

use binary_jolt_transcript::schedule::Output as WireOutput;
use std::cell::{Cell, RefCell};

use binary_jolt_arith::{
    Addon, Bytecode, Configuration, CycleFacts, FamilyKind, Layout, TraceExponent,
};
use binary_jolt_isa::DecodeMode;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::BitsCommitmentProver;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::optimized::source::SourcePreparation;
use binary_jolt_prover::plane::{BinaryJoltWitness, DigitWord};
use binary_jolt_prover::prover::{
    prove_admitted_in, ClearSends, CpuBackend, CpuKernels, ProverPreprocessing, ProvingBackend,
};
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
use binary_jolt_prover::stages::router::cycles::{prepare_router_cycles, LinkWitness};
use binary_jolt_prover::state::{HostCycles, TakeCycles};
use binary_jolt_prover::test_programs::{asm, program_words_fixture_with_facts, Program};
use binary_jolt_trace::{preprocess_with_configuration, trace_adapt};
use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry};
use binary_jolt_verifier::grinding::VectorProver;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::key::FamilyEntry;
use binary_jolt_verifier::program::{MachineConfig, ProgramMode};
use binary_jolt_verifier::proof::{inspect_checked, RouterCycleValues};
use binary_jolt_verifier::stages::router::{cycles::Output as Cycles, slots::Output as Slots};
use binary_jolt_verifier::stages::spartan::lane::Output as Outer;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor, Statement};
use binary_jolt_verifier::transcript::PreparedTranscript;
use binary_jolt_verifier::verifier::{verify, ByteAdmission, Single, VerifyRequest};
use binary_jolt_verifier::whir::params::ParameterSet;
use binary_jolt_verifier::whir::WhirBits;
use common::{constants::RAM_START_ADDRESS, jolt_device::MemoryConfig};
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

#[cfg(all(feature = "test-utils", not(feature = "cuda")))]
use super::CyclesLayout;
use crate::device::schedule::router_cycles::HostedCyclesCapacity;
use crate::device::ExpandCapacity;
use crate::{fits, CudaBackend, Shape, DEVICE_BYTES};

const LOG_T: u8 = 8;

struct Fixture {
    preprocessing: ProverPreprocessing<WhirBits>,
    statement: Statement,
    witness: BinaryJoltWitness,
}

impl Fixture {
    fn new(configuration: Configuration, log_t: u8) -> Self {
        if configuration == Configuration::RV64I {
            let program = Program::CountingLoop;
            let (statement, preprocessing, witness, _) = program_words_fixture_with_facts(
                program,
                log_t,
                program.words(),
                3,
                ProgramMode::Committed,
                configuration,
            );
            return Self {
                preprocessing,
                statement,
                witness,
            };
        }
        let flavours: &[u32] = match (configuration.zbc(), configuration.m()) {
            (false, _) => &[],
            (true, false) => &[2],
            (true, true) => &[1, 3, 2],
        };
        Self::with_zbc_flavours(configuration, log_t, flavours)
    }

    fn with_zbc_flavours(configuration: Configuration, log_t: u8, flavours: &[u32]) -> Self {
        Self::with_suite_and_flavours(configuration, log_t, HashSuite::Sha3_256, flavours)
    }

    fn with_suite_and_flavours(
        configuration: Configuration,
        log_t: u8,
        suite: HashSuite,
        flavours: &[u32],
    ) -> Self {
        let mut words = vec![asm::addi(2, 0, -3), asm::addi(4, 0, -5)];
        if configuration.m() {
            words.extend([
                (1 << 25) | (4 << 20) | (2 << 15) | (8 << 7) | 0x33,
                (1 << 25) | (4 << 20) | (2 << 15) | (1 << 12) | (9 << 7) | 0x33,
            ]);
        }
        for &funct in flavours {
            words.push((5 << 25) | (4 << 20) | (2 << 15) | (funct << 12) | (6 << 7) | 0x33);
        }
        if configuration.zicclsm() {
            words.extend([asm::auipc(10, 2), asm::sd(10, 2, 3), asm::ld(6, 10, 3)]);
        }
        words.push(asm::jolt_success());
        let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
        let mem = MemoryConfig {
            max_input_size: 8,
            max_output_size: 8,
            max_trusted_advice_size: 0,
            max_untrusted_advice_size: 0,
            stack_size: 65_536,
            heap_size: 0x4000,
            program_size: None,
        };
        let program =
            preprocess_with_configuration(&elf, mem, DecodeMode::Strict, configuration).unwrap();
        let row = rows::fixture_for(configuration, 2, suite).unwrap();
        let admission = Admission::admit(DescriptorPolicy::experimental(), &row.encode()).unwrap();
        let machine = MachineConfig {
            program: ProgramMode::Committed,
            ..MachineConfig::default()
        };
        let preprocessing = ProverPreprocessing::new_descriptor(
            program.bytecode,
            program.image,
            machine,
            (),
            row.digest(),
            &admission,
            program.entry_pc,
        )
        .unwrap();
        let meta = preprocessing.verifier().program().metadata();
        let image_end = meta.image_start + (1_u64 << meta.geometry.log_image_words());
        let ram_start = (RAM_START_ADDRESS - meta.lowest_address) / 8;
        let memory = MemoryConfig {
            program_size: Some(
                program
                    .memory_config
                    .program_size
                    .unwrap_or(0)
                    .max(8 * (image_end - ram_start)),
            ),
            ..program.memory_config
        };
        let mut output = trace_adapt(
            &elf,
            &[],
            &memory,
            DecodeMode::Strict,
            preprocessing.bytecode(),
            &preprocessing.image(),
            program.entry_pc,
        )
        .unwrap();
        assert!(!output.device.panic);
        let final_pc = output.trace.final_pc();
        let stall = CycleFacts::stall(preprocessing.bytecode(), final_pc).unwrap();
        assert!(output.trace.facts.len() <= 1 << log_t);
        output.trace.facts.resize(1 << log_t, stall);
        let log_k_ram = output
            .trace
            .log_K_ram
            .max((image_end - 1).bit_width() as u8);
        let statement = Statement {
            continuation: None,
            device: output.device,
        };
        let checked = CheckedInputs::of_statement(
            preprocessing.verifier(),
            &statement,
            TraceExponent::try_from(u64::from(log_t)).unwrap(),
            log_k_ram,
            final_pc,
        )
        .unwrap();
        let witness = BinaryJoltWitness::from_facts_with_port_records(
            checked.layout().clone(),
            preprocessing.statics().bytecode.clone(),
            &output.trace.facts,
            preprocessing.initial_ram(&checked),
            &statement.device.memory_layout,
            &output.trace.ports,
            &output.trace.straddles,
            output.trace.precompile_records,
        )
        .unwrap();
        Self {
            preprocessing,
            statement,
            witness,
        }
    }

    fn try_proof(
        &self,
        backend: &impl ProvingBackend<Sink = ClearSends>,
    ) -> Result<Vec<u8>, BinaryJoltProverError> {
        prove_admitted_in(
            &self.preprocessing,
            &self.statement,
            &self.witness,
            None,
            &BinaryJoltBackend::optimized(),
            backend,
            &ParameterSet::default(),
            SourcePreparation::Cpu,
            |_| {},
        )
    }

    fn proof(&self, backend: &impl ProvingBackend<Sink = ClearSends>) -> Vec<u8> {
        let proof = self.try_proof(backend).unwrap();
        verify(VerifyRequest::bytes(
            self.preprocessing.verifier(),
            &self.statement,
            &proof,
            ByteAdmission::Execution,
            Single::default(),
        ))
        .unwrap();
        proof
    }
}

#[derive(Default)]
struct Probe {
    has_zbc: Cell<bool>,
    cycles: RefCell<Vec<HostedCyclesCapacity>>,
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
        transcript: (&mut T, &mut VectorProver, &mut WireOutput),
        outer: &Outer,
        slots: &Slots,
        sends: &mut Self::Sink,
    ) -> Result<(RouterCycleValues, Cycles), BinaryJoltProverError> {
        let view = witness.witness;
        let (transcript, vectors, out) = transcript;
        let prepared = prepare_router_cycles(
            checked,
            kernels,
            (
                transcript,
                &mut vectors
                    .writing(|word| out.append("router.links", "nonce", &word.to_le_bytes())),
            ),
            outer,
            slots,
            Some(witness),
        )?;
        let queued = kernels.apply_state(TakeCycles);
        let members = queued.members();
        for member in members {
            if let Some(HostedDeviceSpec::NativeCycles(spec)) = member.device_spec() {
                let terms = kernels.session().device_cycle_terms().unwrap();
                let capacity = HostedCyclesCapacity::from_member(
                    spec,
                    terms,
                    checked.log_T(),
                    view.bytecode().rows(),
                )
                .unwrap();
                self.cycles.borrow_mut().push(capacity);
            }
        }
        #[cfg(all(feature = "test-utils", not(feature = "cuda")))]
        CyclesLayout::check_link_lookups(
            checked,
            view,
            &self.cycles.borrow(),
            members,
            kernels.session().device_cycle_terms(),
            &prepared,
        )
        .unwrap();
        kernels.apply_state(HostCycles(queued)).unwrap();
        let result = prepared.prove_host_stream(checked, kernels, transcript, out, sends)?;
        self.has_zbc
            .set(checked.families().binary().iter().any(|family| {
                FamilyKind::from_code(family.kind) == Some(FamilyKind::CarrylessMultiply)
            }));
        Ok(result)
    }
}

// keep: (b) scoped_eth_block projects occupied T12 families onto the T18 budget.
#[test]
fn scoped_eth_block_router_budget() {
    let config = Configuration::ALL_ON.with(Addon::Xbigint);
    let layout = Layout::new_with_configuration(16, 25, 0, config).unwrap();
    let entries = FamilyEntry::of(config);
    let exponents = FamilyEntry::exponent_entries(&entries)
        .map(|entry| match FamilyKind::from_code(entry.kind) {
            Some(
                FamilyKind::CarrylessMultiply
                | FamilyKind::GfMultiply
                | FamilyKind::StraddleLoad
                | FamilyKind::StraddleStore,
            ) => 7,
            _ => 0,
        })
        .collect::<Vec<_>>();
    let families = FamilyDescriptor::new(&layout, 12, &entries, &exponents).unwrap();
    let bytecode = Bytecode::with_rows_for_test(Vec::new(), &layout);
    let mut shape = Shape::new(18, 1, vec![16]);
    shape
        .router_cycles(&layout, &bytecode, &families, &[])
        .unwrap();
    assert!(shape.router_layouts().covers_binary(&layout, true));
    assert!(fits(&shape).unwrap().bytes() <= DEVICE_BYTES);
}

// keep: (b) an occupied M producer must skip the lookup even when the program enables Zbc.
#[test]
fn occupied_m_skips_unoccupied_zbc_lookup() {
    let config = Configuration::RV64I.with(Addon::M).with(Addon::Zbc);
    let fixture = Fixture::with_zbc_flavours(config, LOG_T, &[]);
    let probe = Probe::default();
    drop(fixture.proof(&probe));
    assert!(!probe.cycles.borrow().is_empty());
    assert!(!probe.has_zbc.get());
}

// keep: (b) each router rejects another proof's expansion at admission and the
// graph borrow rechecks ownership after admission.
#[cfg(not(feature = "cuda"))]
#[test]
fn router_batches_reject_another_proofs_expansion() {
    use binary_jolt_prover::plane::WitnessTraceRef;
    use binary_jolt_prover::state::BinaryProofState;

    use crate::device::whir::FoldedWhirError;

    let fixture = Fixture::new(Configuration::RV64I, LOG_T);
    let mut shape = Shape::new(LOG_T.into(), 1, Vec::new());
    shape
        .expand(ExpandCapacity::for_trace(
            LOG_T.into(),
            false,
            fixture.witness.bytecode().rows().len(),
        ))
        .unwrap();
    let backend = CudaBackend::emulated(&shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let proof_scope = || match fixture.witness.trace() {
        WitnessTraceRef::Narrow(trace) => {
            BinaryProofState::for_witness(trace).unwrap().proof_scope()
        }
        WitnessTraceRef::Wide(trace) => BinaryProofState::for_witness(trace).unwrap().proof_scope(),
    };
    let (first, second) = (proof_scope(), proof_scope());
    let publish = |proof| {
        let mut slot = session.expanded.lock().unwrap();
        drop(slot.take());
        let trace = shape
            .expand_layout()
            .unwrap()
            .lease(session.context())
            .unwrap();
        *slot = Some(trace.bind_proof(proof));
    };
    let binding = |error: &BinaryJoltProverError| {
        matches!(error, BinaryJoltProverError::Device(source)
            if source.downcast_ref() == Some(&FoldedWhirError::Binding))
    };
    publish(first);
    session.with_router_trace(first, |_| Ok(())).unwrap();
    publish(second);
    let attempted = Cell::new(false);
    assert!(binding(
        &session
            .with_router_trace(first, |_| {
                attempted.set(true);
                Ok(())
            })
            .unwrap_err()
    ));
    assert!(
        !attempted.get(),
        "the graph callback must not see the replacement trace"
    );
    session.with_router_trace(second, |_| Ok(())).unwrap();
    drop(session.expanded.lock().unwrap().take());
}

mod z3;
