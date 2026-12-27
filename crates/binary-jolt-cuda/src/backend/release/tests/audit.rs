use super::{
    build_mask63_occupied_elf_words, occupied, occupied_with_elf, prove_with_untrusted_advice_in,
    BinaryJoltBackend, CpuBackend, HashSuite, SourcePreparation,
};
use crate::backend::*;
use crate::capability::RELEASE_CONFIGURATION;
use crate::device::schedule::reduce_family::{FamilyCapacity, FamilyProgram};
use crate::device::{placed_reduce_program, ExpandCapacity, StrictReleaseCapacities};
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
use binary_jolt_prover::state::RestoreHosted;
use std::sync::Mutex;

struct CaptureReduce {
    program: Mutex<Option<FamilyProgram>>,
}

impl ProvingBackend for CaptureReduce {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = S::DispatchState;
    type Resident = ();

    fn from_host_state<S: BitsCommitmentProver>(state: S::DispatchState) -> S::DispatchState {
        state
    }

    fn host_state<S: BitsCommitmentProver>(
        oracle: S::DispatchState,
    ) -> Result<S::DispatchState, S::DispatchState> {
        Ok(oracle)
    }

    fn reduce_cycles_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        channels: (&mut T, &mut WireOutput),
        inputs: ReduceCyclesInputs<'_>,
        families: impl FnOnce(&mut T) -> Result<Vec<TensorClaim>, BinaryJoltProverError>,
        host: impl FnOnce(
            Vec<TensorClaim>,
            &mut T,
            &mut CpuKernels<'_, D>,
        ) -> Result<(), BinaryJoltProverError>,
        sends: &mut Self::Sink,
    ) -> Result<(BitsColumns, ReduceCyclesBatchOutput), BinaryJoltProverError> {
        CpuBackend.reduce_cycles_stream(
            checked,
            kernels,
            channels,
            inputs,
            families,
            |claims, transcript, kernels| {
                host(claims, transcript, kernels)?;
                let members = kernels.apply_state(TakeHosted(Host::Reduction)).unwrap();
                assert_eq!(members.len(), 1);
                let Some(HostedDeviceSpec::FamilyReduction(spec)) = members[0].device_spec() else {
                    return Err(device(ScheduleError::ForeignSchedule));
                };
                let (drawn, recipes) = spec.recipes().unwrap();
                let program = FamilyProgram::from_recipes(drawn, recipes).unwrap();
                *self.program.lock().unwrap() = Some(program);
                kernels
                    .apply_state(&mut RestoreHosted {
                        batch: Host::Reduction,
                        members,
                    })
                    .unwrap();
                Ok(())
            },
            sends,
        )
    }
}

// keep: (c) derived reduce family program and capacity match the real proof-time program on mask-63 Short and Short+Sponge cuts
#[test]
fn strict_release_mask63_reduce_capacity_matches_real_program() {
    for (include_sponge, expected_keccak) in [(false, 1_usize), (true, 2)] {
        let fixture = if include_sponge {
            occupied_with_elf(HashSuite::Sha3_256, build_mask63_occupied_elf_words(true))
        } else {
            occupied(HashSuite::Sha3_256)
        };
        let checked = super::proof::inspect_checked(
            &fixture.cpu_proof,
            fixture.pre.verifier(),
            &fixture.statement,
        )
        .unwrap();
        assert_eq!(checked.families().keccak_ports().len(), expected_keccak);

        let capture = CaptureReduce {
            program: Mutex::new(None),
        };
        let proof = prove_with_untrusted_advice_in(
            &fixture.pre,
            &fixture.statement,
            &fixture.witness,
            &BinaryJoltBackend::optimized(),
            &capture,
            &[0u8; 8],
            SourcePreparation::Cpu,
        )
        .unwrap();
        assert_eq!(proof, fixture.cpu_proof);

        let real = capture.program.lock().unwrap().take().unwrap();
        let derived = placed_reduce_program(checked.families()).unwrap();
        let real_cap = FamilyCapacity::for_program(&real);
        let derived_cap = FamilyCapacity::for_program(&derived);
        let strict_cap = StrictReleaseCapacities::from_checked(&checked)
            .unwrap()
            .reduce_family
            .unwrap();

        assert_eq!(derived_cap, real_cap, "sponge={include_sponge}");
        assert_eq!(
            derived.work_fields(),
            real.work_fields(),
            "sponge={include_sponge}"
        );
        assert_eq!(
            derived.jobs().len(),
            real.jobs().len(),
            "sponge={include_sponge}"
        );
        assert_eq!(
            derived.dense_fields(),
            real.dense_fields(),
            "sponge={include_sponge}"
        );
        assert_eq!(
            derived.consts().len(),
            real.consts().len(),
            "sponge={include_sponge}"
        );
        assert!(strict_cap.work_fields >= real_cap.work_fields);
        assert!(strict_cap.job_fields >= real_cap.job_fields);
        assert!(strict_cap.const_fields >= real_cap.const_fields);
        assert!(strict_cap.const_fields >= real.dense_fields());
        assert!(strict_cap.const_fields + strict_cap.job_fields >= real.consts().len());
    }
}

// keep: (c) measured ExpandInput tape and patches on mixed Keccak/Xbigint/straddle/Zbc/GF cuts fit ExpandCapacity::for_descriptor
#[test]
fn strict_release_mask63_expand_measured_fits_for_descriptor() {
    use super::build_mask63_elf;
    use binary_jolt_arith::{CycleFacts, FamilyKind, TraceExponent};
    use binary_jolt_isa::DecodeMode;
    use binary_jolt_prover::prover::ProverPreprocessing;
    use binary_jolt_trace::trace_adapt;
    use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
    use binary_jolt_verifier::statement::Statement;
    use binary_jolt_verifier::whir::WhirBits;
    use common::jolt_device::MemoryConfig;

    // Standard occupied fixture (M, Zbc, Xgf128, straddles, Xbigint, Keccak Short).
    let base = occupied(HashSuite::Sha3_256);
    let base_checked =
        super::proof::inspect_checked(&base.cpu_proof, base.pre.verifier(), &base.statement)
            .unwrap();
    let base_measured = ExpandCapacity::of_witness(&base.witness).unwrap();
    let base_declared =
        ExpandCapacity::for_descriptor(base_checked.families(), base.pre.bytecode().rows().len());
    assert!(base_declared.holds(base_measured));

    let run = |include_gf: bool, read_gf_hi: bool| {
        let elf = build_mask63_elf(include_gf, read_gf_hi, true);
        let memory = MemoryConfig {
            max_input_size: 8,
            max_output_size: 8,
            max_trusted_advice_size: 0,
            max_untrusted_advice_size: 8,
            stack_size: 4096,
            heap_size: 0x4000,
            program_size: Some(4096),
        };
        let row = rows::scoped_eth_block_for(RELEASE_CONFIGURATION, HashSuite::Sha3_256).unwrap();
        let admission = Admission::admit(DescriptorPolicy::release(), &row.encode()).unwrap();
        let (pre, admitted) = ProverPreprocessing::<WhirBits>::new_advice_descriptor(
            &elf,
            memory,
            DecodeMode::Strict,
            (),
            true,
            RELEASE_CONFIGURATION,
            &admission,
        )
        .unwrap();
        let mut out = trace_adapt(
            &elf,
            &[],
            &admitted.memory_config(),
            DecodeMode::Strict,
            pre.bytecode(),
            &pre.image(),
            admitted.image().entry_address,
        )
        .unwrap();
        let stall = CycleFacts::stall(pre.bytecode(), out.trace.final_pc()).unwrap();
        out.trace
            .facts
            .resize(out.trace.facts.len().max(256), stall);
        let statement = Statement {
            continuation: None,
            device: out.device,
        };
        let base_checked = CheckedInputs::of_statement(
            &pre,
            &statement,
            TraceExponent::try_from(u64::from(out.trace.log_T())).unwrap(),
            out.trace.log_K_ram,
            out.trace.final_pc(),
        )
        .unwrap();
        let witness = BinaryJoltWitness::from_captured_facts(
            base_checked.layout().clone(),
            pre.statics().bytecode.clone(),
            &out.trace.facts,
            pre.initial_ram(&base_checked),
            &statement.device.memory_layout,
            &out.trace.ports,
            &out.trace.straddles,
            out.trace.precompile_records,
            include_gf.then_some(out.trace.gf_pairs.as_slice()),
        )
        .unwrap();
        let cpu_proof = prove_with_untrusted_advice_in(
            &pre,
            &statement,
            &witness,
            &BinaryJoltBackend::optimized(),
            &CpuBackend,
            &[0u8; 8],
            SourcePreparation::Cpu,
        )
        .unwrap();
        let checked =
            super::proof::inspect_checked(&cpu_proof, pre.verifier(), &statement).unwrap();
        let measured = ExpandCapacity::of_witness(&witness).unwrap();
        let declared =
            ExpandCapacity::for_descriptor(checked.families(), pre.bytecode().rows().len());
        let families = checked.families();
        let has_gf = families
            .binary()
            .iter()
            .any(|f| f.kind == FamilyKind::GfMultiply.code());
        assert_eq!(has_gf, include_gf);
        if !include_gf {
            assert_eq!(families.keccak_ports().len(), 2);
            assert!(families.has_bigint_records());
            assert!(families.has_integer_records());
            assert!(families.straddle_records().iter().all(Option::is_some));
            assert!(families
                .binary()
                .iter()
                .any(|f| f.kind == FamilyKind::CarrylessMultiply.code()));
        }
        (measured, declared)
    };

    // Mixed non-GF cut: Keccak Short + Sponge, Xbigint, straddles, Zbc, M -> zero patches.
    let (no_gf_measured, no_gf_declared) = run(false, false);
    assert_eq!(no_gf_measured.patches, 0);
    assert_eq!(no_gf_declared.patches, 1);
    assert!(no_gf_declared.holds(no_gf_measured));

    // GF cut with post-GF reads of stale rd + 1 (x9) emits real register patches that fit for_descriptor.
    let (gf_measured, gf_declared) = run(true, true);
    assert!(gf_measured.patches >= 2);
    assert!(gf_declared.holds(gf_measured));
}
