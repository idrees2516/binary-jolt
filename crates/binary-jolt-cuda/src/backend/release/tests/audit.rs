use super::{
    build_mask63_elf, occupied, prove_with_untrusted_advice_in, BinaryJoltBackend, CpuBackend,
    HashSuite, SourcePreparation,
};
use crate::capability::RELEASE_CONFIGURATION;
use crate::device::ExpandCapacity;
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_verifier::statement::CheckedInputs;

// keep: (c) measured ExpandInput tape and patches on mixed Keccak/Xbigint/straddle/Zbc/GF cuts fit ExpandCapacity::for_descriptor
#[test]
fn strict_release_mask63_expand_measured_fits_for_descriptor() {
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
