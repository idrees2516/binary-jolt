#[cfg(feature = "cuda")]
use std::sync::Arc;

use crate::capability::{
    strict_release_configuration_capability, strict_release_proof_capability, RELEASE_CONFIGURATION,
};
#[cfg(feature = "cuda")]
use crate::continuation_plan::{AdvisedCut, CompiledCut, CutPlanCache, ReleaseOracles};
#[cfg(feature = "cuda")]
use crate::device::fits;
use crate::device::{ExpandCapacity, Rv64iPlanError, Shape, StrictReleaseCapacities};
use crate::CapabilityMiss;
use binary_jolt_arith::{integer::MOpcode, Addon, Configuration, TraceExponent};
#[cfg(feature = "cuda")]
use binary_jolt_arith::{CycleFacts, FamilyKind};
use binary_jolt_isa::DecodeMode;
use binary_jolt_pcs::backend::CheckedCommitShape;
#[cfg(feature = "cuda")]
use binary_jolt_prover::backend::BinaryJoltBackend;
#[cfg(feature = "cuda")]
use binary_jolt_prover::optimized::source::SourcePreparation;
#[cfg(feature = "cuda")]
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::prover::{
    admit_resident_statement, ProverPreprocessing, ResidentAdmissionSpec,
};
#[cfg(feature = "cuda")]
use binary_jolt_prover::prover::{prove_with_untrusted_advice_in, CpuBackend, TraceRows};
use binary_jolt_prover::test_programs::asm;
use binary_jolt_trace::trace_adapt;
use binary_jolt_verifier::admission::descriptor::rows;
use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::bitz::bigint::BigintHeader;
use binary_jolt_verifier::commitment::BitsGeometry;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::continuation::Role;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::proof::{self, LinkPresence};
#[cfg(feature = "cuda")]
use binary_jolt_verifier::statement::FamilyDescriptor;
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::whir::params::ParameterSet;
use binary_jolt_verifier::whir::WhirBits;
use binary_jolt_verifier::HashSuite;
use common::jolt_device::MemoryConfig;
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

fn release_mask63_fixture(
    suite: HashSuite,
    policy: DescriptorPolicy,
) -> (ProverPreprocessing<WhirBits>, Statement, u64, u8) {
    let row = rows::scoped_eth_block_for(RELEASE_CONFIGURATION, suite).unwrap();
    let admission = Admission::admit(policy, &row.encode()).unwrap();
    let words = vec![asm::addi(10, 0, 7), asm::jolt_success()];
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let memory = MemoryConfig {
        max_input_size: 8,
        max_output_size: 8,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 8,
        stack_size: 4096,
        heap_size: 0x4000,
        program_size: Some(4096),
    };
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
    let entry_pc = admitted.image().entry_address;
    let out = trace_adapt(
        &elf,
        &[],
        &admitted.memory_config(),
        DecodeMode::Strict,
        pre.bytecode(),
        &pre.image(),
        entry_pc,
    )
    .unwrap();
    let statement = Statement {
        continuation: None,
        device: out.device,
    };
    (pre, statement, out.trace.final_pc(), out.trace.log_K_ram)
}

fn bigint_header(mul: u64) -> BigintHeader {
    BigintHeader {
        integer_counts: MOpcode::ALL.map(|op| u64::from(op == MOpcode::MUL) * mul),
        counts: [0; 10],
    }
}

fn strict_shape_for(
    pre: &ProverPreprocessing<WhirBits>,
    checked: &CheckedInputs<'_, WhirBits>,
    require_release_policy: bool,
) -> Result<Shape, Rv64iPlanError> {
    let geometry = BitsGeometry {
        log_rows: checked.families().placement().log_rows(),
    };
    let commit =
        CheckedCommitShape::trace(geometry, ParameterSet::default(), checked.trace_opening())
            .unwrap()
            .with_hash_suite(pre.hash_suite());
    let capacity = ExpandCapacity::for_descriptor(checked.families(), pre.bytecode().rows().len());
    let capacities = StrictReleaseCapacities::from_checked(checked)?;
    Shape::strict_release(
        pre,
        checked,
        &commit,
        capacity,
        64,
        capacities,
        require_release_policy,
    )
}

// keep: (a) the strict release policy admits only mask 63 and rejects other masks
#[test]
fn strict_release_policy_gates() {
    assert_eq!(
        RELEASE_CONFIGURATION,
        Configuration::ALL_ON.with(Addon::Xbigint)
    );
    assert_eq!(
        strict_release_configuration_capability(RELEASE_CONFIGURATION),
        Ok(())
    );
    for unsupported in [0_u16, 1, 2, 4, 5, 8, 17, 19, 32, 51] {
        let cfg = Configuration::from_mask(unsupported).unwrap();
        assert!(strict_release_configuration_capability(cfg).is_err());
    }

    for suite in HashSuite::ALL {
        let (pre, statement, final_pc, log_ram) =
            release_mask63_fixture(suite, DescriptorPolicy::release());
        let admit = |mul| {
            admit_resident_statement(
                &pre,
                ResidentAdmissionSpec {
                    statement: &statement,
                    log_T: TraceExponent::literal::<8>(),
                    log_K_ram: log_ram,
                    exponents: &[0; 8],
                    final_pc,
                    integer_counts: None,
                    bigint_header: Some(bigint_header(mul)),
                    require_release_policy: true,
                },
            )
            .unwrap()
        };
        let checked = admit(0);
        let cap = strict_release_proof_capability(&checked, checked.chains().unwrap(), true);
        assert_eq!(cap, Ok(()));
        let shape = strict_shape_for(&pre, &checked, true).unwrap();
        assert!(shape.is_strict_release() && shape.requires_device());
        assert_eq!(shape.check_strict_release_binding(&checked), Ok(()));
        let bad = shape.check_strict_release_binding(&admit(1));
        assert_eq!(bad, Err(CapabilityMiss::Continuation));
    }

    let (pre_rel, stmt_rel, final_pc, _) =
        release_mask63_fixture(HashSuite::Sha3_256, DescriptorPolicy::release());
    for bad_ram in [27_u8, 28] {
        let refused = CheckedInputs::of_header(
            pre_rel.verifier(),
            &stmt_rel,
            TraceExponent::literal::<8>(),
            bad_ram,
            &[0; 8],
            final_pc,
        );
        assert!(refused.is_err());
    }

    let (pre_exp, stmt_exp, final_pc_exp, log_ram_exp) =
        release_mask63_fixture(HashSuite::Sha3_256, DescriptorPolicy::experimental());
    let exp_spec = ResidentAdmissionSpec {
        statement: &stmt_exp,
        log_T: TraceExponent::literal::<8>(),
        log_K_ram: log_ram_exp,
        exponents: &[0; 8],
        final_pc: final_pc_exp,
        integer_counts: None,
        bigint_header: Some(bigint_header(0)),
        require_release_policy: true,
    };
    assert!(admit_resident_statement(&pre_exp, exp_spec).is_err());
}

#[cfg(feature = "cuda")]
fn build_mask63_occupied_elf() -> Vec<u8> {
    use binary_jolt_isa::{BigintFlavour, KeccakCall};

    let mut words = vec![asm::auipc(10, 2), asm::addi(5, 0, 7), asm::addi(6, 0, 11)];
    for lane in 0..8 {
        words.push(asm::sd(10, 5, lane * 8));
    }
    // Integer M (`MUL x7`, `DIV x16`, `REM x17` on x5, x6) and Zbc (`CLMUL x8, x5, x6`).
    words.extend([0x0262_83b3, 0x0262_c833, 0x0262_e8b3, 0x0a62_9433]);
    // Unaligned straddle store + load at offset +3 (scratch buffer x10 + 192).
    words.push(asm::addi(9, 10, 192));
    words.push(asm::sd(9, 7, 3));
    words.push(asm::ld(13, 9, 3));
    // Xgf128 reads x2:x3 and x4:x5 and overwrites x8:x9 after the crossing.
    words.extend([
        asm::addi(2, 0, 7),
        asm::addi(3, 0, 11),
        asm::addi(4, 0, 11),
        (0x60 << 25) | (4 << 20) | (2 << 15) | (8 << 7) | 0x0b,
        asm::addi(14, 9, 1),
        asm::addi(15, 9, 2),
    ]);
    // Xbigint 256-bit MULMOD uses x10 and x11 as inputs and x12 as output.
    words.push(asm::addi(11, 10, 64));
    words.push(asm::addi(12, 10, 128));
    for lane in 0..4 {
        words.push(asm::sd(11, 6, lane * 8));
    }
    words.push(BigintFlavour::from_slot(0, false).unwrap().word());
    words.push(KeccakCall::Sha3_256_64.word());
    words.push(asm::jolt_success());
    build_elf64(&words, &[], StrtabOrder::GnuLd)
}

#[cfg(feature = "cuda")]
fn build_mask63_mul_aux_elf(mul_blocks: i32) -> Vec<u8> {
    use binary_jolt_isa::{BigintFlavour, KeccakCall};

    const UNROLL: i32 = 32;
    let mut words = vec![asm::auipc(10, 2), asm::addi(5, 0, 7), asm::addi(6, 0, 11)];
    for lane in 0..8 {
        words.push(asm::sd(10, 5, lane * 8));
    }
    words.push(asm::addi(13, 0, mul_blocks));
    words.extend(std::iter::repeat_n(0x0262_83b3, UNROLL as usize));
    words.push(asm::addi(13, 13, -1));
    words.push(asm::bne(13, 0, -4 * (UNROLL + 1)));
    words.push(asm::addi(11, 10, 64));
    words.push(asm::addi(12, 10, 128));
    for lane in 0..4 {
        words.push(asm::sd(11, 6, lane * 8));
    }
    words.push(BigintFlavour::from_slot(0, false).unwrap().word());
    words.push(KeccakCall::Sha3_256_64.word());
    words.push(asm::jolt_success());
    build_elf64(&words, &[], StrtabOrder::GnuLd)
}

#[cfg(feature = "cuda")]
struct Occupied {
    pre: ProverPreprocessing<WhirBits>,
    statement: Statement,
    witness: BinaryJoltWitness,
    cpu_proof: Vec<u8>,
    advice: AdviceRegion,
    compiled: Arc<CompiledCut>,
    families: FamilyDescriptor,
}

#[cfg(feature = "cuda")]
fn occupied_from_elf(elf: Vec<u8>, suite: HashSuite, binary: bool) -> Occupied {
    let advice_bytes = [0u8; 8];
    let memory = MemoryConfig {
        max_input_size: 8,
        max_output_size: 8,
        max_trusted_advice_size: 0,
        max_untrusted_advice_size: 8,
        stack_size: 4096,
        heap_size: 0x4000,
        program_size: Some(4096),
    };
    let row = rows::scoped_eth_block_for(RELEASE_CONFIGURATION, suite).unwrap();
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
    let entry_pc = admitted.image().entry_address;
    let mut out = trace_adapt(
        &elf,
        &[],
        &admitted.memory_config(),
        DecodeMode::Strict,
        pre.bytecode(),
        &pre.image(),
        entry_pc,
    )
    .unwrap();
    let stall = CycleFacts::stall(pre.bytecode(), out.trace.final_pc()).unwrap();
    out.trace
        .facts
        .resize(out.trace.facts.len().max(1 << 14), stall);
    let statement = Statement {
        continuation: None,
        device: out.device,
    };
    let log_t = out.trace.log_T();
    let base_checked = CheckedInputs::of_statement(
        &pre,
        &statement,
        TraceExponent::try_from(u64::from(log_t)).unwrap(),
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
        binary.then_some(out.trace.gf_pairs.as_slice()),
    )
    .unwrap();
    let cpu_proof = prove_with_untrusted_advice_in(
        &pre,
        &statement,
        &witness,
        &BinaryJoltBackend::optimized(),
        &CpuBackend,
        &advice_bytes,
        SourcePreparation::Cpu,
    )
    .unwrap();
    let checked = proof::inspect_checked(&cpu_proof, pre.verifier(), &statement).unwrap();
    if binary {
        assert!(LinkPresence::of_families(checked.families()).gf);
        for kind in [FamilyKind::GfMultiply, FamilyKind::CarrylessMultiply] {
            assert!(checked
                .families()
                .binary()
                .iter()
                .any(|record| record.kind == kind.code()));
        }
    } else {
        assert_eq!(checked.families().binary(), []);
    }
    let advice = AdviceRegion::new(&statement.device.memory_layout, 8).unwrap();
    let oracle_bytes = fits(&Shape::release_oracles(&pre, advice).unwrap())
        .unwrap()
        .bytes();
    let cut = AdvisedCut::new(checked.families(), None).unwrap();
    let compiled = CutPlanCache::default()
        .plan_working(&pre, log_t, 0, Role::Single, &cut, oracle_bytes)
        .unwrap();
    let families = checked.families().clone();
    Occupied {
        pre,
        statement,
        witness,
        cpu_proof,
        advice,
        compiled,
        families,
    }
}

#[cfg(feature = "cuda")]
fn prove_and_check_parity(case: Occupied) {
    use crate::{backend::MemoryWork, CudaBackend};
    use binary_jolt_prover::error::BinaryJoltProverError;
    use binary_jolt_verifier::verifier::{verify, VerifyRequest};

    let Occupied {
        pre,
        statement,
        witness,
        cpu_proof,
        advice,
        compiled,
        ..
    } = case;
    let oracles = ReleaseOracles::new(&pre, advice, 5).unwrap();
    let oracle_session = oracles.session().unwrap();
    let backend = CudaBackend::new(0, &compiled.shape).unwrap();
    let session = backend
        .session_with_oracles(
            &compiled.shape,
            Some(&compiled.arena),
            Some(&oracle_session),
            oracle_session.working_inputs(&compiled.shape),
        )
        .unwrap();
    assert!(session.stage_image(&pre));
    let miss = CapabilityMiss::Stage { stage: "ingress" };
    let r = session.stage_ingress_compact(TraceRows::Host(witness.bits()), None, &[]);
    assert!(matches!(r, Err(BinaryJoltProverError::Device(e)) if e.downcast_ref() == Some(&miss)));
    for _ in 0..2 {
        let gpu_proof = prove_with_untrusted_advice_in(
            &pre,
            &statement,
            &witness,
            &BinaryJoltBackend::optimized(),
            &session,
            &[0u8; 8],
            SourcePreparation::Cpu,
        )
        .unwrap();
        assert_eq!(session.memory_fallbacks(), MemoryWork::default());
        assert_eq!(gpu_proof, cpu_proof);
        let _ = verify(VerifyRequest::required_bytes(
            pre.verifier(),
            &statement,
            &gpu_proof,
        ))
        .unwrap();
    }
    drop(session);
    drop(oracle_session);
    backend.finish_idle().unwrap();
    oracles.finish().unwrap();
}

// keep: (d) native CUDA mask-63 strict release matches CPU proof bytes across both Sha3_256 and Keccak256
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires CUDA"]
fn strict_release_mask63_cuda_matches_cpu_both_suites() {
    for suite in HashSuite::ALL {
        let case = occupied_from_elf(build_mask63_occupied_elf(), suite, true);
        let bitz = case.compiled.shape.bitz_layouts_for(&case.families);
        assert!(bitz.is_some_and(|b| !b.sparse.is_empty()));
        prove_and_check_parity(case);
    }
}

// keep: (b) placed M with no sparse members and an auxiliary oracle proves byte-equal on CUDA and refuses host-row auxiliary commits
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires CUDA"]
fn strict_release_mul_only_auxiliary_matches_cpu() {
    for suite in HashSuite::ALL {
        // 256 * 32 = 8,192 MUL (2^21 bits) + 1 Secp256k1MulMod (1,281 bits) gives log_N = 22,
        // the smallest exponent where BitzVersion::XBIGINT requires an auxiliary WHIR oracle.
        let case = occupied_from_elf(build_mask63_mul_aux_elf(256), suite, false);
        let bitz = case
            .compiled
            .shape
            .bitz_layouts_for(&case.families)
            .unwrap();
        assert!(bitz.sparse.is_empty());
        assert!(bitz.auxiliary_whir().is_some());
        prove_and_check_parity(case);
    }
    use crate::CudaBackend;
    use binary_jolt_prover::{error::BinaryJoltProverError, prover::ProvingBackend};
    use binary_jolt_verifier::bitz::auxiliary::AuxSource;
    use binary_jolt_verifier::bitz::plan::{AuxRoot, BitzVersion, Levels};
    use binary_jolt_verifier::transcript::recorded_fixture;
    let levels = Levels::checked(11, &[8, 8], &BitzVersion::DEFAULT).unwrap();
    let root = AuxRoot::at_rate(&levels, 5).unwrap().unwrap();
    let source = AuxSource::new(&levels, Some(&root)).unwrap().unwrap();
    let rows = vec![[1, 0, 0, 0]; 1 << source.geometry().log_rows].into();
    let (shape, mut tx) = (Shape::new(12, 1, Vec::new()), recorded_fixture(b"host-aux"));
    let backend = CudaBackend::new(0, &shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let r = session.commit_bitz_auxiliary(&source, rows, &mut tx);
    let stage = "bitz.auxiliary.host_rows";
    let miss = CapabilityMiss::Stage { stage };
    assert!(matches!(r, Err(BinaryJoltProverError::Device(e)) if e.downcast_ref() == Some(&miss)));
    assert_eq!(tx.events(), recorded_fixture(b"host-aux").events());
}
