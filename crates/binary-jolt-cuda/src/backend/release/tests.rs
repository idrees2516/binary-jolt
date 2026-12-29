#[cfg(feature = "cuda")]
use std::sync::Arc;

use crate::capability::{
    strict_release_configuration_capability, strict_release_proof_capability, RELEASE_CONFIGURATION,
};
use crate::continuation_plan::{AdvisedCut, CutPlanCache};
#[cfg(feature = "cuda")]
use crate::continuation_plan::{CompiledCut, ReleaseOracles};
use crate::device::schedule::router_slots::ResidentPrefixTables;
use crate::device::{fits, ExpandCapacity, Rv64iPlanError, Shape, StrictReleaseCapacities};
use binary_jolt_arith::{
    integer::MOpcode, Addon, Configuration, CycleFacts, FamilyKind, TraceExponent,
};
use binary_jolt_isa::DecodeMode;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::optimized::source::SourcePreparation;
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::prover::{
    admit_resident_statement, prove_with_untrusted_advice_in, CpuBackend, ProverPreprocessing,
    ResidentAdmissionSpec,
};
use binary_jolt_prover::test_programs::asm;
use binary_jolt_trace::trace_adapt;
use binary_jolt_verifier::admission::bounds::MAX_FRONTEND_MEMBERS;
use binary_jolt_verifier::admission::descriptor::rows;
use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
use binary_jolt_verifier::advice::AdviceRegion;
use binary_jolt_verifier::bitz::bigint::BigintHeader;
use binary_jolt_verifier::commitment::BitsGeometry;
use binary_jolt_verifier::continuation::Role;
use binary_jolt_verifier::grinding::RoundBatch;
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
    mask63_fixture(&Admission::admit(policy, &row.encode()).unwrap(), true)
}

fn mask63_fixture(
    admission: &Admission,
    continuations: bool,
) -> (ProverPreprocessing<WhirBits>, Statement, u64, u8) {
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
        continuations,
        RELEASE_CONFIGURATION,
        admission,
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

fn empty_bigint_header() -> BigintHeader {
    BigintHeader {
        integer_counts: [0; MOpcode::ALL.len()],
        counts: [0; 10],
    }
}

fn oracle_bytes_for(pre: &ProverPreprocessing<WhirBits>, advice: AdviceRegion) -> u64 {
    fits(&Shape::release_oracles(pre, advice).unwrap())
        .unwrap()
        .bytes()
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
        let checked = admit_resident_statement(
            &pre,
            ResidentAdmissionSpec {
                statement: &statement,
                log_T: TraceExponent::literal::<8>(),
                log_K_ram: log_ram,
                exponents: &[0; 8],
                final_pc,
                integer_counts: None,
                bigint_header: Some(empty_bigint_header()),
                require_release_policy: true,
            },
        )
        .unwrap();
        let chains = checked.chains().unwrap();
        assert_eq!(
            strict_release_proof_capability(&checked, chains, true),
            Ok(())
        );
        let shape = strict_shape_for(&pre, &checked, true).unwrap();
        assert!(shape.is_strict_release());
        assert!(shape.requires_device());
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
        bigint_header: Some(empty_bigint_header()),
        require_release_policy: true,
    };
    assert!(admit_resident_statement(&pre_exp, exp_spec).is_err());
}

// keep: (d) mask-63 five-class panels pass in both hash suites while synthetic over-limit cuts refuse with ProofDecodeError::Dimensions
#[test]
fn strict_release_mask63_panels_and_member_bounds() {
    use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
    use binary_jolt_verifier::hosting::Hosting;

    let exponents = [1, 10, 10, 0, 1, 0, 1, 1];
    for suite in HashSuite::ALL {
        let (pre, statement, final_pc, log_ram) =
            release_mask63_fixture(suite, DescriptorPolicy::release());
        for (panel, expected_bytecode) in [(0..5, 73_usize), (5..10, 73), (0..10, 108)] {
            let header = BigintHeader {
                integer_counts: MOpcode::ALL.map(|op| u64::from(op == MOpcode::MUL)),
                counts: std::array::from_fn(|i| u64::from(panel.contains(&i))),
            };
            let checked = admit_resident_statement(
                &pre,
                ResidentAdmissionSpec {
                    statement: &statement,
                    log_T: TraceExponent::literal::<12>(),
                    log_K_ram: log_ram,
                    exponents: &exponents,
                    final_pc,
                    integer_counts: None,
                    bigint_header: Some(header),
                    require_release_policy: true,
                },
            )
            .unwrap();
            let hosting = checked.hosting().unwrap();
            assert_eq!(
                hosting.members(RoundBatch::Bytecode).count(),
                expected_bytecode
            );
            let members = proof::check_frontend(&checked, &hosting).unwrap();
            assert!(members <= MAX_FRONTEND_MEMBERS);
            let shape = strict_shape_for(&pre, &checked, true).unwrap();
            assert!(shape.is_strict_release() && shape.requires_device());
            if panel == (0..5) {
                let advice = AdviceRegion::new(&statement.device.memory_layout, 8).unwrap();
                let cut = AdvisedCut::new(checked.families(), None).unwrap();
                let compiled = CutPlanCache::default()
                    .plan_working(
                        &pre,
                        12,
                        0,
                        Role::Single,
                        &cut,
                        oracle_bytes_for(&pre, advice),
                    )
                    .unwrap();
                assert!(compiled.shape.is_strict_release() && compiled.shape.requires_device());
                assert!(compiled.arena.bytes() > 0);
            }
            if panel == (0..10) {
                let over_cap = Hosting::from_integer_schedule(
                    &[(RoundBatch::Bytecode, &[2_usize][..]); MAX_FRONTEND_MEMBERS],
                    &[],
                );
                let over_limit = proof::check_frontend(&checked, &over_cap);
                assert!(matches!(
                    over_limit,
                    Err(BinaryJoltVerifierError::ProofDecode(
                        ProofDecodeError::Dimensions
                    ))
                ));
            }
        }
    }
}

// keep: (b) mask-63 slot schedules must match the queued M, X, Keccak and straddle gathers exactly.
#[test]
fn strict_release_mask63_resident_prefix() {
    use crate::device::family_prefix_shares;

    let (pre, statement, final_pc, log_ram) =
        release_mask63_fixture(HashSuite::Sha3_256, DescriptorPolicy::release());
    let advice = AdviceRegion::new(&statement.device.memory_layout, 8).unwrap();
    let oracle_bytes = oracle_bytes_for(&pre, advice);
    let mut cache = CutPlanCache::default();
    for (m, x, exponents, extra_members, shares) in [
        (true, false, [0; 8], 0, 0),
        (false, true, [0; 8], 4, 2),
        (true, true, [0; 8], 4, 2),
        (false, false, [0, 0, 0, 0, 0, 0, 1, 1], 4, 1),
        (true, false, [0, 0, 0, 0, 0, 0, 1, 1], 4, 1),
        (false, true, [0, 0, 0, 0, 0, 0, 1, 1], 8, 2),
        (true, true, [0, 0, 0, 0, 0, 0, 1, 1], 8, 2),
        (true, true, [1, 10, 10, 0, 1, 0, 1, 1], 10, 4),
    ] {
        let mut header = empty_bigint_header();
        header.integer_counts = MOpcode::ALL.map(|op| u64::from(m && op == MOpcode::MUL));
        header.counts[0] = u64::from(x);
        let checked = admit_resident_statement(
            &pre,
            ResidentAdmissionSpec {
                statement: &statement,
                log_T: TraceExponent::literal::<12>(),
                log_K_ram: log_ram,
                exponents: &exponents,
                final_pc,
                integer_counts: None,
                bigint_header: Some(header),
                require_release_policy: true,
            },
        )
        .unwrap();
        let families = checked.families();
        assert_eq!(family_prefix_shares(families), shares);
        let cut = AdvisedCut::new(families, None).unwrap();
        let plan = cache
            .plan_working(&pre, 12, 0, Role::Single, &cut, oracle_bytes)
            .unwrap();
        let products = plan.shape.outer_products_for(families);
        assert_eq!(products.is_some(), !families.binary().is_empty());
        if let Some(products) = products {
            assert!(!products.accepts(&[]));
        }
        let slots = plan
            .shape
            .router_layouts_for(families)
            .slots
            .as_ref()
            .unwrap();
        let binary: usize = families
            .binary()
            .iter()
            .map(|entry| {
                let family = FamilyKind::from_code(entry.kind).unwrap();
                binary_jolt_verifier::bitz::bridge::gf::sources(family).len()
            })
            .sum();
        let members =
            checked.prepared_integer().unwrap().record_draws() - 1 + extra_members + binary;
        let job = slots.select_resident(members, shares).unwrap();
        assert_eq!(job.schedule().batch_claim().unwrap().coefficients.len, 2);
        assert!(job.accepts_resident_prefix(members, shares));
        assert!(!job.accepts_resident_prefix(members + 1, shares));
        assert!(!job.accepts_resident_prefix(members, shares + 1));
        let capacity = StrictReleaseCapacities::from_checked(&checked).unwrap();
        assert!(capacity.reduce_family.is_some());
        let has_straddles = exponents[6] != 0 || exponents[7] != 0;
        if x {
            let ports = plan.shape.bigint_ports_for(families).unwrap();
            assert_eq!(
                ports.prefix_fields_cap,
                ResidentPrefixTables::gather_fields(members, shares, capacity.prefix_pairs)
                    .unwrap()
            );
            let links = checked.port_links();
            let gather_index = links.flags.len() + links.classes.len();
            let gather = capacity.hosted_cycles[gather_index];
            assert!(gather.resident_wire_fields > 0);
            assert_eq!(gather.wire_fields > 0, m || binary != 0 || has_straddles);
        } else if has_straddles {
            let gather = capacity.hosted_cycles[0];
            assert_eq!(gather.resident_wire_fields, 0);
            assert!(gather.wire_fields >= 2);
        }
    }
}

// keep: (a) strict streams must bind each occupied or empty cut independently
#[test]
fn strict_release_multicut_differing_descriptors_both_suites() {
    use crate::CapabilityMiss;
    use binary_jolt_verifier::error::{BinaryJoltVerifierError, ProofDecodeError};
    use binary_jolt_verifier::hosting::Hosting;
    use std::ops::Range;

    const OCCUPIED_EXPONENTS: [u8; 8] = [1, 10, 10, 0, 1, 0, 1, 1];
    const EMPTY_EXPONENTS: [u8; 8] = [0; 8];
    for suite in HashSuite::ALL {
        let (pre, statement, final_pc, log_ram) =
            release_mask63_fixture(suite, DescriptorPolicy::release());
        let admit_panel = |panel: Range<usize>, with_m: bool, exponents: &'static [u8; 8]| {
            let header = BigintHeader {
                integer_counts: MOpcode::ALL.map(|op| u64::from(with_m && op == MOpcode::MUL)),
                counts: std::array::from_fn(|i| u64::from(panel.contains(&i))),
            };
            admit_resident_statement(
                &pre,
                ResidentAdmissionSpec {
                    statement: &statement,
                    log_T: TraceExponent::literal::<12>(),
                    log_K_ram: log_ram,
                    exponents,
                    final_pc,
                    integer_counts: None,
                    bigint_header: Some(header),
                    require_release_policy: true,
                },
            )
            .unwrap()
        };

        let c0 = admit_panel(0..5, true, &OCCUPIED_EXPONENTS);
        let c1 = admit_panel(5..10, true, &OCCUPIED_EXPONENTS);
        let c2 = admit_panel(0..0, false, &EMPTY_EXPONENTS);
        let undeclared = admit_panel(2..7, true, &OCCUPIED_EXPONENTS);
        assert_ne!(c0.families(), c1.families());
        assert_ne!(c0.families(), c2.families());
        assert!(c0.chains().unwrap().has_shared_ticks());
        assert!(c1.chains().unwrap().has_shared_ticks());
        assert!(!c2.chains().unwrap().has_shared_ticks());

        let advice = AdviceRegion::new(&statement.device.memory_layout, 8).unwrap();
        let oracle_bytes = oracle_bytes_for(&pre, advice);
        let cut0 = AdvisedCut::new(c0.families(), Some(5)).unwrap();
        let cut1 = AdvisedCut::new(c1.families(), Some(5)).unwrap();
        let cut2 = AdvisedCut::new(c2.families(), None).unwrap();
        let mut cache = CutPlanCache::default();
        let p0 = cache
            .plan_working(&pre, 12, 0, Role::First, &cut0, oracle_bytes)
            .unwrap();
        let p1 = cache
            .plan_working(&pre, 12, 1, Role::Middle, &cut1, oracle_bytes)
            .unwrap();
        let p2 = cache
            .plan_working(&pre, 12, 2, Role::Last, &cut2, oracle_bytes)
            .unwrap();
        for (plan, checked) in [(&p0, &c0), (&p1, &c1), (&p2, &c2)] {
            assert!(plan.shape.is_strict_release() && plan.shape.requires_device());
            assert_eq!(plan.shape.check_strict_release_binding(checked), Ok(()));
            assert_eq!(
                plan.shape.check_strict_release_binding(&undeclared),
                Err(CapabilityMiss::Continuation)
            );
        }
        let e0 = p0
            .shape
            .strict_release_expectations_for(Some(c0.families()))
            .unwrap();
        let e1 = p1
            .shape
            .strict_release_expectations_for(Some(c1.families()))
            .unwrap();
        let e2 = p2
            .shape
            .strict_release_expectations_for(Some(c2.families()))
            .unwrap();
        assert!(e0.has_arithmetic && e0.has_shared_ticks && e0.has_reduce_family);
        assert!(e1.has_arithmetic && e1.has_shared_ticks && e1.has_reduce_family);
        assert!(!e2.has_arithmetic && !e2.has_shared_ticks && !e2.has_reduce_family);

        let b0 = p0.shape.bitz_layouts_for(c0.families()).unwrap();
        let b1 = p1.shape.bitz_layouts_for(c1.families()).unwrap();
        assert!(b0.fault_slot().is_some());
        assert!(b1.fault_slot().is_some());
        assert!(p2.shape.bitz_layouts_for(c2.families()).is_none());

        assert!(p0.shape.router_layouts_for(c0.families()).cycles.is_some());
        assert!(p1.shape.router_layouts_for(c1.families()).cycles.is_some());
        assert!(p0
            .shape
            .memory_layouts_for(c0.families())
            .covers_hosted_ports(&c0));
        assert!(p1
            .shape
            .memory_layouts_for(c1.families())
            .covers_hosted_ports(&c1));

        let over_cap = Hosting::from_integer_schedule(
            &[(RoundBatch::Bytecode, &[2_usize][..]); MAX_FRONTEND_MEMBERS],
            &[],
        );
        assert!(matches!(
            proof::check_frontend(&c0, &over_cap),
            Err(BinaryJoltVerifierError::ProofDecode(
                ProofDecodeError::Dimensions
            ))
        ));
    }
}

fn build_mask63_elf(include_gf: bool, read_gf_hi: bool, include_sponge: bool) -> Vec<u8> {
    use binary_jolt_isa::{BigintFlavour, KeccakCall};

    let mut words = vec![asm::auipc(10, 2), asm::addi(5, 0, 7), asm::addi(6, 0, 11)];
    for lane in 0..8 {
        words.push(asm::sd(10, 5, lane * 8));
    }
    // Integer M (`MUL x7, x5, x6`) and Zbc (`CLMUL x8, x5, x6`).
    words.push(0x0262_83b3);
    words.push(0x0a62_9433);
    // Unaligned straddle store + load at offset +3 (scratch buffer x10 + 192).
    words.push(asm::addi(9, 10, 192));
    words.push(asm::sd(9, 7, 3));
    words.push(asm::ld(13, 9, 3));
    if include_gf {
        // Xgf128 reads x2:x3 and x4:x5 and overwrites x8:x9 after the crossing.
        words.extend([
            asm::addi(2, 0, 7),
            asm::addi(3, 0, 11),
            asm::addi(4, 0, 11),
            (0x60 << 25) | (4 << 20) | (2 << 15) | (8 << 7) | 0x0b,
        ]);
        if read_gf_hi {
            words.push(asm::addi(14, 9, 1));
            words.push(asm::addi(15, 9, 2));
        }
    }
    // Xbigint 256-bit MULMOD uses x10 and x11 as inputs and x12 as output.
    words.push(asm::addi(11, 10, 64));
    words.push(asm::addi(12, 10, 128));
    for lane in 0..4 {
        words.push(asm::sd(11, 6, lane * 8));
    }
    words.push(BigintFlavour::from_slot(0, false).unwrap().word());
    words.push(KeccakCall::Sha3_256_64.word());
    if include_sponge {
        words.push(KeccakCall::KeccakF.word());
    }
    words.push(asm::jolt_success());
    build_elf64(&words, &[], StrtabOrder::GnuLd)
}

fn build_mask63_occupied_elf_words(include_sponge: bool) -> Vec<u8> {
    build_mask63_elf(true, false, include_sponge)
}

fn build_mask63_occupied_elf() -> Vec<u8> {
    build_mask63_occupied_elf_words(false)
}

#[cfg(feature = "cuda")]
fn crossings(words: &mut Vec<u32>) {
    // Interleaved classes, five ranks and nonzero deltas in both words.
    for offset in [199, 195, 199, 195, 199] {
        words.push(asm::addi(7, 7, -17));
        words.push(asm::sd(10, 7, offset));
        words.push(asm::ld(13, 10, offset));
    }
}

#[cfg(feature = "cuda")]
fn build_mask63_multi_provider_elf(with_crossings: bool, mul_blocks: i32) -> Vec<u8> {
    use binary_jolt_isa::{BigintFlavour, KeccakCall};

    let mut words = vec![asm::auipc(10, 2), asm::addi(5, 0, 7), asm::addi(6, 0, 11)];
    for lane in 0..8 {
        words.push(asm::sd(10, 5, lane * 8));
    }
    if mul_blocks > 0 {
        const UNROLL: i32 = 32;
        words.push(asm::addi(13, 0, mul_blocks));
        words.extend(std::iter::repeat_n(0x0262_83b3, UNROLL as usize));
        words.push(asm::addi(13, 13, -1));
        words.push(asm::bne(13, 0, -4 * (UNROLL + 1)));
    } else {
        words.push(0x0262_83b3); // MUL x7, x5, x6
    }
    if with_crossings {
        crossings(&mut words);
    }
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

mod audit;

struct Occupied {
    pre: ProverPreprocessing<WhirBits>,
    statement: Statement,
    witness: BinaryJoltWitness,
    cpu_proof: Vec<u8>,
    #[cfg(feature = "cuda")]
    advice: AdviceRegion,
    #[cfg(feature = "cuda")]
    compiled: Arc<CompiledCut>,
    #[cfg(feature = "cuda")]
    families: FamilyDescriptor,
}

enum Occupancy {
    Binary,
    #[cfg(feature = "cuda")]
    Providers,
    #[cfg(feature = "cuda")]
    Crossings,
    #[cfg(feature = "cuda")]
    Mixed,
}

fn occupied(suite: HashSuite) -> Occupied {
    occupied_with_elf(suite, build_mask63_occupied_elf())
}

fn occupied_with_elf(suite: HashSuite, elf: Vec<u8>) -> Occupied {
    occupied_from_elf(elf, suite, Occupancy::Binary)
}

fn occupied_from_elf(elf: Vec<u8>, suite: HashSuite, occupancy: Occupancy) -> Occupied {
    let (binary, straddles, providers) = match occupancy {
        Occupancy::Binary => (true, true, true),
        #[cfg(feature = "cuda")]
        Occupancy::Providers => (false, false, true),
        #[cfg(feature = "cuda")]
        Occupancy::Crossings => (false, true, false),
        #[cfg(feature = "cuda")]
        Occupancy::Mixed => (false, true, true),
    };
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
    if binary {
        let records = out.trace.precompile_records.as_ref().unwrap();
        assert_eq!(records.gf.len(), 1);
        assert_eq!(records.carryless.len(), 1);
        assert_eq!(out.trace.gf_pairs.len(), 1);
        let pair = out.trace.gf_pairs[0];
        assert_eq!((pair.rs1_hi, pair.rs2_hi), (11, 7));
        assert_ne!(pair.rd_hi_pre, pair.rd_hi_post);
        assert!(out
            .trace
            .straddles
            .iter()
            .map(|s| s.words.xor_deltas.is_some())
            .eq([true, false]));
    }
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
        assert_eq!(out.trace.straddles.len(), if straddles { 10 } else { 0 });
    }
    for family in checked.families().straddle_records() {
        assert_eq!(family.is_some(), straddles);
    }
    assert_eq!(checked.families().has_bigint_records(), providers);
    assert_eq!(!checked.families().keccak_ports().is_empty(), providers);
    assert_eq!(checked.families().has_integer_records(), providers);
    if providers {
        assert!(checked.chains().unwrap().has_shared_ticks());
    }
    let advice = AdviceRegion::new(&statement.device.memory_layout, 8).unwrap();
    let cut = AdvisedCut::new(checked.families(), None).unwrap();
    let compiled = CutPlanCache::default()
        .plan_working(
            &pre,
            log_t,
            0,
            Role::Single,
            &cut,
            oracle_bytes_for(&pre, advice),
        )
        .unwrap();
    let memory = compiled.shape.memory_layouts_for(checked.families());
    assert_eq!(memory.has_pair_reads(), binary);
    assert_eq!(memory.has_pair_writes(), binary);
    assert!(memory.covers_hosted_ports(&checked));
    #[cfg(feature = "cuda")]
    let families = checked.families().clone();
    Occupied {
        pre,
        statement,
        witness,
        cpu_proof,
        #[cfg(feature = "cuda")]
        advice,
        #[cfg(feature = "cuda")]
        compiled,
        #[cfg(feature = "cuda")]
        families,
    }
}

// keep: (d) native CUDA mask-63 strict release matches CPU proof bytes across both Sha3_256 and Keccak256
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires CUDA"]
fn strict_release_mask63_cuda_matches_cpu_both_suites() {
    use crate::backend::MemoryWork;
    use crate::CudaBackend;
    use binary_jolt_verifier::verifier::{verify, VerifyRequest};

    let advice_bytes = [0u8; 8];
    for suite in HashSuite::ALL {
        let Occupied {
            pre,
            statement,
            witness,
            cpu_proof,
            advice,
            compiled,
            ..
        } = occupied(suite);
        let oracles = ReleaseOracles::new(&pre, advice, 5).unwrap();
        let oracle_session = oracles.session().unwrap();
        let backend = if suite == HashSuite::Sha3_256 {
            use crate::device::{DeviceHandles, GpuError, Refusal};

            let small = Shape::new(8, 2, Vec::new());
            let handles = DeviceHandles::for_log_t(0, 8).unwrap();
            let mut grown =
                CudaBackend::from_handles_with_plan(handles, &small, fits(&small).unwrap(), 0)
                    .unwrap();
            let target = &compiled.arena;
            let initial_cap = grown.arena_capacity();
            let initial_gen = grown.arena_generation();
            assert!(matches!(
                grown.replan_in_place(&compiled.shape, target.clone(), initial_cap),
                Err(GpuError::Refused(Refusal::Exceeds { .. }))
            ));
            assert_eq!(grown.arena_generation(), initial_gen);
            grown
                .replan_in_place(&compiled.shape, target.clone(), target.bytes())
                .unwrap();
            let grown_gen = grown.arena_generation();
            assert_ne!(grown_gen, initial_gen);
            grown
                .replan_in_place(&compiled.shape, target.clone(), grown.arena_capacity())
                .unwrap();
            assert_eq!(grown.arena_generation(), grown_gen);
            grown
        } else {
            CudaBackend::new(0, &compiled.shape).unwrap()
        };
        let session = backend
            .session_with_oracles(
                &compiled.shape,
                Some(&compiled.arena),
                Some(&oracle_session),
                oracle_session.working_inputs(&compiled.shape),
            )
            .unwrap();
        assert!(session.stage_image(&pre));

        // Reuse the session to exercise port-view leases across cuts.
        for cuts in 1..=2 {
            let gpu_proof = prove_with_untrusted_advice_in(
                &pre,
                &statement,
                &witness,
                &BinaryJoltBackend::optimized(),
                &session,
                &advice_bytes,
                SourcePreparation::Cpu,
            )
            .unwrap();
            let snap = session.strict_release_completions();
            assert_eq!(snap.keccak_layers, 12);
            assert!(
                snap.published
                    && snap.front >= 1
                    && snap.shared_ticks >= 1
                    && snap.whir_commit >= 1
                    && snap.whir_open >= 1
            );
            assert_eq!(session.memory_fallbacks(), MemoryWork::default());
            assert_eq!(session.device_work().outer, cuts);
            assert_eq!(session.router_slots_work(), cuts);
            assert_eq!(session.router_cycles_work(), cuts);
            assert_eq!(
                session.memory_work(),
                MemoryWork {
                    read: cuts,
                    image: cuts,
                    value: cuts,
                    bytecode: cuts,
                }
            );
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
}

// keep: (d) multi-provider M + Xbigint + Keccak prefix matches CPU bytes and verifies on CUDA in both suites.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires CUDA"]
fn strict_release_multi_provider_prefix_matches_cpu() {
    for suite in HashSuite::ALL {
        check_binary_empty(occupied_from_elf(
            build_mask63_multi_provider_elf(false, 0),
            suite,
            Occupancy::Providers,
        ));
    }
}

// keep: (b) placed M with no sparse members and an auxiliary oracle proves byte-equal on CUDA.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires CUDA"]
fn strict_release_mul_only_auxiliary_matches_cpu() {
    for suite in HashSuite::ALL {
        // 256 * 32 = 8,192 MUL (2^21 bits) + 1 Secp256k1MulMod (1,281 bits) gives log_N = 22,
        // the smallest exponent where BitzVersion::XBIGINT requires an auxiliary WHIR oracle.
        let case = occupied_from_elf(
            build_mask63_multi_provider_elf(false, 256),
            suite,
            Occupancy::Providers,
        );
        let bitz = case
            .compiled
            .shape
            .bitz_layouts_for(&case.families)
            .unwrap();
        assert!(bitz.sparse.is_empty());
        assert!(bitz.auxiliary_whir().is_some());
        check_binary_empty(case);
    }
    // keep: (b) host-row auxiliary commits fail closed before the transcript changes
    use crate::{CapabilityMiss, CudaBackend};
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

// keep: (d) scalar-only and mixed strict cuts match CPU bytes on both suites across lease reuse.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires CUDA"]
fn strict_release_straddle_ports_both_suites() {
    for suite in HashSuite::ALL {
        let mut words = vec![asm::auipc(10, 2), asm::addi(7, 0, 7)];
        crossings(&mut words);
        words.push(asm::jolt_success());
        check_binary_empty(occupied_from_elf(
            build_elf64(&words, &[], StrtabOrder::GnuLd),
            suite,
            Occupancy::Crossings,
        ));
        check_binary_empty(occupied_from_elf(
            build_mask63_multi_provider_elf(true, 0),
            suite,
            Occupancy::Mixed,
        ));
    }
}

#[cfg(feature = "cuda")]
fn check_binary_empty(case: Occupied) {
    use crate::backend::MemoryWork;
    use crate::CudaBackend;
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
    for cuts in 1..=2 {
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
        assert_eq!(session.router_slots_work(), cuts);
        assert_eq!(session.router_cycles_work(), cuts);
        assert_eq!(session.memory_fallbacks(), MemoryWork::default());
        assert_eq!(
            session.memory_work(),
            MemoryWork {
                read: cuts,
                image: cuts,
                value: cuts,
                bytecode: cuts,
            }
        );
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

// keep: (a) T26 Xbigint cycle+link budgets stay under 1.21 GB with resident-only class-link slots across sampled cut count vectors
#[test]
fn strict_release_t26_xbigint_cut_count_budgets() {
    use crate::continuation_plan::bridge::IntegerBridgeCapacity;
    use binary_jolt_verifier::bitz::bridge::bigint::BigintCycleValues;

    let (pre, statement, final_pc, log_ram) =
        release_mask63_fixture(HashSuite::Sha3_256, DescriptorPolicy::release());
    let m_only_counts = MOpcode::ALL.map(|op| u64::from(op == MOpcode::MUL));

    // Sampled per-class Xbigint count vectors from blocks 1000000, 26437503, and 26472628,
    // injected into `release_mask63_fixture` (bytecode/RAM sizes remain fixture-sized).
    let cuts: &[(&str, [u64; 10])] = &[
        ("1000000/0", [2395, 439, 16, 2, 0, 0, 0, 0, 0, 0]),
        (
            "26437503/0",
            [630_822, 115_656, 4208, 526, 0, 0, 0, 0, 0, 0],
        ),
        (
            "26437503/1",
            [74776, 13601, 504, 63, 0, 0, 0, 0, 108_652, 545],
        ),
        ("26437503/2", [50371, 9233, 336, 42, 0, 0, 0, 0, 0, 0]),
        ("26437503/3", [23972, 4396, 160, 20, 0, 0, 0, 0, 0, 0]),
        ("26472628/0", [656_764, 269, 2152, 269, 0, 0, 0, 0, 0, 0]),
        ("26472628/1", [15001, 6, 56, 7, 0, 0, 0, 0, 0, 0]),
        ("26472628/2", [233_680, 96, 760, 95, 0, 0, 0, 0, 0, 0]),
        ("26472628/3", [51342, 21, 168, 21, 0, 0, 0, 0, 0, 0]),
        (
            "26472628/4",
            [68026, 28, 224, 28, 4260, 2, 2, 1, 124_177, 11],
        ),
        ("26472628/5", [0; 10]),
    ];

    for &(name, counts) in cuts {
        let header = BigintHeader {
            integer_counts: m_only_counts,
            counts,
        };
        let checked = admit_resident_statement(
            &pre,
            ResidentAdmissionSpec {
                statement: &statement,
                log_T: TraceExponent::literal::<26>(),
                log_K_ram: log_ram,
                exponents: &[0; 8],
                final_pc,
                integer_counts: None,
                bigint_header: Some(header),
                require_release_policy: true,
            },
        )
        .unwrap();
        let families = checked.families();
        let capacities = StrictReleaseCapacities::from_checked(&checked).unwrap();
        let bridge = IntegerBridgeCapacity::for_families(families).unwrap();
        let port_links = checked.port_links();
        let flags = port_links.flags.len();
        for (i, link) in port_links.classes.iter().enumerate() {
            let cap = capacities.hosted_cycles[flags + i];
            assert!(cap.is_resident_only(), "{name} class link {i} not resident");
            assert_eq!(cap.resident_wire_fields, link.output_slots().len());
        }
        let gather_cap = capacities.hosted_cycles[flags + port_links.classes.len()];
        let m_cap = bridge.hosted_cycles[0];
        assert_eq!(gather_cap.columns, m_cap.columns, "{name} gather columns");
        assert_eq!(
            gather_cap.input_fields, m_cap.input_fields,
            "{name} gather input_fields"
        );
        assert_eq!(
            gather_cap.wire_fields, m_cap.wire_fields,
            "{name} gather wire_fields"
        );
        let shape = strict_shape_for(&pre, &checked, true).unwrap();
        if counts.iter().any(|&c| c > 0) {
            assert_eq!(
                gather_cap.resident_wire_fields,
                BigintCycleValues::field_count(families).unwrap(),
                "{name} gather resident_wire_fields"
            );
            let ports = shape.bigint_ports_for(families).unwrap();
            let cycles = ports.cycles.as_ref().unwrap();
            let x_bytes = cycles.total_bytes() + ports.link_scratch.total_bytes();
            assert!(
                x_bytes <= 1_210_000_000,
                "{name}: X cycle+link bytes {x_bytes} exceeds 1.21 GB"
            );
        } else {
            assert_eq!(gather_cap.resident_wire_fields, 0);
            assert!(shape.bigint_ports_for(families).is_none());
        }
    }
}

// keep: (a) equal-shape working cuts share one compiled layout across roles while differing families, log_t, or oracle budgets miss and reuse program artifacts
#[test]
fn cut_plan_cache_reuses_equal_shapes_and_separates_distinct_shapes() {
    use crate::continuation_plan::CutPlanCache;
    use binary_jolt_verifier::continuation::Role;
    use std::sync::Arc;

    let (pre, statement, final_pc, log_ram) =
        release_mask63_fixture(HashSuite::Sha3_256, DescriptorPolicy::release());
    let admit = |log_t: TraceExponent, x0: u64| {
        let bigint_header = Some(BigintHeader {
            integer_counts: MOpcode::ALL.map(|op| u64::from(op == MOpcode::MUL)),
            counts: [x0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        });
        let spec = ResidentAdmissionSpec {
            statement: &statement,
            log_T: log_t,
            log_K_ram: log_ram,
            exponents: &[0; 8],
            final_pc,
            integer_counts: None,
            bigint_header,
            require_release_policy: true,
        };
        admit_resident_statement(&pre, spec).unwrap()
    };
    let (fam_a, fam_b, fam_t13) = (
        admit(TraceExponent::literal::<12>(), 2),
        admit(TraceExponent::literal::<12>(), 4),
        admit(TraceExponent::literal::<13>(), 2),
    );
    let cut_a_out = AdvisedCut::new(fam_a.families(), Some(5)).unwrap();
    let cut_a_last = AdvisedCut::new(fam_a.families(), None).unwrap();
    let cut_b_out = AdvisedCut::new(fam_b.families(), Some(5)).unwrap();
    let cut_t13_out = AdvisedCut::new(fam_t13.families(), Some(5)).unwrap();

    let (mut cache, oracle_bytes) = (CutPlanCache::default(), 64 << 20);
    let first = cache
        .plan_working(&pre, 12, 0, Role::First, &cut_a_out, oracle_bytes)
        .unwrap();
    let (_, folds0, programs0) = cache.artifact_counts();
    let middle = cache
        .plan_working(&pre, 12, 1, Role::Middle, &cut_a_out, oracle_bytes)
        .unwrap();
    let last = cache
        .plan_working(&pre, 12, 2, Role::Last, &cut_a_last, oracle_bytes)
        .unwrap();
    assert!(Arc::ptr_eq(&first, &middle) && Arc::ptr_eq(&first, &last));
    assert_eq!(cache.entry_count(), 1);

    // Invalid role/index/snapshot combinations still fail on a cached shape.
    assert!(cache
        .plan_working(&pre, 12, 0, Role::Middle, &cut_a_out, oracle_bytes)
        .is_err());
    assert!(cache
        .plan_working(&pre, 12, 1, Role::Middle, &cut_a_last, oracle_bytes)
        .is_err());

    let diff_family = cache
        .plan_working(&pre, 12, 1, Role::Middle, &cut_b_out, oracle_bytes)
        .unwrap();
    assert!(!Arc::ptr_eq(&first, &diff_family));
    assert!(
        first.shape.matches_plan(&first.arena) && !diff_family.shape.matches_plan(&first.arena)
    );
    let (_, folds1, programs1) = cache.artifact_counts();
    assert_eq!(
        (cache.entry_count(), folds1, programs1),
        (2, folds0, programs0)
    );

    let diff_oracle = cache
        .plan_working(&pre, 12, 1, Role::Middle, &cut_a_out, oracle_bytes * 2)
        .unwrap();
    let diff_log_t = cache
        .plan_working(&pre, 13, 0, Role::First, &cut_t13_out, oracle_bytes)
        .unwrap();
    assert!(!Arc::ptr_eq(&first, &diff_oracle) && !Arc::ptr_eq(&first, &diff_log_t));
    assert_eq!(cache.entry_count(), 4);
}

// keep: (a) multi-chunk streams size to the block envelope within 31 GiB, grow up to the former cap when needed, and refuse oversized cuts without touching the arena
#[test]
fn working_envelope_covers_block_growth_within_device_headroom() {
    use crate::continuation_plan::{working_envelope_bytes, working_growth_cap_bytes};
    use crate::device::{fits, GpuError, Refusal, DEVICE_BYTES};
    use crate::Device;

    let (oracle_bytes, device_free) = (4_624_301_568_u64, Some(28_465_152_512_u64));
    let budget_cap = (DEVICE_BYTES - (1536 << 20)) - oracle_bytes;
    let former_cap = (DEVICE_BYTES - (1 << 30)) - oracle_bytes;
    let measured_rows = [
        // (cut 0 plan bytes, expected working capacity, largest later cut)
        (23_575_871_744_u64, 25_723_355_392_u64, 23_430_929_920_u64),
        (23_569_280_512_u64, 25_716_764_160_u64, 24_715_589_376_u64),
        (24_740_230_400_u64, 26_887_714_048_u64, 23_427_607_552_u64),
    ];
    for (plan_bytes, expected_capacity, max_later_cut) in measured_rows {
        assert_eq!(
            working_envelope_bytes(plan_bytes, oracle_bytes, false, device_free),
            plan_bytes
        );
        let envelope = working_envelope_bytes(plan_bytes, oracle_bytes, true, device_free);
        assert_eq!(envelope, expected_capacity);
        assert!(envelope <= budget_cap);
        assert!(envelope >= max_later_cut + 92_731_168);
        assert!(oracle_bytes + envelope + 735_313_920 < DEVICE_BYTES);
    }
    assert_eq!(
        working_envelope_bytes(140 << 20, 50 << 20, true, Some(30 << 30)),
        (140 << 20) + (1536 << 20)
    );
    assert_eq!(
        working_envelope_bytes(18 << 30, oracle_bytes, true, device_free),
        21_260_088_320
    );
    assert_eq!(
        working_envelope_bytes(25_500_000_000, oracle_bytes, true, device_free),
        budget_cap
    );
    assert_eq!(
        working_envelope_bytes(24_740_230_400, oracle_bytes, true, Some(25_000_000_000)),
        24_740_230_400
    );
    assert_eq!(
        working_growth_cap_bytes(oracle_bytes, 25_716_764_160, Some(2_635_142_144)),
        former_cap
    );
    assert_eq!(
        working_growth_cap_bytes(oracle_bytes, 25_716_764_160, None),
        former_cap
    );
    assert!(
        working_growth_cap_bytes(oracle_bytes, 25_716_764_160, Some(500 << 20)) < 25_716_764_160
    );

    let (small, large) = (Shape::new(8, 2, Vec::new()), Shape::new(10, 4, Vec::new()));
    let (small_plan, large_plan) = (fits(&small).unwrap(), fits(&large).unwrap());
    let mut device = Device::fixed_arena_for_test(
        small_plan.clone(),
        usize::try_from(small_plan.bytes()).unwrap(),
    );
    let before = device.arena_state_for_test();
    assert!(matches!(
        device.replan_in_place(&large, large_plan.clone(), small_plan.bytes()),
        Err(GpuError::Refused(Refusal::Exceeds { peak, capacity }))
            if peak == large_plan.bytes() && capacity == small_plan.bytes()
    ));
    assert_eq!(device.arena_state_for_test(), before);
}
