use std::collections::BTreeMap;
use std::sync::Arc;

use binary_jolt_arith::keccak::KeccakPartition;
use binary_jolt_arith::{Addon, Configuration, TraceExponent};
use binary_jolt_isa::BigintFlavour;
use binary_jolt_prover::bitz::bridge::{memory_words, PortedProvider};
use binary_jolt_prover::commitment::transparent::TransparentBits;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::family::{FamilyWitness, ResidentBigintSource};
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::prover::bigint::{ResidentBigintBridge, ResidentBigintRun};
use binary_jolt_prover::prover::ProverPreprocessing;
use binary_jolt_prover::stages::hosted::device::{
    BridgeGatherSpec, HostedDeviceSpec, PortCarrierSpec, PortSendSpec, PortTableSpec,
    SymbolicPortFamily,
};
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::stages::link::ports::{Lanes, PortRecord, PortWitness};
use binary_jolt_prover::state::ProofScope;
use binary_jolt_prover::test_programs::{program_fixture_under, Program};
use binary_jolt_verifier::bitz::bigint::{BigintHeader, BigintPlacement};
use binary_jolt_verifier::bitz::bridge::bigint::{
    log_class_records, record_phase, registration_phase, BigintCycleValues, RegisteredBigint,
};
use binary_jolt_verifier::bitz::bridge::bigint_record::BigintRecordReduction;
use binary_jolt_verifier::bitz::bridge::claims::{PendingCycleClaim, SourceId};
use binary_jolt_verifier::bitz::bridge::ports::prefix::PortExit;
use binary_jolt_verifier::bitz::bridge::ports::{
    OffsetGather, PortGeometry, PortPrefix, PortProvider, PortView,
};
use binary_jolt_verifier::bitz::bridge::weights::{Omega, OmegaTensor, TableBits};
use binary_jolt_verifier::bitz::leaves::{BigintNativeEndpoint, NormalizedLeaves};
use binary_jolt_verifier::bitz::piop::BIGINT_CLASSES;
use binary_jolt_verifier::claims::router_cycle::ports::PortCells;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::grinding::{PhaseTable, VectorProver};
use binary_jolt_verifier::points::{eq_index, WordLift};
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::RouterCycleValues;
use binary_jolt_verifier::stages::link::pointer::MirrorCoefficients;
use binary_jolt_verifier::stages::link::record::RecordRelation;
use binary_jolt_verifier::stages::memory::read::ports::RamPortFields;
use binary_jolt_verifier::stages::reduce::ports::{
    family_members, FamilyDraws, Functional, PortFamily, PortGeometry as ReducePortGeometry,
    PortPoints, PortReads, PushedWeight, WordSource,
};
use binary_jolt_verifier::stages::router::cycles::ports::{
    ClassLink, ClassLinkDraw, PortLinkValues,
};
use binary_jolt_verifier::statement::{CheckedInputs, Statement};
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use binary_jolt_verifier::HashSuite;
use common::constants::RAM_START_ADDRESS;
use jolt_field::{Field, One, Zero, F128};
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::{ProveRounds, RoundGroupKey, SumcheckError};
use jolt_transcript::ClearDomain;

use super::bridge::{
    assemble_port_exit, build_prefix_packet, eval_class_prefix, eval_class_ram_claims,
    verify_advice_coverage, ClassLinkScratchLayout, ResidentArithmetic, ResidentBridge,
    ResidentBridgeRun,
};
use super::bytecode::{
    close_bigint_claims, eval_committed_indicators, expected_bigint_port_relations,
    BigintRecordProjectionPlan,
};
use super::cycles::eval_class_link_target;
use super::registration::{RegistrationGate, RegistrationRoute};
use super::view::{PortScheduleHandlesInput, ResidentBigintPortView};
use super::{BigintPortLayout, BigintScheduleError, MixedSlotMember, PREFIX_BIT_SUMS_LEN};
use crate::continuation_plan::bridge::IntegerBridgeCapacity;
use crate::device::schedule::bytecode::projection::{Family, Group, ResidentProjection};
use crate::device::schedule::hosted_records::ports::{
    CompactPortFamilyImage, PortProjectionPlan, PortSourceBinding,
};
use crate::device::schedule::ram::ports::history::HistoryIdentity;
use crate::device::schedule::ram::ports::{FamilyHistory, Prefix};
use crate::device::{Device, DeviceTable, DeviceTelemetry, GpuError, OpError, ProofContext, Shape};
use crate::CudaBackend;

fn f(x: u128) -> F128 {
    F128::from_raw(x)
}

fn test_context(shape: &Shape) -> ProofContext {
    Device::new(0, shape).expect("device").begin().expect("ctx")
}

fn fresh_transcript(seed: u8) -> BinaryJoltTranscript {
    BinaryJoltTranscript::new_with_seed(&[seed; 32].into(), &0u64, [0; 32])
}

fn reg_vectors(placement: &BigintPlacement) -> VectorProver {
    let phases = PhaseTable::for_phases([registration_phase(placement)]).expect("phases");
    VectorProver::for_statement(phases.planned_phases())
}

fn identity(log_t: u32, address_bits: u32) -> HistoryIdentity {
    HistoryIdentity {
        proof: ProofScope::fixture().expect("scope"),
        cut: 1,
        generation: 7,
        statement: [1; 32],
        program: [2; 32],
        descriptor: [3; 32],
        suite: HashSuite::Sha3_256,
        incoming: [4; 32],
        lowest_address: RAM_START_ADDRESS,
        address_bits,
        log_t,
    }
}

fn ported_checked(
    classes: &[(BigintFlavour, u64)],
) -> (
    Statement,
    ProverPreprocessing<TransparentBits>,
    BinaryJoltWitness,
    BigintHeader,
) {
    let config = Configuration::RV64I.with(Addon::Xbigint);
    let (statement, pp, witness) =
        program_fixture_under(Program::CountingLoop, 6, ProgramMode::Committed, config);
    let mut counts = [0u64; BIGINT_CLASSES];
    for &(flavour, live) in classes {
        counts[usize::from(flavour.index())] = live;
    }
    let header = BigintHeader {
        counts,
        integer_counts: Default::default(),
    };
    (statement, pp, witness, header)
}

fn build_checked<'a>(
    statement: &'a Statement,
    pp: &'a ProverPreprocessing<TransparentBits>,
    witness: &BinaryJoltWitness,
    header: BigintHeader,
) -> CheckedInputs<'a, TransparentBits> {
    CheckedInputs::of_statement(
        pp.verifier(),
        statement,
        witness.trace_exponent().expect("trace exponent"),
        witness.layout().log_K_ram() as u8,
        witness.final_pc(),
    )
    .expect("checked statement")
    .with_key_bigint_counts(header)
    .expect("with key bigint counts")
}

fn sample_native_endpoints(placement: &BigintPlacement) -> Vec<BigintNativeEndpoint> {
    let mut endpoints = Vec::new();
    for class in placement.classes() {
        let log_rec = log_class_records(class);
        let omega = Omega::tensors(vec![
            OmegaTensor::scalar_window(0, vec![f(3); log_rec]).expect("tensor")
        ])
        .expect("omega");
        endpoints.push(BigintNativeEndpoint {
            ordinal: class.ordinal(),
            source: SourceId::RamPre,
            weights: vec![(0, omega.clone())],
            value: f(11 + class.ordinal() as u128),
        });
        let post_offset = if class.ports().is_some_and(|t| t.bases().len() == 3) {
            8
        } else {
            4
        };
        endpoints.push(BigintNativeEndpoint {
            ordinal: class.ordinal(),
            source: SourceId::RamPost,
            weights: vec![(post_offset, omega)],
            value: f(29 + class.ordinal() as u128),
        });
    }
    endpoints
}

struct SyntheticPortSend {
    family: PortFamily,
    points: PortPoints,
    mirror: Vec<Vec<MirrorCoefficients>>,
    opened: BTreeMap<Functional, usize>,
    tables: Vec<PortTableSpec>,
}

struct SymbolicPortCarrier {
    relation: RecordRelation,
    family: Arc<SymbolicPortFamily>,
    member: usize,
    input: F128,
    send: Option<SyntheticPortSend>,
}

impl ProveRounds<F128> for SymbolicPortCarrier {
    fn num_rounds(&self) -> usize {
        self.family.members()[self.member].degrees.len()
    }
    fn prove_round(
        &mut self,
        _bind: Option<F128>,
        _round: usize,
        _previous_claim: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        Err(SumcheckError::backend(BigintScheduleError::Shape(
            "symbolic carrier requires device execution",
        )))
    }
    fn finish_rounds(&mut self, _bind: F128) -> Result<(), SumcheckError<F128>> {
        Err(SumcheckError::backend(BigintScheduleError::Shape(
            "symbolic carrier requires device execution",
        )))
    }
}

impl HostedProver for SymbolicPortCarrier {
    fn device_spec(&self) -> Option<HostedDeviceSpec<'_>> {
        Some(HostedDeviceSpec::PortCarrier(PortCarrierSpec {
            relation: self.relation,
            kernel: None,
            symbolic: self.family.member_spec(self.member),
            send: self.send.as_ref().map(|send| PortSendSpec {
                family: &send.family,
                points: &send.points,
                mirror: &send.mirror,
                opened: &send.opened,
                tables: &send.tables,
                replay: None,
            }),
        }))
    }
    fn degrees(&self) -> &[usize] {
        &self.family.members()[self.member].degrees
    }
    fn serial_group(&self) -> Option<&RoundGroupKey> {
        Some(self.family.identity())
    }
    fn input_claim(&self) -> F128 {
        self.input
    }
    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        Ok(Vec::new())
    }
}

fn declare_test_bigint_ports<S: BitsCommitmentScheme>(
    shape: &mut Shape,
    checked: &CheckedInputs<'_, S>,
    prefix_members_cap: usize,
    prefix_pairs_cap: usize,
) {
    let families = checked.families();
    let hosting = checked.hosting().expect("hosting");
    shape
        .memory_read_for_families(families, checked.port_plan(), checked.port_families(), 0)
        .expect("read");
    shape.memory_value(checked.layout()).expect("value");
    shape
        .memory_bytecode(checked.log_K_bytecode())
        .expect("bytecode");
    let plans = shape
        .hosted_bytecode_for_descriptor(families, &hosting, checked.port_families())
        .expect("hosted")
        .expect("bigint plans");
    shape
        .declare_bigint_ports_for_descriptor(
            families,
            checked.port_links(),
            plans,
            prefix_members_cap,
            prefix_pairs_cap,
        )
        .expect("ports");
}

mod projections;

// keep: (e) malformed exits, missing Keccak prefix, foreign view identity/invocation, and device faults fail closed
#[test]
#[ignore = "device suite: requires CUDA GPU"]
fn malformed_exits_keccak_prefix_join_binding_and_device_faults() {
    let mul = BigintFlavour::from_index(0).expect("mul");
    let (statement, pp, witness, header) = ported_checked(&[(mul, 1)]);
    let checked = build_checked(&statement, &pp, &witness, header);
    let placement = checked.families().bigint_placement().expect("placement");
    let plan = checked.port_plan();

    // Malformed exit (wrong delta count) rejected.
    assert!(assemble_port_exit(placement, f(1), &[], &[]).is_err());
    let mut t = fresh_transcript(14);
    let mut v = reg_vectors(placement);
    let reg = RegisteredBigint::register(
        &ClearDomain,
        placement,
        &sample_native_endpoints(placement),
        (&mut t, &mut v),
    )
    .expect("reg");
    let pending = PendingCycleClaim {
        r_bit: vec![f(1); 6],
        alphas: vec![f(1); reg.gathers().len()],
        residual: f(0),
    };
    let bad_exit = PortExit {
        memory: Some(f(1)),
        deltas: vec![f(1), f(2)],
    };
    assert!(build_prefix_packet(plan, placement, &reg, &pending, &bad_exit, None, 0).is_err());

    // Omitting Keccak PortPrefix when `keccak_ported > 0` fails closed; supplying it joins cleanly.
    let ok_exit_with_k = PortExit {
        memory: Some(f(1)),
        deltas: vec![f(2), f(3)],
    };
    assert!(
        build_prefix_packet(plan, placement, &reg, &pending, &ok_exit_with_k, None, 1).is_err()
    );
    let mut k_gather = OffsetGather::new(SourceId::RamPre);
    let k_r_bit: [F128; 6] = [f(1); 6];
    let k_omega = Omega::tensors(vec![
        OmegaTensor::word_window(0, vec![], &k_r_bit).expect("w")
    ])
    .expect("o");
    let k_prov = PortProvider::Keccak(KeccakPartition::Short);
    k_gather
        .add_port_weight(k_prov, 0, f(5), &k_omega)
        .expect("k weight");
    let k_prefix = PortPrefix::new(
        [PortGeometry {
            provider: k_prov,
            ports: 1,
            words: 1,
            lane_bits: 0,
            records: 0,
        }]
        .into_iter(),
        [(&k_gather, f(7))],
        &pending.r_bit,
        &[f(3)],
    )
    .expect("k pref");
    // Joining X + Keccak through verifier's PortPrefix::join succeeds cleanly when both are supplied.
    assert!(build_prefix_packet(
        plan,
        placement,
        &reg,
        &pending,
        &ok_exit_with_k,
        k_prefix,
        1
    )
    .expect("joined prefix")
    .is_some());

    // Foreign identity, wrong invocation, and out-of-range header base fail closed with mandatory fault latch.
    let mut shape = Shape::new(6, 12, Vec::new());
    let id_h = shape.table::<u32>(4, 0..=10).expect("h");
    let id_o = shape.table::<u64>(12, 0..=10).expect("o");
    let id_d = shape.table::<u64>(4, 0..=10).expect("d");
    let id_f = shape.table::<u32>(2, 0..=10).expect("f");
    let id_rb = shape.table::<F128>(6, 0..=10).expect("rb");
    let id_a = shape.table::<F128>(3, 0..=10).expect("a");
    let id_eq = shape.table::<F128>(2, 0..=10).expect("eq");
    let id_part = shape.table::<F128>(2, 0..=10).expect("part");
    let id_out = shape.table::<F128>(1, 0..=10).expect("out");
    let ctx = test_context(&shape);

    let bad_headers = [5u32, 255, 0, 0]; // base 255 + 4 > 2^8!
    let fault = DeviceTable::from_host(&ctx, id_f, &[0u32, 0]).expect("fault");
    let active_id = identity(6, 8);
    let view = ResidentBigintPortView::from_history(
        active_id,
        1,
        &placement.classes()[0],
        FamilyHistory::Bigint {
            headers: DeviceTable::from_host(&ctx, id_h, &bad_headers).expect("h"),
            old: DeviceTable::from_host(&ctx, id_o, &[0u64; 12]).expect("o"),
            deltas: DeviceTable::from_host(&ctx, id_d, &[0u64; 4]).expect("d"),
        },
        fault.clone(),
    )
    .expect("view");
    let rb = DeviceTable::from_host(&ctx, id_rb, &[f(2); 6]).expect("rb");
    let a = DeviceTable::from_host(&ctx, id_a, &[f(3); 3]).expect("a");

    // Foreign identity or invocation fails closed BEFORE launching.
    let mut foreign_id = active_id;
    foreign_id.generation = 99;
    assert!(matches!(
        eval_class_link_target(&ctx, foreign_id, 1, &view, &rb, None, &a, id_eq, id_part, id_out),
        Err(BigintScheduleError::GenerationMismatch)
    ));
    assert!(matches!(
        eval_class_link_target(&ctx, active_id, 2, &view, &rb, None, &a, id_eq, id_part, id_out),
        Err(BigintScheduleError::GenerationMismatch)
    ));
    assert_eq!(fault.to_host().expect("fault")[0], 0);

    // Matching identity launches and latches device fault on out-of-range base.
    assert!(matches!(
        eval_class_link_target(&ctx, active_id, 1, &view, &rb, None, &a, id_eq, id_part, id_out),
        Err(BigintScheduleError::DeviceFault)
    ));
    assert_ne!(fault.to_host().expect("fault")[0], 0);
}

// keep: (c) grouped staging preserves pair order and values across families and a short last block
#[test]
#[ignore = "device suite: requires CUDA GPU"]
fn stage_slots_mixed_multi_family_short_last_block_matches_unstaged_order() {
    let (mul, inv) = (
        BigintFlavour::from_index(0).expect("mul"),
        BigintFlavour::from_index(1).expect("inv"),
    );
    let (mul_live, inv_live, log_t, addr_bits) = (261usize, 259usize, 11u32, 8u32);
    let (statement, pp, witness, header) =
        ported_checked(&[(mul, mul_live as u64), (inv, inv_live as u64)]);
    let checked = CheckedInputs::of_statement(
        pp.verifier(),
        &statement,
        TraceExponent::try_from(u64::from(log_t)).expect("exp"),
        witness.layout().log_K_ram() as u8,
        witness.final_pc(),
    )
    .expect("checked")
    .with_key_bigint_counts(header)
    .expect("with key bigint counts");
    let placement = checked.families().bigint_placement().expect("placement");
    let (mul_class, inv_class) = (&placement.classes()[0], &placement.classes()[1]);
    let pat = |seed: u64, n: usize| -> Vec<u64> {
        (0..n)
            .map(|i| {
                (i as u64)
                    .wrapping_add(seed)
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    ^ (1u64 << (i % 64))
            })
            .collect()
    };
    let mul_headers: Vec<u32> = (0..mul_live as u32).flat_map(|g| [g, 0, 4, 8]).collect();
    let inv_headers: Vec<u32> = (0..inv_live as u32)
        .flat_map(|g| [(1u32 << 26) | g, 0, 4, 0])
        .collect();
    let (mul_old, mul_deltas) = (pat(1, mul_live * 12), pat(2, mul_live * 4));
    let (inv_old, inv_deltas) = (pat(3, inv_live * 8), pat(4, inv_live * 4));

    let mut shape = Shape::new(log_t, 16, Vec::new());
    let id_mh = shape.table::<u32>(mul_live * 4, 0..=15).expect("mh");
    let id_mo = shape.table::<u64>(mul_live * 12, 0..=15).expect("mo");
    let id_md = shape.table::<u64>(mul_live * 4, 0..=15).expect("md");
    let id_ih = shape.table::<u32>(inv_live * 4, 0..=15).expect("ih");
    let id_io = shape.table::<u64>(inv_live * 8, 0..=15).expect("io");
    let id_id = shape.table::<u64>(inv_live * 4, 0..=15).expect("id");
    let id_f = shape.table::<u32>(2, 0..=15).expect("fault");
    let short = shape
        .table::<F128>(PREFIX_BIT_SUMS_LEN - 1, 0..=15)
        .expect("short output");
    let bridge = IntegerBridgeCapacity::for_families(checked.families()).expect("bridge");
    declare_test_bigint_ports(&mut shape, &checked, bridge.prefix_members, 256);
    let layout = shape.bigint_ports_for(checked.families()).expect("layout");
    let backend = CudaBackend::new(0, &shape).expect("device backend");
    let session = backend.session(&shape).expect("session");
    let ctx = session.context();
    let id = identity(log_t, addr_bits);
    let fault = DeviceTable::from_host(ctx, id_f, &[0u32, 0]).expect("fault");
    let views = vec![
        ResidentBigintPortView::from_history(
            id,
            1,
            mul_class,
            FamilyHistory::Bigint {
                headers: DeviceTable::from_host(ctx, id_mh, &mul_headers).expect("mh"),
                old: DeviceTable::from_host(ctx, id_mo, &mul_old).expect("mo"),
                deltas: DeviceTable::from_host(ctx, id_md, &mul_deltas).expect("md"),
            },
            fault.clone(),
        )
        .expect("mul view"),
        ResidentBigintPortView::from_history(
            id,
            1,
            inv_class,
            FamilyHistory::Bigint {
                headers: DeviceTable::from_host(ctx, id_ih, &inv_headers).expect("ih"),
                old: DeviceTable::from_host(ctx, id_io, &inv_old).expect("io"),
                deltas: DeviceTable::from_host(ctx, id_id, &inv_deltas).expect("id"),
            },
            fault.clone(),
        )
        .expect("inv view"),
    ];
    let source = session
        .attach_resident_bigint(id.proof, &checked, views, id, 1, None)
        .expect("attach");

    let wide = |seed: u64, i: u64| {
        let lo = (seed + i * 3 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let hi = (seed + i * 5 + 7).wrapping_mul(0xd1b5_4a32_d192_ed03);
        f(u128::from(lo) | (u128::from(hi) << 64))
    };
    let r_bit = [3, 5, 7, 11, 13, 17].map(|s| wide(s, s));
    let table_128: Vec<F128> = (0..128u64).map(|i| wide(101, i)).collect();
    let make_omega = |seed: u64| {
        let p_lo: Vec<F128> = (0..8u64).map(|i| wide(seed, i)).collect();
        let p_hi: Vec<F128> = (0..8u64).map(|i| wide(seed + 41, i)).collect();
        Omega::tensors(vec![
            OmegaTensor::new(0, p_lo, TableBits::Word, table_128.clone()).expect("t0"),
            OmegaTensor::word_window(256, p_hi, &r_bit).expect("t1"),
        ])
        .expect("omega")
    };
    let (omega_mul, omega_inv) = (make_omega(19), make_omega(73));
    let ep = |ordinal, source, offsets: &[usize], omega: &Omega, value| BigintNativeEndpoint {
        ordinal,
        source,
        weights: offsets.iter().map(|&o| (o, omega.clone())).collect(),
        value,
    };
    let leaves = NormalizedLeaves {
        bigint_native: vec![
            ep(0, SourceId::RamPre, &[0, 1, 4, 7], &omega_mul, f(11)),
            ep(0, SourceId::RamPost, &[8, 11], &omega_mul, f(29)),
            ep(1, SourceId::RamPre, &[0, 3], &omega_inv, f(13)),
            ep(1, SourceId::RamPost, &[4, 6], &omega_inv, f(31)),
        ],
        ..Default::default()
    };
    let (mut t, mut v) = (fresh_transcript(41), reg_vectors(placement));
    let run = source
        .bridge()
        .register(checked.families(), &leaves, &mut t, &mut v)
        .expect("register");
    let gathers = run.registered().gathers();
    let expected_shares = 3;
    session
        .resident_bigint_session(id.proof)
        .expect("resident session")
        .stage_slots(&session, layout, gathers.len(), expected_shares)
        .expect("stage_slots");
    drop(
        session
            .take_resident_slots_prefix(id.proof)
            .expect("staged"),
    );

    // keep: (b) short output and foreign tables must fail before reading a set latch.
    let resident = session
        .resident_bigint_session(id.proof)
        .expect("resident session");
    ctx.write_host(&fault, &[1u32, 0]).expect("latch");
    let before = DeviceTelemetry::local();
    let mut bad = BigintPortLayout {
        bytecode_plans: layout.bytecode_plans.clone(),
        staged_views: layout.staged_views.clone(),
        prefix_bit_sums: short,
        ..*layout
    };
    let stage = |ports: &BigintPortLayout| {
        resident.stage_slots(&session, ports, gathers.len(), expected_shares)
    };
    assert!(matches!(
        stage(&bad),
        Err(BigintScheduleError::Gpu(GpuError::Op(OpError::Capacity {
            needed: PREFIX_BIT_SUMS_LEN,
            capacity,
        }))) if capacity == PREFIX_BIT_SUMS_LEN - 1
    ));
    assert_eq!(DeviceTelemetry::local(), before);
    bad.prefix_bit_sums = layout.prefix_bit_sums;
    bad.prefix_record_weights = short;
    assert!(matches!(
        stage(&bad),
        Err(BigintScheduleError::Gpu(GpuError::Op(
            OpError::Capacity { .. }
        )))
    ));
    bad.prefix_record_weights = layout.prefix_record_weights;
    bad.prefix_fields = Shape::new(log_t, 16, Vec::new())
        .table::<F128>(layout.prefix_fields_cap, 0..=15)
        .expect("foreign");
    assert!(matches!(
        stage(&bad),
        Err(BigintScheduleError::Gpu(GpuError::Op(
            OpError::ForeignTable
        )))
    ));
    assert!(matches!(
        resident.stage_slots(&session, layout, gathers.len(), 2),
        Err(BigintScheduleError::Shape(_))
    ));
    let mut members: Vec<_> = (0..gathers.len())
        .map(|gather_index| MixedSlotMember::ResidentBigint { gather_index })
        .collect();
    members[1] = MixedSlotMember::ResidentBigint { gather_index: 0 };
    assert!(matches!(
        resident.stage_slots_mixed(&session, layout, &members, expected_shares),
        Err(BigintScheduleError::Shape(_))
    ));
    members[1] = MixedSlotMember::ResidentBigint { gather_index: 1 };
    let ranges = [0..0, 0..usize::MAX];
    members.push(MixedSlotMember::HostGather(BridgeGatherSpec {
        pairs: &[],
        coefficients: &[],
        outputs: &[],
        exit_shares: &ranges,
    }));
    assert!(matches!(
        resident.stage_slots_mixed(&session, layout, &members, expected_shares),
        Err(BigintScheduleError::Schedule(_))
    ));
    members.truncate(gathers.len());
    assert!(matches!(
        resident.stage_slots(&session, layout, gathers.len(), 1_000_000),
        Err(BigintScheduleError::Shape(_))
    ));
    let after = DeviceTelemetry::local();
    assert_eq!(after.launches, before.launches);
    assert_eq!(after.h2d_bytes, before.h2d_bytes);
    assert_eq!(after.d2h_bytes, before.d2h_bytes);
    assert!(matches!(
        resident.stage_slots(&session, layout, gathers.len(), expected_shares),
        Err(BigintScheduleError::DeviceFault)
    ));
    assert!(matches!(
        session.resident_slot_tables(id.proof, checked.families(), &members, expected_shares),
        Err(BinaryJoltProverError::Device(error))
            if matches!(error.downcast_ref(), Some(BigintScheduleError::DeviceFault))
    ));
    assert_eq!(DeviceTelemetry::local().launches, before.launches);
    assert!(session.take_resident_slots_prefix(id.proof).is_none());
}
