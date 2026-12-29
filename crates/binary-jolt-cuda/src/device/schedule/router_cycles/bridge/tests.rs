use super::*;
use crate::device::schedule::router_cycles::hosted::HostedCyclesLayout;
use crate::device::schedule::router_cycles::{HostedCyclesCapacity, HostedCyclesProgram};
use crate::device::schedule::router_slots::{validate_resident_gather_fields, ResidentGatherPlan};
use binary_jolt_arith::straddle::Family;
use binary_jolt_arith::{BytecodeRow, Configuration, Layout, Variant};
use binary_jolt_isa::{BigintFlavour, KeccakCall, PortCall};
use binary_jolt_kernels::router::cycle::CycleSupport;
use binary_jolt_prover::stages::hosted::device::LinkGroup;
use binary_jolt_verifier::bitz::bridge::claims::{SourceGather, SourceId};
use binary_jolt_verifier::bitz::bridge::weights::OmegaTensor;
use binary_jolt_verifier::claims::router_cycle::ports::{
    ClassLink, ClassLinkDraw, FlagLink, FlagLinkDraw,
};
use binary_jolt_verifier::proof::LinkPresence;
use binary_jolt_verifier::stages::router::cycles::ports::{IncOwner, PortLinks};
use binary_jolt_verifier::stages::router::cycles::straddle::LinkDraws;
use jolt_field::{One, Zero};

fn make_gather(source: SourceId, term_count: usize, seed: u128) -> SourceGather {
    let mut omega = Omega::default();
    for i in 0..term_count {
        let word = [
            F128::from_raw(seed + (i as u128) * 7 + 1),
            F128::from_raw(seed + (i as u128) * 11 + 2),
            F128::from_raw(seed + (i as u128) * 13 + 3),
            F128::from_raw(seed + (i as u128) * 17 + 4),
            F128::from_raw(seed + (i as u128) * 19 + 5),
            F128::from_raw(seed + (i as u128) * 23 + 6),
        ];
        let point = vec![
            F128::from_raw(seed + i as u128 + 31),
            F128::from_raw(seed + i as u128 + 37),
        ];
        let start = (i % 4) * 4;
        let tensor = OmegaTensor::word_window(start, point, &word)
            .expect("word window")
            .scaled(F128::from_raw((i as u128) + 3));
        omega.add_scaled(F128::one(), &Omega::tensors(vec![tensor]).expect("tensor"));
    }
    SourceGather {
        source,
        value: F128::zero(),
        omega,
    }
}

// keep: (c) uncapped mapped gathers (E=120, D=152), compact 64/65 cap, lease alignment, and zero-alpha projection parity
#[test]
fn mapped_gathers_uncapped_and_zero_alpha_projection() {
    let g64 = make_gather(SourceId::Rs2Value, 64, 1);
    let g65 = make_gather(SourceId::Rs2Value, 65, 2);
    assert!(check_compact_term_limit(&g64.omega).is_ok());
    assert!(matches!(
        check_compact_term_limit(&g65.omega),
        Err(BridgeError::CompactTermLimit { terms: 65 })
    ));

    let g_e = make_gather(SourceId::Rs2Value, 120, 100);
    let g_d = make_gather(SourceId::Rs1Value, 152, 500);
    let g_e_eq = SourceGather {
        source: SourceId::Rs2Value,
        ..g_d.clone()
    };
    let alphas = [F128::zero(), F128::from_raw(0x1337), F128::from_raw(0x1337)];
    let dir = MappedGatherDirectory::compile(&[g_e.clone(), g_d.clone(), g_e_eq.clone()], &alphas)
        .expect("uncapped directory compiles 120 + 152 + 152 terms");
    assert_eq!(dir.gather_starts, vec![0, 120, 272, 424]);
    assert_eq!(dir.sources, vec![SourceId::Rs2Value, SourceId::Rs1Value]);
    assert_eq!(dir.gather_sources, vec![0, 1, 0]);
    assert!(dir.check_lease_placement(REGISTRATION_LEASE_START).is_ok());
    assert!(matches!(
        dir.check_lease_placement(REGISTRATION_LEASE_START + 16),
        Err(BridgeError::Unaligned { .. })
    ));
    assert!(matches!(
        dir.check_lease_placement(REGISTRATION_LEASE_END),
        Err(BridgeError::LeaseOverflow { .. })
    ));
    let mut bad_table = dir.clone();
    bad_table.terms[0].table_offset = bad_table.tables.len() as u64;
    assert!(bad_table.validate_buffers().is_err());
    let mut bad_src = dir.clone();
    bad_src.gather_sources[0] = bad_src.sources.len() as u32;
    assert!(bad_src.validate_buffers().is_err());
}

// keep: (c) sparse-to-dense switch and compact weighted role bit packing bounds
#[test]
fn sparse_gap_and_compact_weighted_packing_parity() {
    assert!(!SparseSwitchPolicy::should_switch(4, 100, 100, 1000, 500));
    assert!(!SparseSwitchPolicy::should_switch(5, 49, 100, 1000, 500));
    assert!(!SparseSwitchPolicy::should_switch(5, 50, 100, 500, 500));
    assert!(SparseSwitchPolicy::should_switch(5, 50, 100, 501, 500));

    let codes = [64_u8, 8, 7, 6, 5, 16, 1, 1];
    let packed = WeightedPacking::pack(codes, true).expect("valid pack");
    assert_eq!(WeightedPacking::unpack(packed).unwrap(), (codes, true));
    assert!(matches!(
        WeightedPacking::unpack(packed | (1 << RESERVED_BIT)),
        Err(BridgeError::ReservedBitSet)
    ));
    assert!(matches!(
        WeightedPacking::pack([65, 0, 0, 0, 0, 0, 0, 0], false),
        Err(BridgeError::RoleCode { role: 0, code: 65 })
    ));
    let perm = [3, 0, 5, 1, 7, 2, 6, 4];
    let inv = WeightedPacking::invert_roles(perm).expect("bijection");
    for i in 0..FACTORS {
        assert_eq!(inv[perm[i]], i);
    }
    assert!(WeightedPacking::invert_roles([0, 0, 2, 3, 4, 5, 6, 7]).is_err());
}

// keep: (a) L2-1 owner-set pricing and quadratic straddle/port link compilation
#[test]
fn l2_pricing_handoff_and_quadratic_link_programs() {
    // 25694235/6 & /7: MUL, MULHU, DIVU have w=8,8,9 at R=11 -> 3*(8+8+4)=60 original rows.
    let rows_6 = 3
        * (PrefixOwnerPlan::nonshared_rectangle_rows(1000, 11, 8, 11)
            + PrefixOwnerPlan::nonshared_rectangle_rows(1000, 11, 8, 11)
            + PrefixOwnerPlan::nonshared_rectangle_rows(1000, 11, 9, 11));
    assert_eq!(rows_6, 60);
    assert_eq!(PrefixOwnerPlan::shared_dyadic_rows(50, 11, 8), 8 + (50 % 8));
    assert!(PrefixOwnerPlan::check_capacity(578, 30_688_082).is_ok());
    assert!(PrefixOwnerPlan::check_capacity(PREFIX_CATALOGUE_PAIRS_BOUND + 1, 0).is_err());

    let layout = Layout::new_with_configuration(4, 12, 0x1000, Configuration::ALL_ON)
        .expect("zicclsm layout");
    let bytecode = vec![
        BytecodeRow {
            variant: Some(Variant::LD),
            ..BytecodeRow::default()
        },
        BytecodeRow {
            variant: Some(Variant::SD),
            ..BytecodeRow::default()
        },
        BytecodeRow {
            variant: Some(Variant::ADVICE),
            imm: PortCall::Keccak(KeccakCall::Sha3_256_64).advice_code() as u64,
            ..BytecodeRow::default()
        },
    ];
    let r_bit = [F128::from_raw(3); 6];
    let straddle_draw = LinkDraws {
        alpha: [F128::from_raw(5), F128::from_raw(7)],
        u: vec![F128::from_raw(13), F128::from_raw(17)],
    };
    let cap_s = HostedCyclesCapacity::straddle(
        6,
        bytecode.len(),
        4,
        Family::StraddleLoad,
        true,
        layout.ram_ra().len(),
    )
    .expect("straddle capacity");
    let prog_s = HostedCyclesProgram::straddle(
        6,
        (&layout, &bytecode),
        &r_bit,
        (Family::StraddleLoad, &straddle_draw, true),
        &[1, 5, 9],
    )
    .expect("straddle program");
    assert_eq!(cap_s.wire_fields, 3);
    assert_eq!(prog_s.wire_fields(), cap_s.wire_fields);
    let cap_store = HostedCyclesCapacity::straddle(
        6,
        bytecode.len(),
        4,
        Family::StraddleStore,
        true,
        layout.ram_ra().len(),
    )
    .expect("straddle store capacity");
    assert_eq!(cap_store.wire_fields, 3);
    let prefix_member = ResidentPrefixMember::new(4, vec![0..2, 2..4], 1024).unwrap();
    let providers: [&dyn ResidentPrefixProvider; 1] = [&prefix_member];
    let plan = ResidentGatherPlan::from_providers(&providers).expect("resident gather plan");
    assert_eq!(plan.total_pairs(), 4);
    assert!(ResidentPrefixMember::new(2, std::iter::once(0..3).collect(), 0).is_err());
    let mut raw_gather = [F128::zero(); 7];
    raw_gather[0] = F128::from_raw(1_u128 << 64);
    assert!(validate_resident_gather_fields(&raw_gather, 1, 1, 0, 1).is_ok());
    raw_gather[2] = F128::from_raw(1);
    assert!(validate_resident_gather_fields(&raw_gather, 1, 1, 0, 1).is_err());
    raw_gather[2] = F128::zero();
    raw_gather[0] = F128::from_raw(2_u128 << 64);
    assert!(validate_resident_gather_fields(&raw_gather, 1, 1, 0, 1).is_err());
    // 2 members, 1 pair each: pair 1 in member 1's range [1, 2) tagged with member 0 must fail.
    let mut two_member = [F128::zero(); 2 + 2 * 6];
    two_member[0] = F128::from_raw(1_u128 << 64);
    two_member[1] = F128::from_raw(1 | (2_u128 << 64));
    two_member[2 + 1] = F128::from_raw(0);
    two_member[2 + 6 + 1] = F128::from_raw(1);
    assert!(validate_resident_gather_fields(&two_member, 2, 1, 0, 2).is_ok());
    two_member[2 + 6 + 1] = F128::from_raw(0);
    assert!(validate_resident_gather_fields(&two_member, 2, 1, 0, 2).is_err());
    // Non-increasing cycle pointers must fail closed.
    assert!(HostedCyclesProgram::straddle(
        6,
        (&layout, &bytecode),
        &r_bit,
        (Family::StraddleLoad, &straddle_draw, true),
        &[5, 5],
    )
    .is_err());

    let flag = FlagLink::new(
        256,
        &[
            PortCall::Keccak(KeccakCall::Sha3_256_64),
            PortCall::Keccak(KeccakCall::Keccak256_64),
        ],
        2,
    )
    .expect("flag link");
    let flag_draw = FlagLinkDraw {
        ports: vec![F128::from_raw(3); flag.ports.len()],
        keep: F128::from_raw(5),
        lane: F128::from_raw(7),
        code: F128::from_raw(11),
        r_link: vec![F128::from_raw(13), F128::from_raw(17)],
    };
    let cap_f = HostedCyclesCapacity::port_flag(6, bytecode.len(), 4, &flag).unwrap();
    let prog_f =
        HostedCyclesProgram::port_flag(6, &bytecode, &r_bit, &flag, &flag_draw, &[(2, 0), (8, 1)])
            .expect("flag program");
    assert_eq!(prog_f.wire_fields(), cap_f.wire_fields);
    // Multi-flavour attached `LinkGroup` (>= 8 raw terms) must group by distinct source
    // and be accepted by a `HostedCyclesLayout` sized with `HostedCyclesCapacity::port_flag`.
    let flag_terms = flag
        .terms(&flag_draw, &[F128::from_raw(0x10), F128::from_raw(0x20)])
        .expect("flag terms");
    assert!(flag_terms.len() >= 8);
    let flag_group = LinkGroup {
        weights: vec![
            CycleSupport::from_entries(vec![(2, F128::from_raw(3))]).expect("w0"),
            CycleSupport::from_entries(vec![(8, F128::from_raw(5))]).expect("w1"),
            CycleSupport::from_entries(vec![(2, F128::one()), (8, F128::one())]).expect("count_p"),
        ],
        terms: flag_terms,
        outputs: flag.output_slots(),
        straddle: None,
    };
    let prog_group =
        HostedCyclesProgram::from_link_group(6, (&layout, &bytecode), &r_bit, &flag_group, None)
            .expect("grouped flag link");
    let mut shape = Shape::new(6, 1, Vec::new());
    let arena_f = HostedCyclesLayout::declare(
        &mut shape,
        6,
        ROUTER_CYCLES..=ROUTER_CYCLES,
        cap_f,
        bytecode.len(),
    )
    .expect("flag arena");
    assert!(arena_f.accepts(&prog_group));
    assert_eq!(prog_group.wire_fields(), cap_f.wire_fields);
    assert!(
        HostedCyclesProgram::port_flag(6, &bytecode, &r_bit, &flag, &flag_draw, &[(2, 2)]).is_err()
    );

    let class =
        ClassLink::new(BigintFlavour::from_index(0).expect("flavour"), 2).expect("class link");
    let class_draw = ClassLinkDraw {
        registers: vec![F128::from_raw(19); class.registers.len()],
        inc: F128::from_raw(23),
        r_link: vec![F128::from_raw(29), F128::from_raw(31)],
    };
    let prog_c =
        HostedCyclesProgram::port_class(6, &bytecode, &r_bit, &class, &class_draw, &[3, 10])
            .expect("class program");
    assert_eq!(prog_c.wire_fields(), class.output_slots().len());

    let links = PortLinks {
        flags: vec![flag],
        classes: vec![class],
    };
    assert_eq!(
        links.inc_owner(LinkPresence::default()),
        Some(IncOwner::Flag)
    );
    assert_eq!(
        links.inc_owner(LinkPresence::of_exponents(Configuration::ALL_ON, &[1; 16])),
        Some(IncOwner::Existing)
    );
}

// keep: (e) aliased projection outputs are rejected.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: native CUDA runner"]
fn aliased_projection_and_oob_factor_offsets_are_rejected() {
    use crate::CudaBackend;
    let mut shape = Shape::new(6, 1, Vec::new());
    let live = ROUTER_CYCLES..=ROUTER_CYCLES;
    let eq_id = shape.table::<F128>(64, live.clone()).unwrap();
    let rec_id = shape.table::<u32>(4, live.clone()).unwrap();
    let starts_id = shape.table::<u64>(2, live.clone()).unwrap();
    let sources_id = shape.table::<u32>(1, live.clone()).unwrap();
    let terms_id = shape.table::<MappedTerm>(4, live.clone()).unwrap();
    let tables_id = shape.table::<F128>(512, live.clone()).unwrap();
    let points_id = shape.table::<F128>(16, live.clone()).unwrap();
    let alphas_id = shape.table::<F128>(1, live.clone()).unwrap();
    let out_id = shape.table::<F128>(4, live).unwrap();
    let backend = CudaBackend::new(0, &shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let ctx = session.context();
    let dir =
        MappedGatherDirectory::compile(&[make_gather(SourceId::Rs2Value, 4, 17)], &[F128::one()])
            .unwrap();
    let starts = DeviceTable::from_host(ctx, starts_id, &dir.gather_starts).unwrap();
    let sources = DeviceTable::from_host(ctx, sources_id, &dir.gather_sources).unwrap();
    let terms = DeviceTable::from_host(ctx, terms_id, &dir.terms).unwrap();
    let tables = DeviceTable::from_host(ctx, tables_id, &dir.tables).unwrap();
    let points = DeviceTable::from_host(ctx, points_id, &dir.points).unwrap();
    let alphas = DeviceTable::from_host(ctx, alphas_id, &dir.alphas).unwrap();
    let eq = DeviceTable::from_host(ctx, eq_id, &[F128::one(); 64]).unwrap();
    let rec = DeviceTable::from_host(ctx, rec_id, &[0_u32; 4]).unwrap();
    let out = ctx.reserve(out_id, 4).unwrap();
    let dev = BridgeProjectTables {
        gather_starts: &starts,
        gather_sources: &sources,
        terms: &terms,
        tables: &tables,
        points: &points,
        eq_bit: &eq,
        alphas: &alphas,
        record_cycles: &rec,
        unscaled_out: &out,
        combined_out: &out,
    };
    assert!(matches!(
        dir.launch_project_device(ctx, &dev, 4, 4),
        Err(BridgeError::InvalidBuffer(_))
    ));
}
