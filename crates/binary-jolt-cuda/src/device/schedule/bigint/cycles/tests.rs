#![expect(clippy::expect_used, reason = "fixture failures fail the test")]

use super::*;
use binary_jolt_arith::family::capacity::{RecordEntries, RecordEntry, RecordType};
use binary_jolt_arith::{Addon, Configuration, TraceExponent};
use binary_jolt_isa::BigintFlavour;
use binary_jolt_prover::state::ProofScope;
use binary_jolt_prover::test_programs::{program_fixture_under, Program};
use binary_jolt_verifier::bitz::bigint::{BigintClassPlacement, BigintHeader};
use binary_jolt_verifier::bitz::piop::BIGINT_CLASSES;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::HashSuite;

use crate::device::schedule::ram::ports::FamilyHistory;
use crate::device::Device;

fn test_context(shape: &Shape) -> ProofContext {
    Device::new(0, shape).expect("device").begin().expect("ctx")
}

fn f(raw: u128) -> F128 {
    F128::from_raw(raw)
}

fn mix(seed: u64) -> F128 {
    let a = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ seed;
    let b = (!seed).wrapping_mul(0xBF58_476D_1CE4_E5B9).rotate_left(17) ^ !seed;
    F128::from_raw((u128::from(a) << 64) | u128::from(b))
}

fn test_identity(log_t: u32, address_bits: u32) -> HistoryIdentity {
    HistoryIdentity {
        proof: ProofScope::fixture().expect("scope"),
        cut: 1,
        generation: 1,
        statement: [0x01; 32],
        program: [0x11; 32],
        descriptor: [0x22; 32],
        suite: HashSuite::Sha3_256,
        incoming: [0; 32],
        lowest_address: 0x8000_0000,
        address_bits,
        log_t,
    }
}

struct ClassFixture {
    flavour_idx: u8,
    capacity: u64,
    cycles: Vec<u32>,
}

impl ClassFixture {
    fn occupied(flavour_idx: u8, cycles: Vec<u32>) -> Self {
        let cap = (cycles.len() as u64).max(1);
        Self {
            flavour_idx,
            capacity: cap,
            cycles,
        }
    }
}

struct TraceFixture {
    row_count: usize,
    words: [Vec<u64>; 4],
    indices: Vec<u32>,
}

impl TraceFixture {
    fn new(log_t: usize, seed: u64) -> Self {
        let cycles = 1usize << log_t;
        let row_count = 13usize;

        let mut words: [Vec<u64>; 4] = std::array::from_fn(|_| vec![0u64; cycles]);
        let mut indices = vec![0u32; cycles];
        for c in 0..cycles {
            for (w_idx, col) in words.iter_mut().enumerate() {
                let raw = ((c as u64 + 1).wrapping_mul(0x1000_0001_0001_0003 + w_idx as u64 * 97)
                    ^ (seed.wrapping_mul(17)))
                .rotate_left((w_idx * 11 + c) as u32 & 63);
                col[c] = raw;
            }
            indices[c] = ((c + (seed as usize)) % row_count) as u32;
        }
        Self {
            row_count,
            words,
            indices,
        }
    }
}

fn placed_classes_for(log_t: usize, classes: &[ClassFixture]) -> Vec<BigintClassPlacement> {
    let config = Configuration::RV64I.with(Addon::Xbigint);
    let total_cap: u64 = classes.iter().map(|c| c.capacity).sum();
    let cap_log = total_cap.max(1).next_power_of_two().trailing_zeros() as u8;
    let fixture_log_t = (log_t as u8).max(6).max(cap_log);
    let (statement, pp, witness) =
        program_fixture_under(Program::CountingLoop, 6, ProgramMode::Committed, config);
    let mut counts = [0u64; BIGINT_CLASSES];
    for c in classes {
        counts[usize::from(c.flavour_idx)] = c.capacity;
    }
    let header = BigintHeader {
        counts,
        integer_counts: Default::default(),
    };
    let entries: Vec<RecordEntry> = classes
        .iter()
        .map(|c| {
            let fl = BigintFlavour::from_index(c.flavour_idx).expect("flavour");
            RecordEntry::new(
                RecordType::Bigint(fl),
                c.capacity as u32,
                Some(c.cycles.len() as u32),
            )
            .expect("record entry")
        })
        .collect();
    let checked = CheckedInputs::of_statement(
        pp.verifier(),
        &statement,
        TraceExponent::try_from(u64::from(fixture_log_t)).expect("exp"),
        witness.layout().log_K_ram() as u8,
        witness.final_pc(),
    )
    .expect("checked")
    .with_key_bigint_counts(header)
    .expect("with key bigint counts")
    .with_record_entries(RecordEntries::new(entries).expect("entries"))
    .expect("with record entries");
    checked
        .families()
        .bigint_placement()
        .expect("placement")
        .ported()
        .cloned()
        .collect()
}

fn run_fault_latch_cases() {
    let run_case = |bad_headers: &[u32],
                    oob_row: Option<u32>|
     -> Result<Vec<F128>, ScheduleError> {
        let log_t = 5usize;
        let cycles = 1usize << log_t;
        let id = test_identity(log_t as u32, 12);
        let trace = TraceFixture::new(log_t, 999);
        let cf = ClassFixture::occupied(1, vec![2, 5]);
        let placed = placed_classes_for(log_t, &[cf]);
        let pc = &placed[0];
        let tiles = pc.ports().expect("ports");
        let rec_log = tiles.capacity_log() as usize;

        let mut shape = Shape::new(log_t as u32, 1, Vec::new());
        let layout =
            BigintCyclesLayout::declare(&mut shape, log_t, &[(rec_log, true)], 0).expect("declare");
        let id_w = shape.table::<u64>(cycles, 0..=0).expect("w");
        let id_idx = shape.table::<u32>(cycles, 0..=0).expect("idx");
        let img_len = 8 * 256 + 1 + trace.row_count * 5;
        let id_img = shape.table::<F128>(img_len, 0..=0).expect("img");
        let id_h = shape.table::<u32>(8, 0..=0).expect("h");
        let id_o = shape
            .table::<u64>(2 * tiles.bases().len() * tiles.words(), 0..=0)
            .expect("o");
        let id_d = shape.table::<u64>(2 * tiles.words(), 0..=0).expect("d");
        let id_f = shape.table::<u32>(2, 0..=0).expect("f");
        let id_draws = shape.table::<F128>(2 + log_t, 0..=0).expect("draws");
        let id_out = shape.table::<F128>(6, 0..=0).expect("out");
        let ctx = test_context(&shape);

        let w = DeviceTable::from_host(&ctx, id_w, &trace.words[0]).expect("w");
        let mut indices = trace.indices.clone();
        if let Some(row) = oob_row {
            indices[2] = row;
            indices[3] = row;
        }
        let idx_dev = DeviceTable::from_host(&ctx, id_idx, &indices).expect("idx");
        let mut img_host = vec![F128::zero(); img_len];
        for r in 0..trace.row_count {
            let base = 8 * 256 + 1 + r * 5;
            img_host[base] = mix(300 + r as u64);
            img_host[base + 4] = pack_u64(0, 2);
        }
        let img_dev = DeviceTable::from_host(&ctx, id_img, &img_host).expect("img");
        let h_dev = DeviceTable::from_host(&ctx, id_h, bad_headers).expect("h");
        let o_dev = ctx
            .reserve(id_o, 2 * tiles.bases().len() * tiles.words())
            .expect("o");
        let d_dev = ctx.reserve(id_d, 2 * tiles.words()).expect("d");
        let f_dev = DeviceTable::from_host(&ctx, id_f, &[0u32, 0]).expect("f");
        let view = ResidentBigintPortView::from_history(
            id,
            1,
            pc,
            FamilyHistory::Bigint {
                headers: h_dev,
                old: o_dev,
                deltas: d_dev,
            },
            f_dev,
        )
        .expect("view");
        let family_id = view.family_id();
        let spec = StagedClassSpec {
            view,
            family_id,
            tau: vec![f(3); rec_log],
            s_adv: f(5),
            s_imm: f(7),
            link: Some(StagedClassLinkSpec {
                r_link: vec![f(11); rec_log],
                alpha_inc: f(13),
                reg_alphas: vec![f(17), f(19)],
                reg_mask: 3,
                wire_fields: 4,
            }),
        };
        let admitted = [
            (
                ResidentCycleKind::PortLink {
                    family_id,
                    rounds: log_t,
                    output_slots: 4,
                },
                4,
            ),
            (
                ResidentCycleKind::BigintCycle {
                    log_t,
                    ported_classes: 1,
                    sends_scalar_cells: false,
                },
                4,
            ),
        ];
        let (group, roles) =
            BigintCyclesGroup::stage_group(&ctx, &layout, &[spec], f(29), f(31), true, &admitted)
                .expect("stage");
        group.bind_draw(roles[0], 0).expect("bind link");
        group.bind_draw(roles[1], 1).expect("bind cyc");
        let draws_dev =
            DeviceTable::from_host(&ctx, id_draws, &vec![f(23); 2 + log_t]).expect("draws");
        let out_dev = DeviceTable::from_host(&ctx, id_out, &[F128::zero(); 6]).expect("out");
        let mut words_addrs = [0u64; 8];
        for i in [0, 1, 2, 5] {
            words_addrs[i] = w.device().addr() as u64;
        }
        let resident = RouterCyclesResident {
            words: words_addrs,
            index: idx_dev.device().addr() as u64,
            rows: 0,
            image: img_dev.device().addr() as u64,
            image_bytes: 0,
            image_endpoints: (8 * 256) as u64,
            row_count: trace.row_count as u64,
            endpoint: 0,
            cycles,
            prefix: 8,
            word_count: 6,
            sheets: 0,
            crossings: [0; 2],
            history_fault: 0,
        };
        let mut round_tables = vec![
            group.banks[0].clone(),
            group.banks[1].clone(),
            group.split_eq.clone(),
            group.partials.clone(),
            group.config.clone(),
            group.fault_ordered.clone(),
            w.ordered_fields(),
            idx_dev.ordered_fields(),
            img_dev.clone(),
            draws_dev.clone(),
            out_dev.clone(),
        ];
        round_tables.extend(group.header_tables.iter().cloned());
        dispatch_kernel(
            &ctx,
            "bjg_bigint_cycles_round",
            round_tables.iter(),
            |stream| {
                group
                    .enqueue_group_round_with(
                        out_dev.device_mut(),
                        stream,
                        |table| Ok(table.device().addr() as u64),
                        |slot| {
                            Ok(draws_dev
                                .device()
                                .wrapping_byte_add(slot * size_of::<F128>())
                                .addr() as u64)
                        },
                        resident,
                        0,
                        2,
                    )
                    .expect("round 0")
            },
        )
        .expect("dispatch round 0");
        group.check_fault()?;
        assert_eq!(group.fault.to_host().expect("fault")[0], 0);
        Ok(out_dev.to_host().expect("read out"))
    };

    let run_z_link_case = |bad_headers: &[u32]| -> Result<F128, BigintScheduleError> {
        let log_t = 5usize;
        let id = test_identity(log_t as u32, 12);
        let cf = ClassFixture::occupied(1, vec![2, 5]);
        let placed = placed_classes_for(log_t, &[cf]);
        let pc = &placed[0];
        let tiles = pc.ports().expect("ports");
        let rec_log = tiles.capacity_log() as usize;

        let mut shape = Shape::new(log_t as u32, 1, Vec::new());
        let id_h = shape.table::<u32>(8, 0..=0).expect("h");
        let id_o = shape
            .table::<u64>(2 * tiles.bases().len() * tiles.words(), 0..=0)
            .expect("o");
        let id_d = shape.table::<u64>(2 * tiles.words(), 0..=0).expect("d");
        let id_f = shape.table::<u32>(2, 0..=0).expect("f");
        let id_rbit = shape.table::<F128>(6, 0..=0).expect("rbit");
        let id_rlink = shape.table::<F128>(rec_log.max(1), 0..=0).expect("rlink");
        let id_ralpha = shape.table::<F128>(2, 0..=0).expect("ralpha");
        let id_zeq = shape
            .table::<F128>(split_eq_fields(rec_log), 0..=0)
            .expect("zeq");
        let id_zpart = shape.table::<F128>(MAX_ROUND_BLOCKS, 0..=0).expect("zpart");
        let id_zout = shape.table::<F128>(1, 0..=0).expect("zout");
        let ctx = test_context(&shape);

        let h_dev = DeviceTable::from_host(&ctx, id_h, bad_headers).expect("h");
        let o_dev = ctx
            .reserve(id_o, 2 * tiles.bases().len() * tiles.words())
            .expect("o");
        let d_dev = ctx.reserve(id_d, 2 * tiles.words()).expect("d");
        let f_dev = DeviceTable::from_host(&ctx, id_f, &[0u32, 0]).expect("f");
        let view = ResidentBigintPortView::from_history(
            id,
            1,
            pc,
            FamilyHistory::Bigint {
                headers: h_dev,
                old: o_dev,
                deltas: d_dev,
            },
            f_dev.clone(),
        )
        .expect("view");
        let rbit = DeviceTable::from_host(&ctx, id_rbit, &[f(3); 6]).expect("rbit");
        let rlink = DeviceTable::from_host(&ctx, id_rlink, &vec![f(5); rec_log]).expect("rlink");
        let ralpha = DeviceTable::from_host(&ctx, id_ralpha, &[f(7), f(11)]).expect("ralpha");
        let mut foreign_id = id;
        foreign_id.generation = 99;
        assert!(matches!(
            eval_class_link_target(
                &ctx,
                foreign_id,
                1,
                &view,
                &rbit,
                Some(&rlink),
                &ralpha,
                id_zeq,
                id_zpart,
                id_zout,
            ),
            Err(BigintScheduleError::GenerationMismatch)
        ));
        assert!(matches!(
            eval_class_link_target(
                &ctx,
                id,
                2,
                &view,
                &rbit,
                Some(&rlink),
                &ralpha,
                id_zeq,
                id_zpart,
                id_zout,
            ),
            Err(BigintScheduleError::GenerationMismatch)
        ));
        assert_eq!(f_dev.to_host().expect("fault")[0], 0);
        let res = eval_class_link_target(
            &ctx,
            id,
            1,
            &view,
            &rbit,
            Some(&rlink),
            &ralpha,
            id_zeq,
            id_zpart,
            id_zout,
        );
        if res.is_ok() {
            assert_eq!(f_dev.to_host().expect("fault")[0], 0);
        } else {
            assert_ne!(f_dev.to_host().expect("fault")[0], 0);
        }
        res
    };

    let fl1 = 1u32 << 26;
    let valid = [2 | fl1, 8, 16, 0, 5 | fl1, 24, 32, 0];
    let oob_cycle = [2 | fl1, 8, 16, 0, 32 | fl1, 24, 32, 0];
    let eq_cycle = [5 | fl1, 8, 16, 0, 5 | fl1, 24, 32, 0];
    let desc_cycle = [6 | fl1, 8, 16, 0, 5 | fl1, 24, 32, 0];
    let wrong_flavour = [2, 8, 16, 0, 5 | fl1, 24, 32, 0];
    let oob_base = [2 | fl1, 4094, 16, 0, 5 | fl1, 24, 32, 0];

    // Control: valid headers & valid row pass with clear fault latch.
    let control = run_case(&valid, None).expect("control");
    assert!(run_z_link_case(&valid).is_ok());

    // Bad headers set the device fault latch and surface the typed error.
    for bad in [
        &oob_cycle,
        &eq_cycle,
        &desc_cycle,
        &wrong_flavour,
        &oob_base,
    ] {
        assert!(matches!(
            run_case(bad, None),
            Err(ScheduleError::Op {
                op_index: 0,
                kind: Failure::TableShape
            })
        ));
    }
    for bad in [&oob_cycle, &wrong_flavour, &oob_base] {
        assert!(matches!(
            run_z_link_case(bad),
            Err(BigintScheduleError::DeviceFault)
        ));
    }

    // Out-of-range bytecode row index (`row == row_count` and `u32::MAX`) preserves native
    // `router_cycles.cu` bounds check: clamps Advice and Imm to zero without faulting or OOB read.
    let oob_eq = run_case(&valid, Some(13)).expect("oob eq");
    let oob_max = run_case(&valid, Some(u32::MAX)).expect("oob max");
    assert_eq!(oob_eq, oob_max);
    assert_ne!(oob_eq, control);
}

mod device {
    use super::*;

    // keep: (e) CUDA fault latch rejects bad headers and foreign identities/invocations with typed errors, clamps OOB bytecode rows to zero without faulting, and stays clear on clean runs
    #[test]
    #[ignore = "device suite: requires CUDA GPU"]
    fn device_fault_latch_rejects_bad_headers_and_oob_row_clamps_to_zero() {
        run_fault_latch_cases();
    }
}
