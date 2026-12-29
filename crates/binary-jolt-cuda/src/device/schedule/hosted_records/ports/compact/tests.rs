use std::ptr::null;

use jolt_field::{One, Zero, F128};

use super::{
    compact_partials_fields, launch_compact_port_family_round, launch_compact_port_sender_endpoint,
    CompactBankLayout, CompactColDesc, CompactEndpointField, CompactFactorClass,
    CompactFamilyRoundArgs, CompactMemberProg, CompactOp, CompactOpcode, CompactSenderEndpointArgs,
    PortHeaderKind, PortSourceDesc, COMPACT_NONE, COMPACT_PORT_STRIDE,
    COMPACT_STATE_EQ_LANE_OFFSET, COMPACT_STATE_SPLIT_EQ_OFFSET, COMPACT_STATE_TILE_B_OFFSET,
    COMPACT_STATE_TILE_META_OFFSET,
};
use crate::device::{Device, DeviceTable, GpuError, Shape};

fn f(seed: u64) -> F128 {
    let lo = seed
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(0xbf58_476d_1ce4_e5b9);
    let hi = (seed ^ 0x517c_c1b7_2722_0a95)
        .wrapping_mul(0x94d0_49bb_1331_11eb)
        .wrapping_add(1);
    F128::from_raw(u128::from(lo) | (u128::from(hi) << 64))
}

fn init_fold_state(live: u32, num_split_eq: usize) -> Vec<F128> {
    let mut state = vec![F128::zero(); COMPACT_STATE_SPLIT_EQ_OFFSET as usize + num_split_eq];
    state[COMPACT_STATE_EQ_LANE_OFFSET as usize] = F128::one();
    state[COMPACT_STATE_TILE_B_OFFSET as usize] = if live > 0 { F128::one() } else { F128::zero() };
    state[COMPACT_STATE_TILE_META_OFFSET as usize] = F128::from_raw(u128::from(live));
    for id in 0..num_split_eq {
        state[COMPACT_STATE_SPLIT_EQ_OFFSET as usize + id] = F128::one();
    }
    state
}

fn const_one_column() -> CompactColDesc {
    CompactColDesc {
        kind: CompactFactorClass::ConstOne as u32,
        lane_window: 0,
        bank_col: COMPACT_NONE,
        data_offset: COMPACT_NONE,
        aux1: 0,
        aux2: 0,
        aux3: 0,
        reserved: 0,
    }
}

// keep: (b) a bad field in warp one must reach the sender latch in warp zero.
#[test]
#[ignore = "requires a CUDA device"]
fn sender_rejects_bad_field_in_second_warp() -> Result<(), GpuError> {
    const FIELDS: usize = 33;
    let mut meta = const_one_column().to_words().to_vec();
    let fields_at = meta.len() as u32;
    let field = CompactEndpointField {
        col_idx: 0,
        const_offset: COMPACT_NONE,
    };
    meta.extend(field.to_words().repeat(FIELDS - 1));
    let last = meta.len();
    meta.extend(field.to_words());
    let state = init_fold_state(1, 0);
    let mut shape = Shape::new(16, 1, Vec::new());
    let meta_id = shape.table(meta.len(), 0..=0).expect("metadata");
    let state_id = shape.table(state.len(), 0..=0).expect("fold state");
    let out_id = shape.table(FIELDS, 0..=0).expect("sender output");
    let fault_id = shape.table(1, 0..=0).expect("fault latch");
    let ctx = Device::new(0, &shape)?.begin()?;
    let state = DeviceTable::from_host(&ctx, state_id, &state)?;
    for (last_col, latch, expected) in [(0, 0, F128::one()), (1, 1, F128::zero())] {
        meta[last] = last_col;
        let metadata = DeviceTable::from_host(&ctx, meta_id, &meta)?;
        let out = DeviceTable::from_host(&ctx, out_id, &[f(1); FIELDS])?;
        let fault = DeviceTable::from_host(&ctx, fault_id, &[0u32])?;
        let args = CompactSenderEndpointArgs {
            pub_tables: null(),
            meta: metadata.device(),
            fold_state: state.device(),
            final_bank: null(),
            out: out.device_mut(),
            fault: fault.device_mut().cast(),
            bank_witness_stride: 0,
            bank_pushed_base: 0,
            bank_pushed_stride: 0,
            lane_bits: 0,
            live: 1,
            cols_at: 0,
            num_cols: 1,
            fields_at,
            num_fields: FIELDS as u32,
        };
        let leases = [&metadata.lease, &state.lease, &out.lease, &fault.lease];
        ctx.launch_leases("compact sender", leases.into_iter(), |stream| {
            // SAFETY: all buffers stay leased through readback. ConstOne needs no bank or tables.
            unsafe { launch_compact_port_sender_endpoint(&args, stream) }
        })?;
        assert_eq!(fault.to_host()?, [latch]);
        assert_eq!(out.to_host()?, [expected; FIELDS]);
    }
    Ok(())
}

// keep: (e) an out-of-range header cycle latches the device fault across all round tiles and zeros the faulted block.
#[test]
#[ignore = "requires a CUDA device"]
fn compact_round_tiles_latch_header_fault() -> Result<(), GpuError> {
    const BANK_START: usize = 1 + 32 * 2;
    const KEYS: [(u8, u8); 6] = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)];
    const COLS: usize = KEYS.len();
    const M: usize = 5;
    const ROWS: usize = 1 << M;
    const LIVE: usize = ROWS - 1;
    let mut meta = const_one_column().to_words().repeat(123);
    for (col, &(ptr_kind, shift)) in KEYS.iter().enumerate() {
        let aux0 = u16::from(ptr_kind) | (u16::from(shift) << 8);
        let desc = CompactColDesc {
            kind: CompactFactorClass::DictPtr as u32,
            lane_window: CompactColDesc::pack_lane_window(0, 1, aux0),
            data_offset: 1,
            bank_col: col as u32,
            aux1: 31,
            ..const_one_column()
        };
        meta.extend(desc.to_words());
    }
    let op0 = meta.len() as u32;
    meta.extend(CompactOp::encode(CompactOpcode::LoadOne, 8, 0, 0, 0).to_words());
    let op1 = meta.len() as u32;
    meta.extend(CompactOp::encode(CompactOpcode::LoadCol, 8, 0, 0, 123).to_words());
    let op2 = meta.len() as u32;
    meta.extend(CompactOp::encode(CompactOpcode::LoadCol, 8, 0, 0, 124).to_words());
    meta.extend(CompactOp::encode(CompactOpcode::MulCol, 8, 8, 0, 125).to_words());
    let op3 = meta.len() as u32;
    meta.extend(CompactOp::encode(CompactOpcode::LoadCol, 8, 0, 0, 126).to_words());
    for i in [127, 128, 123] {
        meta.extend(CompactOp::encode(CompactOpcode::MulCol, 8, 8, 0, i).to_words());
    }
    let members_at = meta.len();
    let mut shape = Shape::new(16, 1, Vec::new());
    let md = shape.table(members_at + 5 * 4, 0..=0).expect("programs");
    let hd = shape.table(ROWS * 4, 0..=0).expect("headers");
    let sd = shape
        .table(BANK_START + 48 + 24, 0..=0)
        .expect("state and banks");
    let capacity = compact_partials_fields(5, 3);
    let pd = shape.table(capacity, 0..=0).expect("rows");
    let fd = shape.table(1, 0..=0).expect("fault");
    let ctx = Device::new(0, &shape)?.begin()?;
    let bank_a = CompactBankLayout::bank_a(M, ROWS, COLS, 0).expect("A");
    let bank_b = CompactBankLayout::bank_b(M, ROWS, COLS, 0).expect("B");
    let mut state: Vec<_> = (0..BANK_START as u64).map(f).collect();
    state[0] = f(71);
    state.resize(BANK_START + bank_a.fields + bank_b.fields, f(999));
    let data = DeviceTable::from_host(&ctx, sd, &state)?;
    for widths in [&[1, 2, 3, 4][..], &[1, 2, 3, 5], &[1, 2, 3, 4, 2]] {
        meta.truncate(members_at);
        for &width in widths {
            let (ops_at, num_ops): (u32, u32) = match width {
                1 => (op0, 1),
                2 => (op1, 1),
                3 => (op2, 2),
                4 => (op3, 3),
                _ => (op3, 4),
            };
            let prog = CompactMemberProg {
                ops_at,
                num_ops,
                result_slot: 8,
                width,
            };
            meta.extend(prog.to_words());
        }
        let metadata = DeviceTable::from_host(&ctx, md, &meta)?;
        let len = compact_partials_fields(widths.len(), 3);
        for bad in [false, true] {
            let mut headers = vec![0u32; 4 * ROWS];
            for g in 0..ROWS {
                let cycle = g as u32;
                headers[4 * g] = (2 << 26) | cycle;
                headers[4 * g + 1] = (cycle * 7 + 1) & 31;
                headers[4 * g + 2] = (cycle * 11 + 3) & 31;
            }
            if bad {
                headers[4 * 29] |= 32;
            }
            let records = DeviceTable::from_host(&ctx, hd, &headers)?;
            let out = DeviceTable::from_host(&ctx, pd, &vec![f(1); len])?;
            let latch = DeviceTable::from_host(&ctx, fd, &[0u32])?;
            let args = CompactFamilyRoundArgs {
                source: PortSourceDesc {
                    headers_or_keys: records.device(),
                    words: null(),
                    prefix: null(),
                    prefix_fields: 0,
                    header_kind: PortHeaderKind::Call4 as u32,
                    live: LIVE as u32,
                    capacity: ROWS as u32,
                    lane_bits: 1,
                    record_bits: M as u32,
                    log_t: 5,
                    address_bits: 6,
                    ports: 2,
                    flavour_base: 2,
                    flavour_count: 2,
                    prefix_slot: 0,
                    word_stride: 0,
                    word_offset: 0,
                    word_count: 0,
                    port_words: [4, 4, 0],
                    reserved: 0,
                },
                pub_tables: null(),
                meta: metadata.device(),
                fold_state: data.device(),
                active_bank: data
                    .device()
                    .cast::<F128>()
                    .wrapping_add(BANK_START + bank_a.fields)
                    .cast(),
                record_c0: data.device(),
                partials: out.device_mut(),
                fault: latch.device_mut().cast(),
                pairs: ROWS as u64,
                bank_witness_stride: bank_b.witness_stride as u64,
                bank_pushed_base: 0,
                bank_pushed_stride: 0,
                round: 0,
                cols_at: 0,
                num_cols: 129,
                members_at: members_at as u32,
                num_members: widths.len() as u32,
                max_width: *widths.iter().max().expect("members"),
                blocks: 3,
                word_lut_offset: COMPACT_NONE,
                max_slots: 0,
                max_active_cols: 0,
            };
            let leases = [
                &records.lease,
                &metadata.lease,
                &data.lease,
                &out.lease,
                &latch.lease,
            ];
            ctx.launch_leases("compact round", leases.into_iter(), |stream| {
                // SAFETY: all input and output pointers refer to leased device tables.
                unsafe { launch_compact_port_family_round(&args, stream) }
            })?;
            assert_eq!(latch.to_host()?, [u32::from(bad)]);
            if bad {
                let gpu = out.to_host()?;
                let blocks = gpu.as_chunks::<COMPACT_PORT_STRIDE>().0;
                for mi in 0..widths.len() {
                    assert!(blocks[3 * mi + 2].iter().all(Zero::is_zero));
                }
            }
        }
    }
    Ok(())
}
