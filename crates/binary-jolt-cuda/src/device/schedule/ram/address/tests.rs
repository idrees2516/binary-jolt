use std::error::Error;

use binary_jolt_transcript::schedule::{Op, ValueRange};

use super::*;
use crate::device::Device;

struct Leases<'a>(Vec<&'a DeviceTable<F128>>);

impl Slots<&DeviceTable<F128>> for Leases<'_> {
    fn index(&self) -> usize {
        7
    }

    fn op(&self) -> Op {
        Op::Squeeze {
            into: ValueRange { start: 0, len: 1 },
        }
    }

    fn draw(&self, _: usize) -> Result<*const c_void, Failure> {
        Err(Failure::UnsetValue)
    }

    fn input(&self, table: &DeviceTable<F128>) -> Result<*const c_void, Failure> {
        self.0
            .iter()
            .any(|input| ptr::eq(*input, table))
            .then(|| table.device())
            .ok_or(Failure::Sink)
    }

    fn destination(&self) -> (Handle, Handle) {
        (ptr::null_mut(), ptr::null_mut())
    }
}

// keep: (e) a flipped high bit or nonzero-lane cross-warp old word must fault before any address bind
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda"]
fn native_chronological_old_words_precede_any_address_bind() -> Result<(), Box<dyn Error>> {
    native_history::<18, 12>(&[(0, 1), (1, 2), (1024, 5), (1025, 9)])?;
    native_history::<13, 11>(&[(0, 1), (1, 2), (1024, 5), (1025, 9)])?;
    warp_conflict_nonzero_lane()
}

fn native_history<const LOG_T: usize, const BITS: usize>(
    seeds: &[(u64, u64)],
) -> Result<(), Box<dyn Error>> {
    const ZERO: F128 = F128::from_raw(0);
    const ONE: F128 = F128::from_raw(1);
    let t = 1 << LOG_T;
    let mut state: Vec<_> = seeds.iter().map(|&(_, word)| word).collect();
    let mut old = vec![0u64; t];
    let mut delta = vec![0u64; t];
    let mut indices = vec![0; t];
    let mut stores = vec![false; t];
    for j in 0..t {
        let lane = if j >= t - 1025 { 2 + j % 2 } else { j % 2 };
        indices[j] = seeds[lane].0;
        old[j] = state[lane];
        stores[j] = j.is_multiple_of(3) && j + 96 < t;
        if stores[j] && !j.is_multiple_of(11) {
            delta[j] = (j as u64).rotate_left(39);
        }
        state[lane] ^= delta[j];
    }
    let mut shape = Shape::new(LOG_T as u32, 1, Vec::new());
    let layout = AddressLayout::declare(&mut shape, LOG_T, BITS, 0..=0)?;
    let [trace_id, initial_id, ranges_id, gamma_id, lift_id, inc_id, fault_id, point_id] =
        [t / 2, seeds.len(), 1, 1, 64, t, 1, BITS].map(|len| shape.table(len, 0..=0));
    let [old_id, raw_id] = [t; 2].map(|len| shape.table(len, 0..=0));
    let [w0_id, w1_id, binc_id] = [t / 4; 3].map(|len| shape.table(len, 0..=0));
    let ctx = Device::new(0, &shape)?.begin()?;
    let old_table = DeviceTable::from_host(&ctx, old_id?, &old)?;
    let lifted: Vec<_> = delta
        .iter()
        .map(|&d| F128::from_raw(u128::from(d & 1)))
        .collect();
    let delta = DeviceTable::from_host(&ctx, raw_id?, &delta)?;
    let fault = DeviceTable::from_host(&ctx, fault_id?, &[ZERO])?;
    let w0 = ctx.reserve(w0_id?, t / 4)?;
    let w1 = ctx.reserve(w1_id?, t / 4)?;
    let binc = ctx.reserve(binc_id?, t / 4)?;
    let mut weights = [ZERO; 64];
    weights[0] = ONE;
    let tables = AddressTables {
        expanded: None,
        trace: &RamTrace::upload(&ctx, trace_id?, &indices, &stores, BITS, LOG_T)?,
        initial: &RamInitial::upload(&ctx, initial_id?, seeds, BITS)?,
        ranges: &RamRanges::upload(&ctx, ranges_id?, &[], BITS)?,
        gamma: &DeviceTable::from_host(&ctx, gamma_id?, &[ZERO])?,
        inc: &DeviceTable::from_host(&ctx, inc_id?, &lifted)?,
        lift: &DeviceTable::from_host(&ctx, lift_id?, &weights)?,
        ports: None,
        compact_weights: None,
        phase_scratch: [&w0, &w1, &binc],
    };
    let mut read = layout.prepare(&ctx, &[ZERO; LOG_T], tables)?;
    read.native = Some([old_table.ordered_fields(), delta.ordered_fields()]);
    let cells = &read.work[Work::Checkpoints as usize];
    ctx.write_host(cells, &vec![ZERO; cells.len()])?;
    let point: [F128; BITS] = std::array::from_fn(|i| F128::from_raw((i + 3) as u128));
    let draws = DeviceTable::from_host(&ctx, point_id?, &point)?;
    let build_scan = |round: usize| -> Result<AddressScan, ScheduleError> {
        let mut prior = [ptr::null(); MAX_POINT_BITS];
        for (k, slot) in prior.iter_mut().take(round).enumerate() {
            *slot = draws.device().wrapping_byte_add(16 * k);
        }
        let leases = Leases(read.inputs().collect());
        let can_pack4 = read.plan.blocks() >= 3;
        let DeviceRound::Scan {
            phase_start,
            phase_width,
            bit,
            pack_bits,
            recent,
            ..
        } = device_round(round, BITS, LOG_T, false, can_pack4).ok_or_else(table_shape)?
        else {
            return Err(table_shape());
        };
        read.address_scan(
            &leases,
            prior,
            phase_start,
            phase_width,
            bit,
            (pack_bits - 1) as u32,
            recent,
            fault.device_mut(),
        )
        .map_err(|e| ScheduleError::at(7, e))
    };
    let launch = |round: usize| -> Result<(), ScheduleError> {
        let scan = build_scan(round)?;
        let inputs: Vec<_> = read.inputs().chain([&fault, &draws]).collect();
        ctx.launch("RAM history", inputs.iter().copied(), |stream| {
            // SAFETY: the scan includes its bound draws, counters and all input leases.
            unsafe { scan.enqueue(stream) }
        })?;
        Ok(())
    };
    let controls = &read.work[Work::Controls as usize];
    let poison = vec![F128::from_raw(u128::MAX); controls.len()];
    for round in [0, 10] {
        ctx.write_host(controls, &poison)?;
        launch(round)?;
        assert_eq!(fault.to_host()?, [ZERO]);
        let (lo, hi) = point[..round].split_at(round / 2);
        let expected = [equality(lo), equality(hi)].concat();
        assert_eq!(&controls.to_host()?[..expected.len()], expected);
        if round == 0 {
            assert_eq!(&cells.to_host()?[..2], &[ONE, F128::from_raw(2)]);
            launch(3)?;
            assert_eq!(
                cells.to_host()?[0],
                (ONE + point[0]) * (ONE + point[1]) * (ONE + point[2])
            );
        }
    }
    for j in [31, 32, 511, 512, 4095, 4096, t - 1] {
        ctx.write_host(&fault, &[ZERO])?;
        ctx.write_host_at(&old_table, j, &[old[j] ^ (1 << 63)])?;
        launch(0)?;
        launch(3)?;
        assert_eq!(cells.to_host()?[0], ONE);
        assert_eq!(fault.to_host()?[0].to_raw(), (4 << 64) | 8, "cycle {j}");
        ctx.write_host_at(&old_table, j, &[old[j]])?;
    }
    ctx.write_host(&fault, &[ZERO])?;
    launch(0)?;
    assert_eq!(fault.to_host()?, [ZERO]);

    // Refuse indexed raw input, missing scratch, dense seeds, and unsupported bit widths at launch.
    let mut bad_indexed = build_scan(0)?;
    let status_ptr = bad_indexed.scan.raw.status;
    bad_indexed.scan.raw = RawHistory::crossing_test(1, 1, 1, 1, [1, 1], 1, 1);
    bad_indexed.scan.raw.status = status_ptr;
    let mut bad_scratch = build_scan(0)?;
    bad_scratch.cap_w0 = 0;
    let mut bad_dense = build_scan(0)?;
    bad_dense.scan.args.x[31] = 1;
    let mut bad_bits = build_scan(0)?;
    bad_bits.scan.args.x[24] = 31;
    bad_bits.scan.controls.address_bits = 31;
    let mut bad_width1 = build_scan(0)?;
    bad_width1.scan.args.x[24] = 1;
    bad_width1.scan.controls.address_bits = 1;
    let mut bad_phase1 = build_scan(0)?;
    bad_phase1.scan.args.x[1] = 1;
    for rejected in [
        &bad_indexed,
        &bad_scratch,
        &bad_dense,
        &bad_bits,
        &bad_width1,
        &bad_phase1,
    ] {
        // SAFETY: invalid descriptors return cudaErrorInvalidValue before touching the stream.
        let status =
            unsafe { address_launch(rejected, AddressKernel::EntriesSort, ptr::null_mut()) };
        assert_ne!(status, SUCCESS);
    }
    Ok(())
}

/// Warp 0 lane 0 writes word 2; warp 1 lane 0 touches word 3 (no conflict) while warp 1 lane 1
/// reads word 2 (conflict in a nonzero lane only). All lanes must vote in `__any_sync`.
fn warp_conflict_nonzero_lane() -> Result<(), Box<dyn Error>> {
    const LOG_T: usize = 8;
    const BITS: usize = 12;
    const ZERO: F128 = F128::from_raw(0);
    const ONE: F128 = F128::from_raw(1);
    let t = 1usize << LOG_T;
    let seeds = [(2u64, 0x11u64), (3u64, 0x22u64)];
    let mut indices = vec![3u64; t];
    let mut stores = vec![true; t];
    let mut delta = vec![0u64; t];
    let mut old = vec![0x22u64; t];
    // Cycle 0 (warp 0 lane 0): nonzero-delta store to word 2.
    indices[0] = 2;
    old[0] = 0x11;
    delta[0] = 0x100;
    // Cycles 1..=32 (warp 0 lanes 1..31 and warp 1 lane 0): zero-delta stores to word 3,
    // staying uncompacted so record index equals cycle index.
    // Cycle 33 (warp 1 lane 1): single read of word 2 after warp 0's store.
    indices[33] = 2;
    stores[33] = false;
    old[33] = 0x11 ^ 0x100;

    let mut shape = Shape::new(LOG_T as u32, 1, Vec::new());
    let layout = AddressLayout::declare(&mut shape, LOG_T, BITS, 0..=0)?;
    let [trace_id, initial_id, ranges_id, gamma_id, lift_id, inc_id, fault_id] =
        [t / 2, seeds.len(), 1, 1, 64, t, 1].map(|len| shape.table(len, 0..=0));
    let [old_id, raw_id] = [t; 2].map(|len| shape.table(len, 0..=0));
    let [w0_id, w1_id, binc_id] = [t / 4; 3].map(|len| shape.table(len, 0..=0));
    let ctx = Device::new(0, &shape)?.begin()?;
    let old_table = DeviceTable::from_host(&ctx, old_id?, &old)?;
    let delta_table = DeviceTable::from_host(&ctx, raw_id?, &delta)?;
    let fault = DeviceTable::from_host(&ctx, fault_id?, &[ZERO])?;
    let w0 = ctx.reserve(w0_id?, t / 4)?;
    let w1 = ctx.reserve(w1_id?, t / 4)?;
    let binc = ctx.reserve(binc_id?, t / 4)?;
    let mut weights = [ZERO; 64];
    weights[0] = ONE;
    let tables = AddressTables {
        expanded: None,
        trace: &RamTrace::upload(&ctx, trace_id?, &indices, &stores, BITS, LOG_T)?,
        initial: &RamInitial::upload(&ctx, initial_id?, &seeds, BITS)?,
        ranges: &RamRanges::upload(&ctx, ranges_id?, &[], BITS)?,
        gamma: &DeviceTable::from_host(&ctx, gamma_id?, &[ZERO])?,
        inc: &DeviceTable::from_host(&ctx, inc_id?, &vec![ZERO; t])?,
        lift: &DeviceTable::from_host(&ctx, lift_id?, &weights)?,
        ports: None,
        compact_weights: None,
        phase_scratch: [&w0, &w1, &binc],
    };
    let mut read = layout.prepare(&ctx, &[ZERO; LOG_T], tables)?;
    read.native = Some([old_table.ordered_fields(), delta_table.ordered_fields()]);
    let launch_round0 = || -> Result<(), ScheduleError> {
        let leases = Leases(read.inputs().collect());
        let DeviceRound::Scan {
            phase_start,
            phase_width,
            bit,
            pack_bits,
            recent,
            ..
        } = device_round(0, BITS, LOG_T, false, read.plan.blocks() >= 3).ok_or_else(table_shape)?
        else {
            return Err(table_shape());
        };
        let scan = read
            .address_scan(
                &leases,
                [ptr::null(); MAX_POINT_BITS],
                phase_start,
                phase_width,
                bit,
                (pack_bits - 1) as u32,
                recent,
                fault.device_mut(),
            )
            .map_err(|e| ScheduleError::at(7, e))?;
        let inputs: Vec<_> = read.inputs().chain([&fault]).collect();
        ctx.launch("RAM warp vote", inputs.iter().copied(), |stream| {
            // SAFETY: all input leases and the status counter remain live through stream completion.
            unsafe { scan.enqueue(stream) }
        })?;
        Ok(())
    };
    launch_round0()?;
    assert_eq!(fault.to_host()?, [ZERO]);
    for bad in [old[33] ^ (1 << 63), old[33] ^ 1, 0x11] {
        ctx.write_host(&fault, &[ZERO])?;
        ctx.write_host_at(&old_table, 33, &[bad])?;
        launch_round0()?;
        assert_eq!(fault.to_host()?[0].to_raw(), (4 << 64) | 8);
    }
    ctx.write_host(&fault, &[ZERO])?;
    ctx.write_host_at(&old_table, 33, &[old[33]])?;
    launch_round0()?;
    assert_eq!(fault.to_host()?, [ZERO]);
    Ok(())
}
