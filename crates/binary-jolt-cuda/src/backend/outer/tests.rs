#![cfg(feature = "cuda")]
#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use super::*;
use crate::device::bytes_of;
use binary_jolt_arith::Configuration;

// keep: (d) the resident outer patch kernel produces exact flags, patches, and error receipts.
#[test]
#[ignore = "device suite: requires CUDA device 0"]
fn resident_outer_patches_match_host() {
    check_resident_patches::<{ 1 << 15 }>();
    check_resident_patches::<{ 1 << 18 }>();
}

#[expect(unsafe_code, reason = "the test leases every launch argument")]
fn check_resident_patches<const CYCLES: usize>() {
    use crate::device::{Device, DeviceTelemetry};
    use binary_jolt_arith::{BaseWords, LaneWitness, Variant};
    use binary_jolt_kernels::outer::lane_rows::{irregular_rows, IRREGULAR};

    let configuration = Configuration::RV64I;
    let layout =
        Layout::new_with_configuration(4, configuration.min_log_ram(), 0, configuration).unwrap();
    let bytecode =
        [Variant::ADD, Variant::SLTU, Variant::SD, Variant::BEQ].map(|variant| BytecodeRow {
            variant: Some(variant),
            ..BytecodeRow::default()
        });
    let descriptor = Descriptor::new(&layout, &bytecode).unwrap();
    let mut bits = vec![[0; 4]; CYCLES];
    let mut values = vec![0; CYCLES];
    let mut indices = vec![0_u32; CYCLES];
    let mut expected = Vec::new();
    const LANE_ZERO: u8 = 8;
    let mut expected_flags = vec![LANE_ZERO; CYCLES];
    let mut exceptions = vec![0, 31, 32, 33, 127, 128, 16_383, 16_384];
    if CYCLES > 65_536 {
        exceptions.extend([65_535, 65_536, 131_071, 131_072, 196_608]);
    }
    exceptions.push(CYCLES - 1);
    for (i, &cycle) in exceptions.iter().enumerate() {
        let index = i % bytecode.len();
        indices[cycle] = index as u32;
        let code = &bytecode[index];
        let value = 0xbadc_0ffe_0000_0001 | ((i as u64) << 1);
        values[cycle] = value;
        bits[cycle][0] = value;
        let base = BaseWords {
            rs1_value: value,
            rs2_value: value,
            rd_write_value: if code.variant.unwrap().is_store() {
                value
            } else {
                0
            },
            rd_pre_value: value,
            ram_read_value: value,
            next_pc: value,
            ..BaseWords::default()
        };
        let lane = LaneWitness::compute(&layout, code, &base, &bits[cycle]).lane_values();
        assert!(!lane.holds());
        expected_flags[cycle] = IRREGULAR;
        expected.push(F128::from_raw(cycle as u128));
        expected.extend(irregular_rows(cycle, &lane).1.into_iter().flatten());
    }
    let mut shape = Shape::new(CYCLES.ilog2(), 1, Vec::new());
    let lengths = [
        2 * CYCLES,
        CYCLES / 4,
        CYCLES / 2,
        descriptor.words().len().div_ceil(2),
        3 * CYCLES / 2,
        CYCLES / 16,
        expected.len(),
        1,
    ];
    let tables = lengths.map(|n| (shape.table::<F128>(n, OUTER..=OUTER).unwrap(), n));
    let ctx = Device::new(0, &shape).unwrap().begin().unwrap();
    let tables = tables.map(|(id, n)| ctx.reserve(id, n).unwrap());
    let [rows, index, trace, input, words, flags, patches, status] = &tables;
    ctx.stage_table(rows, &bits).unwrap();
    ctx.stage_table(index, &indices).unwrap();
    ctx.stage_table(trace, &values).unwrap();
    ctx.stage_table(input, descriptor.words()).unwrap();
    let buffers = Buffers {
        rows: rows.device().addr() as u64,
        trace: [trace.device().addr() as u64; 8],
        index: index.device().addr() as u64,
        descriptor: input.device().addr() as u64,
        words: words.device().addr() as u64,
        flags: flags.device().addr() as u64,
        status: status.device().addr() as u64,
        patches: patches.device().addr() as u64,
    };
    let run = |capacity| {
        let args = descriptor.args(buffers, CYCLES, capacity);
        let before = DeviceTelemetry::local();
        ctx.launch("bj_outer_resident", tables.iter(), |stream| {
            // SAFETY: all tables are live and sized for CYCLES and the full patch capacity.
            unsafe { resident::launch(&args, stream) }
        })
        .unwrap();
        let receipt = status.to_host().unwrap();
        let traffic = DeviceTelemetry::local().since(before);
        assert_eq!((traffic.h2d_bytes, traffic.d2h_bytes), (0, 16));
        resident::count(&receipt)
    };
    assert_eq!(run(exceptions.len()), Some(exceptions.len()));
    assert_eq!(bytes_of(&flags.to_host().unwrap()), expected_flags);
    assert_eq!(patches.to_host().unwrap(), expected);
    if CYCLES > 65_536 {
        ctx.write_host(words, &vec![F128::zero(); CYCLES]).unwrap();
        let second_tile = CYCLES + 512 / 2;
        let scratch = words.read_prefix(second_tile + 1).unwrap();
        let offsets = scratch[second_tile].to_raw();
        assert_eq!(
            offsets as u32, 0,
            "offsets must restart at the tile boundary"
        );
        assert_eq!((offsets >> u64::BITS) as u32, 1);
    }
    assert_eq!(run(exceptions.len() - 1), Some(exceptions.len()));
    assert_eq!(run(0), Some(exceptions.len()));
    assert_eq!(bytes_of(&flags.to_host().unwrap()), expected_flags);
    let mut malformed = descriptor.words().to_vec();
    malformed[0] = u64::MAX;
    ctx.stage_table(input, &malformed).unwrap();
    assert_eq!(run(exceptions.len()), None);
    assert_eq!(run(0), None);
    ctx.stage_table(input, descriptor.words()).unwrap();
    indices[32] = bytecode.len() as u32;
    ctx.stage_table(index, &indices).unwrap();
    assert_eq!(run(exceptions.len()), None);
    assert_eq!(run(0), None);

    indices.fill(0);
    bits.fill([0; 4]);
    values.fill(0);
    ctx.stage_table(index, &indices).unwrap();
    ctx.stage_table(rows, &bits).unwrap();
    ctx.stage_table(trace, &values).unwrap();
    assert_eq!(run(0), Some(0));
    expected_flags.fill(LANE_ZERO);
    assert_eq!(bytes_of(&flags.to_host().unwrap()), expected_flags);
}
