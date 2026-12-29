use super::*;
use binary_jolt_arith::SHEET_COLUMNS;
const ZERO: F128 = F128::from_raw(0);

// keep: (c) every packed column matches its defining sum, including the padded suffix.
#[test]
#[ignore = "device suite: requires CUDA"]
#[expect(clippy::unwrap_used, reason = "fixed native table geometry")]
fn device_kernels_packed_bits_columns_match_defining_sums() {
    use crate::{native_suite::extent, Device, Shape};
    use binary_jolt_arith::BitsRow;
    use binary_jolt_kernels::column_pass::{column_pass, ColumnPassPlan};
    use jolt_poly::{EqPolynomial, PointRef};
    const ONE: F128 = F128::from_raw(1);
    const HIGH: F128 = F128::from_raw((1 << 127) | (1 << 83) | 0x9b);
    const POISON: F128 = F128::from_raw(u128::MAX);
    const GUARDS: usize = 7;

    let mut shape = Shape::new(8, 1, vec![]);
    let rows_id = shape.table::<u64>((4 << 15) + GUARDS, 0..=0).unwrap();
    let eq_id = shape.table::<F128>(512, 0..=0).unwrap();
    let partial_id = shape
        .table::<F128>(128 * SHEET_COLUMNS + GUARDS, 0..=0)
        .unwrap();
    let out_id = shape.table::<F128>(SHEET_COLUMNS + GUARDS, 0..=0).unwrap();
    let device = Device::new(0, &shape).unwrap();
    let ctx = device.begin().unwrap();
    for log_t in [0, 1, 2, 5, 7, 8, 9, 10, extent(13, 3), extent(15, 4)] {
        let cycles = 1 << log_t;
        for recipe in 0..7 {
            let mut rows: Vec<BitsRow> = (0..cycles)
                .map(|cycle| match recipe {
                    0 => [0; 4],
                    1 => [u64::MAX; 4],
                    2 => {
                        let mut row = [0; 4];
                        row[(cycle % SHEET_COLUMNS) / 64] = 1 << (cycle % 64);
                        row
                    }
                    _ => std::array::from_fn(|word| {
                        (cycle as u64 * 0x9e37_79b9 + word as u64 + 3)
                            .rotate_left((cycle % 64) as u32)
                    }),
                })
                .collect();
            let point: Vec<_> = (0..log_t)
                .map(|bit| match recipe {
                    1 => ONE,
                    2 => HIGH + F128::from_raw(bit as u128),
                    4 => ZERO,
                    5 => ONE,
                    _ => [HIGH, ZERO, ONE, HIGH + ONE][bit % 4],
                })
                .collect();
            let live_rows = if recipe >= 4 {
                (cycles / 3).max(1)
            } else {
                cycles
            };
            if live_rows < cycles {
                let stall = rows[live_rows];
                rows[live_rows..].fill(stall);
            }
            let suffix_weight = EqPolynomial::suffix_sum(&PointRef::low_to_high(&point), live_rows);
            let plan = ColumnPassPlan::new(cycles, &point).unwrap();
            let equalities: Vec<_> = plan.low().iter().chain(plan.high()).copied().collect();
            let mut words: Vec<_> = rows.iter().flatten().copied().collect();
            words.extend([u64::MAX; GUARDS]);
            let blocks = live_rows.div_ceil(256).min(4096);

            let packed = ctx.reserve(rows_id, words.len()).unwrap();
            let equality = ctx.reserve(eq_id, equalities.len()).unwrap();
            let partials = ctx
                .reserve(partial_id, blocks * SHEET_COLUMNS + GUARDS)
                .unwrap();
            let output = ctx.reserve(out_id, SHEET_COLUMNS + GUARDS).unwrap();
            ctx.write_host(&packed, &words).unwrap();
            ctx.write_host(&equality, &equalities).unwrap();
            ctx.write_host(&partials, &vec![POISON; partials.len()])
                .unwrap();
            ctx.write_host(&output, &[POISON; SHEET_COLUMNS + GUARDS])
                .unwrap();
            let columns = BitsColumnsLaunch {
                rows: DevicePtr(packed.device().addr() as u64),
                rows_len: packed.len() as u64,
                equalities: DevicePtr(equality.device().addr() as u64),
                equalities_len: equality.len() as u64,
                low_len: plan.low().len() as u64,
                high_len: plan.high().len() as u64,
                partials: DevicePtr(partials.device_mut().addr() as u64),
                partials_len: partials.len() as u64,
                cycles: cycles as u64,
                live_rows: live_rows as u64,
                suffix_weight,
                sheet: 0,
                blocks: blocks as u32,
            };
            let reduce = BitsColumnsReduceLaunch {
                partials: columns.partials,
                partials_len: columns.partials_len,
                blocks: blocks as u64,
                out: DevicePtr(output.device_mut().addr() as u64),
                out_len: output.len() as u64,
            };
            ctx.launch(
                "packed columns",
                [&packed.ordered_fields(), &equality, &partials, &output].into_iter(),
                |stream| {
                    // SAFETY: four disjoint leases cover the inputs and both outputs until readback.
                    unsafe { enqueue_snapshot_columns(stream, &columns, &reduce) }
                },
            )
            .unwrap();
            let values = output.to_host().unwrap();
            let expected = column_pass(&rows, &point).unwrap();
            assert_eq!(
                &values[..SHEET_COLUMNS],
                expected,
                "t{log_t} recipe{recipe}"
            );
            assert_eq!(&values[SHEET_COLUMNS..], &[POISON; GUARDS]);
            let partial_values = partials.to_host().unwrap();
            assert_eq!(&partial_values[blocks * SHEET_COLUMNS..], &[POISON; GUARDS]);
            if recipe == 0 {
                assert!(partial_values[..blocks * SHEET_COLUMNS]
                    .iter()
                    .all(|&value| value == ZERO));
            }
            assert_eq!(packed.to_host().unwrap(), words);
            assert_eq!(equality.to_host().unwrap(), equalities);
        }
    }
}
