use super::*;
use crate::CudaBackend;
use binary_jolt_verifier::bitz::bridge::claims::{SourceGather, SourceId};
use binary_jolt_verifier::bitz::bridge::weights::OmegaTensor;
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

// keep: (e) aliased projection outputs are rejected.
#[test]
#[ignore = "device suite: native CUDA runner"]
fn aliased_projection_and_oob_factor_offsets_are_rejected() {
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
