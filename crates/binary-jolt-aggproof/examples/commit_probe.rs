//! The commit-stage probe: the lane's stacked kestrel commit timed by stage
//! and thread count, beside the parity benchmark's own witness source at the
//! same shape — where the commit's time goes, in the benchmark's units
//! (ring-coefficient bytes per second) and the lane's (witness bytes).
//!
//! ```sh
//! cargo run --release --example commit_probe -p binary-jolt-aggproof
//! ```

#![expect(clippy::print_stdout, reason = "a probe prints its table")]
#![expect(clippy::expect_used, reason = "a probe fails by panicking")]

use std::time::Instant;

use binary_jolt_aggproof::aggregate;
use binary_jolt_aggproof::packing::stacked_witness;
use binary_jolt_aggproof::profile::{Profile, StatementReducer, SyntheticReducer};
use binary_jolt_aggproof::statement::AggParams;
use binary_jolt_kestrel::flat::{AjtaiParams, AjtaiPublic, ColumnSource, OwnedColumns};
use binary_jolt_kestrel::ring::RingElt;

/// The parity benchmark's witness: a seeded LCG per column, coefficients
/// below 1024.
struct Regen {
    rows: usize,
    states: Vec<u64>,
}

impl Regen {
    fn new(rows: usize, columns: usize) -> Self {
        let mut state = 0x5EED_C0DE_1234_5678_u64;
        let states = (0..columns)
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                state
            })
            .collect();
        Self { rows, states }
    }
}

impl ColumnSource for Regen {
    fn column_at(&self, j: usize) -> Vec<RingElt> {
        let mut state = self.states[j];
        (0..self.rows)
            .map(|_| {
                let mut coefficients = [0_u64; 128];
                for coefficient in &mut coefficients {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1_442_695_040_888_963_407);
                    *coefficient = (state >> 44) % 1_024;
                }
                RingElt::from_coefficients(coefficients)
            })
            .collect()
    }
}

/// The benchmark's unit: ring-coefficient bytes (eight per coefficient)
/// per second, decimal MB/s.
fn bench_mbps(rings: usize, seconds: f64) -> f64 {
    rings as f64 * 1_024.0 / seconds / 1e6
}

/// The same ring elements reshaped into `rows × columns` columns.
fn reshaped(rings: &[RingElt], rows: usize, columns: usize) -> OwnedColumns {
    let shaped: Vec<Vec<RingElt>> = (0..columns)
        .map(|c| {
            let start = c * rows;
            let mut column: Vec<RingElt> = rings[start..(start + rows).min(rings.len())].to_vec();
            column.resize(rows, RingElt::zero());
            column
        })
        .collect();
    OwnedColumns::new(shaped)
}

fn main() {
    let kappa = 5;
    let profile = Profile {
        cells_log: 5,
        residuals_per_member: 2,
        evaluations_per_member: 2,
    };
    let count = 65_536_usize;
    let reducer = SyntheticReducer::new(profile, 0xBACC);
    let members: Vec<_> = (0..count)
        .map(|index| reducer.reduce(&index).expect("the reference member"))
        .collect();
    let params = AggParams {
        kappa,
        seed: [0x5E; 32],
    };
    let witness_bytes = (count * 4 * 32 * 16) as f64;

    let t = Instant::now();
    let tables = aggregate::all_tables(&members);
    let (ajtai, columns) = stacked_witness(kappa, params.seed, &tables);
    let pack_s = t.elapsed().as_secs_f64();
    let rings: Vec<RingElt> = columns.columns().iter().flatten().cloned().collect();
    let t = Instant::now();
    let public = AjtaiPublic::new(&ajtai);
    let setup_s = t.elapsed().as_secs_f64();
    let ring_count = ajtai.rows * ajtai.columns;
    println!(
        "lane k=5 m={count}: {ring_count} ring elements as {}x{}, {} primes; pack {:.3} s, setup {:.3} s; witness {:.1} MB",
        ajtai.rows,
        ajtai.columns,
        public.prime_count(),
        pack_s,
        setup_s,
        witness_bytes / 1e6
    );
    for threads in [1_usize, 2, 4] {
        let t = Instant::now();
        let commitment = public.commit_from_source(&columns, threads);
        let s = t.elapsed().as_secs_f64();
        println!(
        "   lane shape, {threads} thread(s): commit {:.3} s = {:.0} MB/s bench units ({:.0} per thread), {:.3} GB/s witness, digest {:02x?}",
            s,
            bench_mbps(ring_count, s),
            bench_mbps(ring_count, s) / threads as f64,
            witness_bytes / s / 1e9,
            &commitment.digest[..4]
        );
    }
    for (rows, shape_columns) in [(1024_usize, 256_usize), (2048, 128), (256, 1024)] {
        let shaped = reshaped(&rings, rows, shape_columns);
        let p = AjtaiParams {
            kappa,
            rows,
            columns: shape_columns,
            seed: params.seed,
            witness_bound: 1 << 32,
        };
        let public = AjtaiPublic::new(&p);
        let t = Instant::now();
        let commitment = public.commit_from_source(&shaped, 4);
        let s = t.elapsed().as_secs_f64();
        println!(
            "   reshaped {rows}x{shape_columns}, {} primes, 4 threads: commit {:.3} s = {:.0} MB/s bench units, digest {:02x?}",
            public.prime_count(),
            s,
            bench_mbps(rows * shape_columns, s),
            &commitment.digest[..4]
        );
    }
    for bound in [1_024_u64, 1 << 32] {
        let p = AjtaiParams {
            kappa,
            rows: ajtai.rows,
            columns: ajtai.columns,
            seed: [0x6B; 32],
            witness_bound: bound,
        };
        let public = AjtaiPublic::new(&p);
        let regen = Regen::new(p.rows, p.columns);
        let t = Instant::now();
        let commitment = public.commit_from_source(&regen, 4);
        let s = t.elapsed().as_secs_f64();
        println!(
            "   parity source, bound {bound}, {} primes, 4 threads: commit {:.3} s = {:.0} MB/s bench units, digest {:02x?}",
            public.prime_count(),
            s,
            bench_mbps(p.rows * p.columns, s),
            &commitment.digest[..4]
        );
    }
}
