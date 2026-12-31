//! The aggregate lane's benchmark: the prove/verify ladder in both modes,
//! the streaming frontier's amortized cost against the one-shot batch,
//! and the naive direct-verification baseline — the honest comparison the
//! reduction's value rides on.
//!
//! Run with the ladder overridden:
//!
//! ```text
//! AGGPROOF_LADDER=16,256,1024 AGGPROOF_CELLS_LOG=10,12 \
//!   cargo run --release -p binary-jolt-aggproof --example aggproof_bench
//! ```

use std::time::Instant;

use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::statement::AggParams;
use binary_jolt_aggproof::StreamingAggregator;
use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;
use rayon::prelude::*;

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn f128(&mut self) -> F128 {
        F128::from_raw(u128::from(self.next()) | (u128::from(self.next()) << 64))
    }
}

fn env_list(name: &str, default: &[usize]) -> Vec<usize> {
    std::env::var(name)
        .ok()
        .and_then(|value| {
            let cells: Vec<usize> = value.split(',').filter_map(|c| c.parse().ok()).collect();
            (!cells.is_empty()).then_some(cells)
        })
        .unwrap_or_else(|| default.to_vec())
}

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

/// The succinct proof's canonical size: one quadratic message per round,
/// the member claims, the fold weights and the folded value — sixteen
/// bytes per field element.
fn succinct_bytes(members: usize, cells_log: usize) -> usize {
    (cells_log * 3 + 2 * members + 1) * 16
}

fn main() {
    let kappa = env_usize("AGGPROOF_KAPPA", 5);
    let ladder = env_list("AGGPROOF_LADDER", &[16, 256, 1024]);
    let cells_ladder = env_list("AGGPROOF_CELLS_LOG", &[10, 12]);
    let host = rayon::current_num_threads();
    println!("== binary-jolt-aggproof benchmark (our stack: kestrel + twist + lane transcript + guan)");
    println!("   host: {host} threads; kappa {kappa}");
    println!();

    let mut json_cells = String::new();
    for &cells_log in &cells_ladder {
        for &members in &ladder {
            let tables: Vec<Vec<F128>> = (0..members)
                .into_par_iter()
                .map(|member| {
                    let mut local =
                        SplitMix64(0xBACC_0000_0000_0000 ^ ((member as u64) << 32) ^ cells_log as u64);
                    (0..1_usize << cells_log).map(|_| local.f128()).collect()
                })
                .collect();
            let points: Vec<Vec<F128>> = (0..members)
                .into_par_iter()
                .map(|member| {
                    let mut local =
                        SplitMix64(0x51D0_0000_0000_0000 ^ ((member as u64) << 20) ^ cells_log as u64);
                    (0..cells_log).map(|_| local.f128()).collect()
                })
                .collect();
            let values: Vec<F128> = tables
                .par_iter()
                .zip(&points)
                .map(|(table, point)| evaluate_table(table, point).expect("the true evaluation"))
                .collect();
            let borrowed_tables: Vec<&[F128]> = tables.iter().map(Vec::as_slice).collect();
            let borrowed_points: Vec<&[F128]> = points.iter().map(Vec::as_slice).collect();
            let params = AggParams {
                kappa,
                cells_log,
                seed: [0x5EED; 32],
            };

            // The commitment layer alone.
            let t0 = Instant::now();
            let (ajtai_params, columns) =
                binary_jolt_aggproof::packing::stacked_witness(kappa, cells_log, members, params.seed, &borrowed_tables);
            let public = binary_jolt_kestrel::AjtaiPublic::new(&ajtai_params);
            let threads = rayon::current_num_threads();
            let commitment = public.commit_from_source(&columns, threads);
            let commit_s = t0.elapsed().as_secs_f64();

            // The one-shot batches, both modes.
            let t1 = Instant::now();
            let succinct = aggregate::prove(
                Mode::Succinct,
                &borrowed_tables,
                &borrowed_points,
                &values,
                &params,
            )
            .expect("the honest succinct aggregate");
            let prove_s = t1.elapsed().as_secs_f64();

            let t2 = Instant::now();
            let revealed = aggregate::prove(
                Mode::Revealed,
                &borrowed_tables,
                &borrowed_points,
                &values,
                &params,
            )
            .expect("the honest revealed aggregate");
            let prove_revealed_s = t2.elapsed().as_secs_f64();

            let t3 = Instant::now();
            let claims = aggregate::verify(&succinct.statement, &succinct.proof)
                .expect("the succinct verification");
            let verify_s = t3.elapsed().as_secs_f64();

            let t4 = Instant::now();
            aggregate::verify(&revealed.statement, &revealed.proof)
                .expect("the revealed verification");
            let verify_revealed_s = t4.elapsed().as_secs_f64();

            // The naive baseline: verify every member's evaluation
            // directly, the cost the twist walk replaces.
            let t5 = Instant::now();
            for (table, point) in tables.iter().zip(&points) {
                let _ = evaluate_table(table, point);
            }
            let naive_s = t5.elapsed().as_secs_f64();

            // The streaming frontier over the same members.
            let t6 = Instant::now();
            let mut aggregator =
                StreamingAggregator::new(params.clone(), [0xF1; 32], Mode::Succinct);
            for index in 0..members {
                aggregator
                    .push(
                        tables[index].clone(),
                        points[index].clone(),
                        values[index],
                    )
                    .expect("the streamed push");
            }
            let streaming_s = t6.elapsed().as_secs_f64();
            let metrics = aggregator.metrics();
            let frontier = aggregator.frontier();
            let frontier_bytes: usize = frontier
                .iter()
                .map(|batch| succinct_bytes(batch.indices.len(), cells_log))
                .sum();

            let bytes = succinct_bytes(members, cells_log);
            println!(
                "   m={:>5} k={:>2}: commit {:>7.2} s | prove succ {:>7.3} s / rev {:>7.3} s | verify succ {:>6.4} s / rev {:>7.3} s | naive {:>6.4} s | bytes succ {:>8} / rev {:>9} | stream {:>7.3} s ({} batches, {} walks, {} folds)",
                members,
                cells_log,
                commit_s,
                prove_s,
                prove_revealed_s,
                verify_s,
                verify_revealed_s,
                naive_s,
                bytes,
                bytes + members * (1 << cells_log) * 16,
                streaming_s,
                metrics.standing_batches,
                metrics.walked_members,
                metrics.scheduler.folds,
            );
            println!(
                "      leftover: {} coords, folded value bound at the walk's point; frontier bytes {}",
                claims.point.len(),
                frontier_bytes,
            );
            json_cells.push_str(&format!(
                "{{\"members\":{},\"cells_log\":{},\"commit_s\":{:.4},\"prove_s\":{:.4},\"prove_revealed_s\":{:.4},\"verify_s\":{:.5},\"verify_revealed_s\":{:.4},\"naive_s\":{:.5},\"succinct_bytes\":{},\"revealed_bytes\":{},\"streaming_s\":{:.4},\"frontier_batches\":{},\"walked_members\":{},\"scheduler_folds\":{}}},",
                members, cells_log, commit_s, prove_s, prove_revealed_s, verify_s,
                verify_revealed_s, naive_s, bytes, bytes + members * (1 << cells_log) * 16,
                streaming_s, metrics.standing_batches, metrics.walked_members,
                metrics.scheduler.folds,
            ));
        }
    }
    println!();
    println!("== json");
    println!("{{");
    println!("  \"host\": {{\"threads\":{}}},", host);
    println!("  \"kappa\": {},", kappa);
    println!("  \"cells\": [{}]", json_cells.trim_end_matches(','));
    println!("}}");
}
