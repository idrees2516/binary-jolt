//! The aggregate lane's benchmark: the prove/verify ladder in both modes
//! over members carrying both walks, the streaming frontier's amortized
//! cost against the one-shot batch, and the naive direct-verification
//! baseline — the honest comparison the reduction's value rides on. A
//! no-harness bench, like the prover's: it prints its own table and JSON.
//!
//! ```sh
//! AGGPROOF_LADDER=16,256,1024 AGGPROOF_CELLS_LOG=10,12 \
//!   cargo bench -p binary-jolt-aggproof --bench aggproof_bench
//! ```

use std::time::Instant;

use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::profile::{Member, Profile, StatementReducer, SyntheticReducer};
use binary_jolt_aggproof::statement::AggParams;
use binary_jolt_aggproof::StreamingAggregator;
use binary_jolt_twist::twist::evaluate_table;
use rayon::prelude::*;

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

/// The succinct proof's canonical size: every round message, claim and
/// final value is one field element — sixteen bytes.
fn succinct_bytes(profile: &Profile, members: usize) -> usize {
    let shout = if profile.residuals_per_member > 0 {
        (profile.residuals_total(members).ilog2() as usize + profile.cells_log) * 3 + 1
    } else {
        0
    };
    let twist = if profile.evaluations_per_member > 0 {
        profile.cells_log * 3 + 2 * profile.evaluations_total(members) + 1
    } else {
        0
    };
    (shout + twist) * 16
}

fn member_bytes(profile: &Profile) -> usize {
    (profile.residuals_per_member + profile.evaluations_per_member) * (1 << profile.cells_log) * 16
}

/// The naive baseline: read every residual cell and evaluate every claim
/// directly — the work the two walks replace.
fn naive_verify(members: &[Member]) {
    for member in members {
        for residual in &member.residuals {
            assert!(residual.iter().all(|cell| *cell == binary_jolt_twist::F128::from_raw(0)));
        }
        for claim in &member.evaluations {
            let _ = evaluate_table(&claim.table, &claim.point);
        }
    }
}

fn main() {
    let kappa = env_usize("AGGPROOF_KAPPA", 5);
    let ladder = env_list("AGGPROOF_LADDER", &[16, 256, 1024]);
    let cells_ladder = env_list("AGGPROOF_CELLS_LOG", &[10, 12]);
    let residuals = env_usize("AGGPROOF_RESIDUALS", 2);
    let evaluations = env_usize("AGGPROOF_EVALUATIONS", 2);
    let host = rayon::current_num_threads();
    let params = AggParams {
        kappa,
        seed: [0x5E; 32],
    };
    println!(
        "== binary-jolt-aggproof benchmark (kestrel + shout + twist + lane transcript + guan)"
    );
    println!("   host: {host} threads; kappa {kappa}; profile: {residuals} residuals, {evaluations} evaluations per member");
    println!();

    let mut json_cells = String::new();
    for &cells_log in &cells_ladder {
        let profile = Profile {
            cells_log,
            residuals_per_member: residuals,
            evaluations_per_member: evaluations,
        };
        for &count in &ladder {
            let reducer = SyntheticReducer::new(profile, 0xBACC);
            let t_members = Instant::now();
            let members: Vec<Member> = (0..count)
                .into_par_iter()
                .map(|index| reducer.reduce(&index).expect("the reference member"))
                .collect();
            let member_gen_s = t_members.elapsed().as_secs_f64();

            let t0 = Instant::now();
            let succinct =
                aggregate::prove(Mode::Succinct, &profile, &members, &params)
                    .expect("the honest succinct aggregate");
            let prove_s = t0.elapsed().as_secs_f64();

            let t1 = Instant::now();
            let revealed =
                aggregate::prove(Mode::Revealed, &profile, &members, &params)
                    .expect("the honest revealed aggregate");
            let prove_revealed_s = t1.elapsed().as_secs_f64();

            let t2 = Instant::now();
            aggregate::verify(&succinct.statement, &succinct.proof)
                .expect("the succinct verification");
            let verify_s = t2.elapsed().as_secs_f64();

            let t3 = Instant::now();
            aggregate::verify(&revealed.statement, &revealed.proof)
                .expect("the revealed verification");
            let verify_revealed_s = t3.elapsed().as_secs_f64();

            let t4 = Instant::now();
            naive_verify(&members);
            let naive_s = t4.elapsed().as_secs_f64();

            let t5 = Instant::now();
            let mut aggregator =
                StreamingAggregator::new(params.clone(), profile, [0xF1; 32], Mode::Succinct)
                    .expect("the batchable profile");
            for member in &members {
                aggregator.push(member.clone()).expect("the streamed push");
            }
            let streaming_s = t5.elapsed().as_secs_f64();
            let metrics = aggregator.metrics();
            let frontier_bytes: usize = aggregator
                .frontier()
                .iter()
                .map(|batch| succinct_bytes(&profile, batch.indices.len()))
                .sum();
            assert!(aggregator.scheduler_agrees());

            let bytes = succinct_bytes(&profile, count);
            let revealed_bytes = bytes + count * member_bytes(&profile);
            println!(
                "   m={:>5} k={:>2}: prove succ {:>7.3} s / rev {:>7.3} s | verify succ {:>7.4} s / rev {:>7.3} s | naive {:>7.4} s | bytes succ {:>8} / rev {:>9} | stream {:>7.3} s ({} walks, {} folds, {} retained)",
                count,
                cells_log,
                prove_s,
                prove_revealed_s,
                verify_s,
                verify_revealed_s,
                naive_s,
                bytes,
                revealed_bytes,
                streaming_s,
                metrics.walked_members,
                metrics.scheduler.folds,
                metrics.retained_members,
            );
            json_cells.push_str(&format!(
                "{{\"members\":{count},\"cells_log\":{cells_log},\"residuals\":{residuals},\"evaluations\":{evaluations},\"member_gen_s\":{member_gen_s:.4},\"prove_s\":{prove_s:.4},\"prove_revealed_s\":{prove_revealed_s:.4},\"verify_s\":{verify_s:.5},\"verify_revealed_s\":{verify_revealed_s:.4},\"naive_s\":{naive_s:.5},\"succinct_bytes\":{bytes},\"revealed_bytes\":{revealed_bytes},\"streaming_s\":{streaming_s:.4},\"frontier_batches\":{},\"walked_members\":{},\"scheduler_folds\":{},\"retained_members\":{}}},",
                metrics.standing_batches,
                metrics.walked_members,
                metrics.scheduler.folds,
                metrics.retained_members,
            ));
        }
    }
    println!();
    println!("== json");
    println!("{{");
    println!("  \"host\": {{\"threads\":{host}}},");
    println!("  \"kappa\": {kappa},");
    println!("  \"cells\": [{}]", json_cells.trim_end_matches(','));
    println!("}}");
}
