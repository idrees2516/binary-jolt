//! The aggregate lane's benchmark: the stage-timed succinct prove/verify
//! ladder, the proofs-per-second rate against the paper's signature
//! aggregation frontier, the streaming frontier's amortized cost, and the
//! naive direct-verification baseline. A no-harness bench, like the
//! prover's: it prints its own table and JSON.
//!
//! ```sh
//! AGGPROOF_LADDER=1024,16384,65536 AGGPROOF_CELLS_LOG=8 \
//!   cargo bench -p binary-jolt-aggproof --bench aggproof_bench
//! ```

#![expect(clippy::print_stdout, reason = "a no-harness bench prints its table")]
#![expect(clippy::expect_used, reason = "a bench fails by panicking")]

use std::fmt::Write as _;
use std::time::Instant;

use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::challenger::LaneChallenger;
use binary_jolt_aggproof::profile::{
    EvaluationClaim, Member, Profile, StatementReducer, SyntheticReducer,
};
use binary_jolt_aggproof::statement::AggParams;
use binary_jolt_aggproof::StreamingAggregator;
use binary_jolt_twist::shout::prove_shout;
use binary_jolt_twist::twist::{evaluate_table, prove_twist};
use binary_jolt_twist::F128;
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

/// The WHIR-bound proof's canonical size: the commitment and the opening
/// on the wire, the columns and every walk's round messages as field
/// elements.
fn whir_bytes(proof: &binary_jolt_aggproof::AggregateProof) -> usize {
    use binary_jolt_verifier::commitment::BitsWire;

    let binding = proof.whir.as_ref().expect("the bound proof");
    let mut wire = Vec::new();
    binding.commitment.write(&mut wire);
    binding.proof.write(&mut wire);
    wire.len()
        + 16 * (binding.columns.len()
            + 3 * proof.reduce.as_ref().map_or(0, |r| r.rounds.len())
            + 3 * proof.shout.as_ref().map_or(0, |s| s.messages.len())
            + 3 * proof.walk.as_ref().map_or(0, |w| w.round_messages.len()))
}

/// The ladder of a cube: the throughput points reach the paper's 65,536
/// batch at the small cubes; the large cube stops where the host's memory
/// does.
fn ladder_for(cells_log: usize) -> Vec<usize> {
    match cells_log {
        0..=9 => vec![1024, 16_384, 65_536],
        10..=11 => vec![1024, 4096, 16_384],
        _ => vec![256, 1024, 4096],
    }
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
            assert!(residual.iter().all(|cell| *cell == F128::from_raw(0)));
        }
        for claim in &member.evaluations {
            let _ = evaluate_table(&claim.table, &claim.point);
        }
    }
}

fn main() {
    let kappa = env_usize("AGGPROOF_KAPPA", 5);
    let cells_ladder = env_list("AGGPROOF_CELLS_LOG", &[5, 8, 12]);
    let residuals = env_usize("AGGPROOF_RESIDUALS", 2);
    let evaluations = env_usize("AGGPROOF_EVALUATIONS", 2);
    let stream_max = env_usize("AGGPROOF_STREAM_MAX", 1024);
    let whir_max = env_usize("AGGPROOF_WHIR_MAX", 1 << 24);
    let host = rayon::current_num_threads();
    let params = AggParams {
        kappa,
        seed: [0x5E; 32],
    };
    println!(
        "== binary-jolt-aggproof benchmark (kestrel + shout + twist + lane transcript + guan)"
    );
    println!(
        "   host: {host} threads; kappa {kappa}; profile: {residuals} residuals, {evaluations} evaluations per member"
    );
    println!();

    let mut json_cells = String::new();
    for &cells_log in &cells_ladder {
        let profile = Profile {
            cells_log,
            residuals_per_member: residuals,
            evaluations_per_member: evaluations,
        };
        let ladder = env_list("AGGPROOF_LADDER", &ladder_for(cells_log));
        for count in ladder {
            let reducer = SyntheticReducer::new(profile, 0xBACC);
            let members: Vec<Member> = (0..count)
                .into_par_iter()
                .map(|index| reducer.reduce(&index).expect("the reference member"))
                .collect();

            // The stages, timed on their own public pieces.
            let t_commit = Instant::now();
            let commitment = aggregate::stack_and_commit(&params, &members);
            let commit_s = t_commit.elapsed().as_secs_f64();
            let statement = binary_jolt_aggproof::AggregateStatement {
                params: params.clone(),
                profile,
                digest: commitment.digest,
                members: aggregate::public_of(&members),
            };
            let mut challenger = LaneChallenger::new(&commitment.digest);
            statement.bind(&mut challenger);
            let residuals_all: Vec<&[F128]> = members
                .iter()
                .flat_map(|m| m.residuals.iter().map(Vec::as_slice))
                .collect();
            let t_shout = Instant::now();
            let _ = prove_shout(&mut challenger, &residuals_all).expect("the honest shout");
            let shout_s = t_shout.elapsed().as_secs_f64();
            let claims: Vec<&EvaluationClaim> =
                members.iter().flat_map(|m| m.evaluations.iter()).collect();
            let twist_tables: Vec<&[F128]> = claims.iter().map(|c| c.table.as_slice()).collect();
            let twist_points: Vec<&[F128]> = claims.iter().map(|c| c.point.as_slice()).collect();
            let twist_values: Vec<F128> = claims.iter().map(|c| c.value).collect();
            let t_twist = Instant::now();
            let _ = prove_twist(&mut challenger, &twist_tables, &twist_points, &twist_values)
                .expect("the honest twist");
            let twist_s = t_twist.elapsed().as_secs_f64();
            drop((
                twist_tables,
                twist_points,
                twist_values,
                claims,
                residuals_all,
            ));

            let t1 = Instant::now();
            let succinct = aggregate::prove(Mode::Succinct, &profile, &members, &params)
                .expect("the honest succinct aggregate");
            let prove_s = t1.elapsed().as_secs_f64();
            let rate = count as f64 / prove_s;

            let t2 = Instant::now();
            let _ = aggregate::verify(&succinct.statement, &succinct.proof)
                .expect("the succinct verification");
            let verify_s = t2.elapsed().as_secs_f64();

            let t3 = Instant::now();
            naive_verify(&members);
            let naive_s = t3.elapsed().as_secs_f64();

            // The complete succinct mode: the WHIR binding and its opening.
            let (whir_s, whir_verify_s, whir_proof_bytes) =
                if count * (residuals + evaluations) * (1 << cells_log) <= whir_max {
                    let t5 = Instant::now();
                    let bound = aggregate::prove(Mode::Whir, &profile, &members, &params)
                        .expect("the honest bound aggregate");
                    let bound_s = t5.elapsed().as_secs_f64();
                    let t6 = Instant::now();
                    let _ = aggregate::verify(&bound.statement, &bound.proof)
                        .expect("the bound verification");
                    (
                        bound_s,
                        t6.elapsed().as_secs_f64(),
                        whir_bytes(&bound.proof),
                    )
                } else {
                    (0.0, 0.0, 0)
                };

            let mut streaming_s = 0.0;
            let mut walked = 0;
            let mut folds = 0;
            if count <= stream_max {
                let t4 = Instant::now();
                let mut aggregator =
                    StreamingAggregator::new(params.clone(), profile, [0xF1; 32], Mode::Succinct)
                        .expect("the batchable profile");
                for member in &members {
                    aggregator.push(member.clone()).expect("the streamed push");
                }
                streaming_s = t4.elapsed().as_secs_f64();
                let metrics = aggregator.metrics();
                walked = metrics.walked_members;
                folds = metrics.scheduler.folds;
                assert!(aggregator.scheduler_agrees());
            }

            let bytes = succinct_bytes(&profile, count);
            let revealed_bytes = bytes + count * member_bytes(&profile);
            let witness_gb_s = (count as f64 * member_bytes(&profile) as f64) / prove_s / 1e9;
            println!(
                "   m={:>6} k={:>2}: commit {:>6.2} s | shout {:>6.2} s | twist {:>6.2} s | prove {:>6.2} s = {:>8.0} proofs/s ({:>5.2} GB/s witness) | verify {:>7.4} s | naive {:>7.4} s | bytes succ {:>8} / rev {:>10}{}{}",
                count,
                cells_log,
                commit_s,
                shout_s,
                twist_s,
                prove_s,
                rate,
                witness_gb_s,
                verify_s,
                naive_s,
                bytes,
                revealed_bytes,
                if count <= stream_max {
                    format!(" | stream {streaming_s:.3} s ({walked} walks, {folds} folds)")
                } else {
                    String::new()
                },
                if whir_proof_bytes > 0 {
                    format!(" | whir {whir_s:.3} s / {whir_verify_s:.4} s / {whir_proof_bytes} B")
                } else {
                    String::new()
                },
            );
            let _ = write!(
                json_cells,
                "{{\"members\":{count},\"cells_log\":{cells_log},\"residuals\":{residuals},\"evaluations\":{evaluations},\"commit_s\":{commit_s:.4},\"shout_s\":{shout_s:.4},\"twist_s\":{twist_s:.4},\"prove_s\":{prove_s:.4},\"proofs_per_s\":{rate:.1},\"witness_gb_per_s\":{witness_gb_s:.3},\"verify_s\":{verify_s:.5},\"naive_s\":{naive_s:.5},\"succinct_bytes\":{bytes},\"revealed_bytes\":{revealed_bytes},\"streaming_s\":{streaming_s:.4},\"walked_members\":{walked},\"scheduler_folds\":{folds},\"whir_s\":{whir_s:.4},\"whir_verify_s\":{whir_verify_s:.5},\"whir_bytes\":{whir_proof_bytes}}},",
            );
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
