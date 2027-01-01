//! Stage timings of the WHIR mode at the bench shapes: where the complete
//! proof's prover time goes.

#![expect(clippy::print_stdout, reason = "a probe prints")]
#![expect(clippy::expect_used, reason = "a probe fails by panicking")]

use std::time::Instant;

use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::challenger::LaneChallenger;
use binary_jolt_aggproof::profile::{Profile, StatementReducer, SyntheticReducer};
use binary_jolt_aggproof::statement::AggParams;
use binary_jolt_aggproof::whir;
use binary_jolt_twist::F128;

fn stage(name: &str, start: Instant) {
    println!("{name:>16}: {:.3} s", start.elapsed().as_secs_f64());
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let count: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(65_536);
    let cells_log: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5);
    let profile = Profile {
        cells_log,
        residuals_per_member: 2,
        evaluations_per_member: 2,
    };

    let start = Instant::now();
    let members: Vec<_> = (0..count)
        .map(|index| {
            SyntheticReducer::new(profile, 0xBACC)
                .reduce(&index)
                .expect("member")
        })
        .collect();
    stage("members", start);

    let start = Instant::now();
    let mut cells = whir::stacked_cells(&profile, &members);
    stage("stacked_cells", start);
    println!("                 cells: {}", cells.len());

    let start = Instant::now();
    let rows = whir::cell_rows(&cells);
    stage("cell_rows", start);

    let geometry = whir::geometry(&profile, members.len());
    println!("                 log_rows: {}", geometry.log_rows);
    let start = Instant::now();
    let (commitment, state, transcript) = whir::commit_rows(geometry, &rows).expect("commit");
    stage("commit_rows", start);

    let tables = whir::padded_tables(&profile, members.len());
    let weights = whir::LeftoverWeights {
        tables: vec![
            whir::TableWeight {
                scalar: F128::from_raw(1),
                point: vec![F128::from_raw(3); cells_log],
            };
            tables
        ],
        initial: F128::from_raw(0),
    };
    let mut challenger = LaneChallenger::new(&commitment.root);
    let start = Instant::now();
    let (_reduce, point) = whir::prove_reduce(&mut challenger, &mut cells, &profile, &weights);
    stage("prove_reduce", start);

    let start = Instant::now();
    let columns = whir::column_values(&rows, &profile, &point[..cells_log], &point[cells_log..]);
    stage("column_values", start);

    let start = Instant::now();
    let opening =
        whir::open_columns(transcript, state, geometry, &point[1..], &columns).expect("open");
    stage("open_columns", start);
    drop(opening);

    let params = AggParams {
        kappa: 5,
        seed: [0x5E; 32],
    };
    let start = Instant::now();
    let outcome = aggregate::prove(Mode::Whir, &profile, &members, &params).expect("prove");
    stage("TOTAL prove", start);
    let start = Instant::now();
    let _ = aggregate::verify(&outcome.statement, &outcome.proof).expect("verify");
    stage("verify", start);
}
