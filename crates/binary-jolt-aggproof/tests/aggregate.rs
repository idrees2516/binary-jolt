//! The aggregate lane's honesty battery: both modes' acceptance, every
//! tamper the statement and proof surface the battery can reach, the
//! shapes the lane rejects, determinism, and the streaming frontier's
//! agreement with the scheduler oracle.

#![expect(
    clippy::unwrap_used,
    reason = "a test fails by panicking"
)]

use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::statement::{AggParams, AggregateStatement, MemberClaim};
use binary_jolt_aggproof::StreamingAggregator;
use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

/// A small splitmix64 stream: the battery's deterministic tables, points
/// and seeds — no dependency on a randomness crate.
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

/// One battery fixture: `members` tables of `2^cells_log` cells with their
/// points and true values, under one parameter set.
struct Fixture {
    tables: Vec<Vec<F128>>,
    points: Vec<Vec<F128>>,
    values: Vec<F128>,
    params: AggParams,
}

fn fixture(members: usize, cells_log: usize) -> Fixture {
    let mut stream = SplitMix64(0x5EED_0000_0000_0001);
    let tables: Vec<Vec<F128>> = (0..members)
        .map(|_| (0..1_usize << cells_log).map(|_| stream.f128()).collect())
        .collect();
    let points: Vec<Vec<F128>> = (0..members)
        .map(|_| (0..cells_log).map(|_| stream.f128()).collect())
        .collect();
    let values: Vec<F128> = tables
        .iter()
        .zip(&points)
        .map(|(table, point)| evaluate_table(table, point).unwrap())
        .collect();
    let params = AggParams {
        kappa: 5,
        cells_log,
        seed: [0xAB; 32],
    };
    Fixture {
        tables,
        points,
        values,
        params,
    }
}

fn borrowed_tables(fixture: &Fixture) -> Vec<&[F128]> {
    fixture.tables.iter().map(Vec::as_slice).collect()
}

fn borrowed_points(fixture: &Fixture) -> Vec<&[F128]> {
    fixture.points.iter().map(Vec::as_slice).collect()
}

fn statement_of(
    params: &AggParams,
    digest: [u8; 32],
    points: &[Vec<F128>],
    values: &[F128],
) -> AggregateStatement {
    AggregateStatement {
        params: params.clone(),
        digest,
        members: points
            .iter()
            .zip(values)
            .map(|(point, value)| MemberClaim {
                point: point.clone(),
                value: *value,
            })
            .collect(),
    }
}

// keep: (a) public contract — both modes accept the honest aggregate.
#[test]
fn honest_aggregates_verify_in_both_modes() {
    for mode in [Mode::Revealed, Mode::Succinct] {
        let fixture = fixture(4, 6);
        let outcome = aggregate::prove(
            mode,
            &borrowed_tables(&fixture),
            &borrowed_points(&fixture),
            &fixture.values,
            &fixture.params,
        )
        .unwrap();
        let claims = aggregate::verify(&outcome.statement, &outcome.proof).unwrap();
        // The leftover the succinct caller authenticates: the bound point
        // carries the cube's dimensions.
        assert_eq!(claims.point.len(), fixture.params.cells_log);
        assert_eq!(claims.weights.len(), 4);
    }
}

// keep: (e) soundness rejection — a tampered claimed value breaks the
// walk's balance.
#[test]
fn tampered_value_is_rejected() {
    let fixture = fixture(4, 6);
    let outcome = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let mut statement = outcome.statement.clone();
    statement.members[2].value += F128::from_raw(1);
    assert!(aggregate::verify(&statement, &outcome.proof).is_err());
}

// keep: (e) soundness rejection — a tampered round message breaks a
// round's balance.
#[test]
fn tampered_round_message_is_rejected() {
    let fixture = fixture(4, 6);
    let outcome = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let mut proof = outcome.proof.clone();
    proof.twist.round_messages[0][1] += F128::from_raw(1);
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — a tampered member claim at the bound
// point breaks the final balance.
#[test]
fn tampered_member_claim_is_rejected() {
    let fixture = fixture(4, 6);
    let outcome = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let mut proof = outcome.proof.clone();
    proof.twist.member_claims[1] += F128::from_raw(1);
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — a tampered folded claim breaks the
// second-stage fold's balance. (The proof's restated fold weights are
// caller-facing material: the verifier samples its own weights from the
// transcript and never reads the restated ones, so the folded value is
// the soundness surface.)
#[test]
fn tampered_folded_claim_is_rejected() {
    let fixture = fixture(4, 6);
    let outcome = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let mut proof = outcome.proof.clone();
    proof.twist.folded_claim += F128::from_raw(1);
    assert!(aggregate::verify(&outcome.statement, &proof).is_err());
}

// keep: (e) soundness rejection — a statement under a different
// commitment digest draws different challenges and the walk fails.
#[test]
fn wrong_digest_is_rejected() {
    let fixture = fixture(4, 6);
    let outcome = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let mut digest = outcome.statement.digest;
    digest[0] ^= 0xFF;
    let statement = statement_of(
        &fixture.params,
        digest,
        &fixture.points,
        &fixture.values,
    );
    assert!(aggregate::verify(&statement, &outcome.proof).is_err());
}

// keep: (e) soundness rejection — the revealed mode's binding: a reveal
// that does not re-derive the statement's commitment digest is a
// collision.
#[test]
fn revealed_mode_rejects_a_swapped_table() {
    let fixture = fixture(4, 6);
    let outcome = aggregate::prove(
        Mode::Revealed,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let mut proof = outcome.proof.clone();
    // Swap two members' tables: the reveal still evaluates to the claims
    // (they moved with... it does not — the values are per-statement and
    // the points differ, so either the digest or an evaluation fails).
    proof.reveal.as_mut().unwrap().swap(0, 1);
    let result = aggregate::verify(&outcome.statement, &proof);
    assert!(result.is_err());
}

// keep: (e) soundness rejection — the prover refuses a false claim: no
// proof exists for a value that is not its table's true evaluation.
#[test]
fn the_prover_refuses_a_false_claim() {
    let fixture = fixture(4, 6);
    let mut lying = fixture.values.clone();
    lying[1] += F128::from_raw(1);
    let result = aggregate::prove(
        Mode::Revealed,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &lying,
        &fixture.params,
    );
    assert!(result.is_err());
}

// keep: (b) shape regression — the lane rejects non-power-of-two member
// counts, too-small cubes and mismatched points.
#[test]
fn malformed_shapes_are_rejected() {
    let three = fixture(3, 6);
    let tables = borrowed_tables(&three);
    let points = borrowed_points(&three);
    assert!(aggregate::prove(
        Mode::Succinct,
        &tables,
        &points,
        &three.values,
        &three.params
    )
    .is_err());

    let small = fixture(2, 4);
    let tables = borrowed_tables(&small);
    let points = borrowed_points(&small);
    assert!(aggregate::prove(
        Mode::Succinct,
        &tables,
        &points,
        &small.values,
        &small.params
    )
    .is_err());

    let mut mismatched = fixture(2, 6);
    mismatched.points[0].pop();
    let tables = borrowed_tables(&mismatched);
    let points = borrowed_points(&mismatched);
    assert!(aggregate::prove(
        Mode::Succinct,
        &tables,
        &points,
        &mismatched.values,
        &mismatched.params
    )
    .is_err());
}

// keep: (d) wire determinism — the same inputs produce the same proof.
#[test]
fn proving_is_deterministic() {
    let fixture = fixture(4, 6);
    let first = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    let second = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    assert_eq!(first.proof, second.proof);
    assert_eq!(first.statement, second.statement);
}

// keep: (a) public contract — the streaming frontier mirrors the
// scheduler oracle's structure law and every standing batch verifies.
#[test]
fn streaming_frontier_agrees_with_the_scheduler_and_verifies() {
    let fixture = fixture(16, 6);
    let mut aggregator =
        StreamingAggregator::new(fixture.params.clone(), [0x5C; 32], Mode::Succinct);
    for index in 0..16 {
        aggregator
            .push(
                fixture.tables[index].clone(),
                fixture.points[index].clone(),
                fixture.values[index],
            )
            .unwrap();
        assert!(
            aggregator.scheduler_agrees(),
            "frontier disagrees with the scheduler after push {index}"
        );
    }
    let metrics = aggregator.metrics();
    // 16 pushes: the scheduler folds 15 times, one standing batch covers
    // all 16 members, and the lane's merges mirror every fold.
    assert_eq!(metrics.pushes, 16);
    assert_eq!(metrics.scheduler.folds, 15);
    assert_eq!(metrics.standing_batches, 1);
    assert_eq!(metrics.standing_members, 16);
    // The walk ledger: 16 singletons plus the merges — eight of size 2,
    // four of size 4, two of size 8, one of size 16 — the binary
    // counter's 16 + 64 = 80 member-walks.
    assert_eq!(metrics.walked_members, 80);
    let frontier = aggregator.frontier();
    assert_eq!(frontier.len(), 1);
    let batch = &frontier[0];
    assert_eq!(batch.indices.len(), 16);
    let claims = aggregate::verify(&batch.statement, &batch.proof).unwrap();
    assert_eq!(claims.point.len(), fixture.params.cells_log);
    // The single standing batch at a power-of-two count is the one-shot
    // compact aggregate: the same statement and proof bytes the batch
    // prover produces.
    let outcome = aggregate::prove(
        Mode::Succinct,
        &borrowed_tables(&fixture),
        &borrowed_points(&fixture),
        &fixture.values,
        &fixture.params,
    )
    .unwrap();
    assert_eq!(batch.statement, outcome.statement);
    assert_eq!(batch.proof, outcome.proof);
}

// keep: (a) public contract — the non-power-of-two frontier holds one
// batch per set bit and every batch verifies.
#[test]
fn streaming_frontier_at_non_power_of_two_holds_one_batch_per_set_bit() {
    let fixture = fixture(11, 6);
    let mut aggregator =
        StreamingAggregator::new(fixture.params.clone(), [0x5D; 32], Mode::Revealed);
    for index in 0..11 {
        aggregator
            .push(
                fixture.tables[index].clone(),
                fixture.points[index].clone(),
                fixture.values[index],
            )
            .unwrap();
    }
    assert!(aggregator.scheduler_agrees());
    // 11 = 0b1011: three standing batches over 1, 2 and 8 members.
    let frontier = aggregator.frontier();
    assert_eq!(frontier.len(), 3);
    let sizes: Vec<usize> = frontier.iter().map(|b| b.indices.len()).collect();
    assert_eq!(sizes, vec![1, 2, 8]);
    for batch in &frontier {
        aggregate::verify(&batch.statement, &batch.proof).unwrap();
    }
}
