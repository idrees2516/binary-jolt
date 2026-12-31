//! The twist tests: honest batches verify, the fold's leftover is the
//! weighted combination's true evaluation, and tampering is rejected.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_twist::twist::{evaluate_table, folded_table, prove_twist, verify_twist};
use binary_jolt_twist::TestChallenger;
use binary_jolt_twist::F128;

/// A deterministic u128 generator.
struct Rng(u128);

impl Rng {
    fn next(&mut self) -> u128 {
        self.0 = self
            .0
            .wrapping_mul(0x233b_8f5d_c2f_1a3e_9d4c_7b6a_5958_4711)
            .wrapping_add(0x0d9e_f1c3_7a4b_2855_6e17_c4b9_2a08_d3e6);
        self.0 ^ self.0 >> 57
    }
}

fn rng(seed: u64) -> Rng {
    Rng(u128::from(seed) | 1)
}

/// One honest batch: `m` random tables, distinct points, the true
/// evaluations as the claims.
fn honest_batch(seed: u64, m: usize, cells_log: usize) -> (Vec<Vec<F128>>, Vec<Vec<F128>>) {
    let mut r = rng(seed);
    let tables: Vec<Vec<F128>> = (0..m)
        .map(|_| {
            (0..1usize << cells_log)
                .map(|_| F128::from_raw(r.next()))
                .collect()
        })
        .collect();
    let points: Vec<Vec<F128>> = (0..m)
        .map(|_| (0..cells_log).map(|_| F128::from_raw(r.next())).collect())
        .collect();
    (tables, points)
}

fn values_of(tables: &[Vec<F128>], points: &[Vec<F128>]) -> Vec<F128> {
    tables
        .iter()
        .zip(points)
        .map(|(table, point)| evaluate_table(table, point).unwrap())
        .collect()
}

fn refs_of(tables: &[Vec<F128>]) -> Vec<&[F128]> {
    tables.iter().map(|t| t.as_slice()).collect()
}

fn point_refs_of(points: &[Vec<F128>]) -> Vec<&[F128]> {
    points.iter().map(|p| p.as_slice()).collect()
}

#[test]
fn honest_distinct_point_claims_verify() {
    let (tables, points) = honest_batch(0x5eed_301, 6, 5);
    let values = values_of(&tables, &points);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_twist(&mut verifier, &point_refs, &values, &proof).unwrap();

    // The caller's authentication: the weighted combination's evaluation
    // at the bound point is the claimed value.
    let combination = folded_table(&table_refs, &claims.weights);
    assert_eq!(
        evaluate_table(&combination, &claims.point),
        Some(claims.value)
    );
}

#[test]
fn a_false_claim_has_no_proof() {
    let (tables, points) = honest_batch(0x5eed_302, 2, 4);
    let mut values = values_of(&tables, &points);
    values[0] += F128::from_raw(1);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    assert_eq!(
        prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap_err(),
        binary_jolt_twist::ProveError::NonVanishing
    );
}

#[test]
fn a_tampered_round_message_is_rejected() {
    let (tables, points) = honest_batch(0x5eed_303, 3, 4);
    let values = values_of(&tables, &points);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let mut proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();
    proof.round_messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_twist(&mut verifier, &point_refs, &values, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::RoundMismatch
    );
}

#[test]
fn a_tampered_member_claim_is_rejected() {
    let (tables, points) = honest_batch(0x5eed_304, 3, 4);
    let values = values_of(&tables, &points);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let mut proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();
    proof.member_claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_twist(&mut verifier, &point_refs, &values, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::ClaimMismatch
    );
}

#[test]
fn a_tampered_folded_claim_is_rejected() {
    let (tables, points) = honest_batch(0x5eed_305, 3, 4);
    let values = values_of(&tables, &points);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let mut proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();
    proof.folded_claim += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_twist(&mut verifier, &point_refs, &values, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::ClaimMismatch
    );
}

#[test]
fn a_short_proof_is_rejected() {
    let (tables, points) = honest_batch(0x5eed_306, 2, 3);
    let values = values_of(&tables, &points);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let mut proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();
    let rounds = proof.round_messages.len();
    proof.round_messages.truncate(rounds - 1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_twist(&mut verifier, &point_refs, &values, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::MessageCount
    );
}

#[test]
fn mismatched_shapes_are_rejected() {
    let (tables, points) = honest_batch(0x5eed_307, 2, 3);
    let values = values_of(&tables, &points);
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();

    // One point dropped: the verifier's statement no longer matches.
    let short_points: Vec<&[F128]> = point_refs[..1].to_vec();
    let short_values: Vec<F128> = values[..1].to_vec();
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_twist(&mut verifier, &short_points, &short_values, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::Shape
    );
}

#[test]
fn one_cell_tables_move_their_claims() {
    // cells_log = 0: the walk is empty and the balance is the fold
    // itself, weighted by the unit equality factors.
    let tables: Vec<Vec<F128>> = vec![vec![F128::from_raw(5)], vec![F128::from_raw(9)]];
    let points: Vec<Vec<F128>> = vec![vec![], vec![]];
    let values: Vec<F128> = vec![F128::from_raw(5), F128::from_raw(9)];
    let table_refs = refs_of(&tables);
    let point_refs = point_refs_of(&points);
    let mut prover = TestChallenger::new();
    let proof = prove_twist(&mut prover, &table_refs, &point_refs, &values).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_twist(&mut verifier, &point_refs, &values, &proof).unwrap();
    assert!(claims.point.is_empty());
    let combination = folded_table(&table_refs, &claims.weights);
    assert_eq!(
        evaluate_table(&combination, &claims.point),
        Some(claims.value)
    );
}
