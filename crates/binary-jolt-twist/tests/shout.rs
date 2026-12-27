//! The shout tests: honest batches verify, and tampering is rejected.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_twist::shout::{place, prove_shout, verify_shout};
use binary_jolt_twist::F128;
use binary_jolt_twist::TestChallenger;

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

#[test]
fn honest_vanishing_members_verify() {
    let members: Vec<Vec<F128>> = (0..8).map(|_| vec![F128::from_raw(0); 32]).collect();
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let mut prover = TestChallenger::new();
    let proof = prove_shout(&mut prover, &refs).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_shout(&mut verifier, 8, 32, &proof).unwrap();
    // The placed table vanishes, so the final claim is zero.
    assert_eq!(claims.value, F128::from_raw(0));
}

#[test]
fn the_placement_is_the_members_on_aligned_subcubes() {
    let mut r = rng(0x5eed_101);
    let members: Vec<Vec<F128>> = (0..4)
        .map(|_| (0..8).map(|_| F128::from_raw(r.next())).collect())
        .collect();
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let placed = place(&refs);
    // Member j's cell i sits at index i·m + j.
    for (j, member) in members.iter().enumerate() {
        for (i, value) in member.iter().enumerate() {
            assert_eq!(placed[i * 4 + j], *value);
        }
    }
}

#[test]
fn non_vanishing_members_have_no_proof() {
    let mut tainted = vec![F128::from_raw(0); 8];
    tainted[3] = F128::from_raw(7);
    let members: Vec<Vec<F128>> = vec![vec![F128::from_raw(0); 8], tainted];
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let mut prover = TestChallenger::new();
    assert_eq!(
        prove_shout(&mut prover, &refs).unwrap_err(),
        binary_jolt_twist::ProveError::NonVanishing
    );
}

#[test]
fn a_tampered_final_claim_is_rejected() {
    let members: Vec<Vec<F128>> = (0..2).map(|_| vec![F128::from_raw(0); 16]).collect();
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let mut prover = TestChallenger::new();
    let mut proof = prove_shout(&mut prover, &refs).unwrap();
    proof.final_claim = F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_shout(&mut verifier, 2, 16, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::ClaimMismatch
    );
}

#[test]
fn a_tampered_message_is_rejected() {
    let members: Vec<Vec<F128>> = (0..2).map(|_| vec![F128::from_raw(0); 16]).collect();
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let mut prover = TestChallenger::new();
    let mut proof = prove_shout(&mut prover, &refs).unwrap();
    proof.messages[0][1] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_shout(&mut verifier, 2, 16, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::RoundMismatch
    );
}

#[test]
fn a_short_proof_is_rejected() {
    let members: Vec<Vec<F128>> = (0..2).map(|_| vec![F128::from_raw(0); 16]).collect();
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let mut prover = TestChallenger::new();
    let mut proof = prove_shout(&mut prover, &refs).unwrap();
    let rounds = proof.messages.len();
    proof.messages.truncate(rounds - 1);
    let mut verifier = TestChallenger::new();
    assert_eq!(
        verify_shout(&mut verifier, 2, 16, &proof).unwrap_err(),
        binary_jolt_twist::VerifierError::MessageCount
    );
}

#[test]
fn one_member_and_one_cell_is_enough() {
    // m = 1, one vanishing cell: the walk is empty and the claim is the
    // cell itself.
    let members: Vec<Vec<F128>> = vec![vec![F128::from_raw(0)]];
    let refs: Vec<&[F128]> = members.iter().map(|m| m.as_slice()).collect();
    let mut prover = TestChallenger::new();
    let proof = prove_shout(&mut prover, &refs).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_shout(&mut verifier, 1, 1, &proof).unwrap();
    assert_eq!(claims.value, F128::from_raw(0));
    assert!(claims.point.is_empty());
}
