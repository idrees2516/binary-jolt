// keep: (a) The qAttest folding path: the guests' real aggregate attestations, folded through
// the BEEP ladder over F_2^128, prove and verify, with the digest binding the transcript.
// keep: (e) The binding: a tampered claims byte moves the folded word, and a wrong digest
// breaks the point the transcript draws.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_beep::attest::{fold_qattest, qattest_table, verify_qattest};
use binary_jolt_beep::budget::LadderBudget;
use binary_jolt_sha256_gkr::sumcheck::test_challenger::TestChallenger;
use std::path::{Path, PathBuf};

/// The committed QUASI fixtures of the pq-sig guest tree: the aggregate attestations the folding
/// path consumes — the two constructions of the paper's Section 4 and the two lanes beyond the
/// single codeword (Construction 3 at 243 parties, the multi-cohort profiles at 374 and 561).
const FIXTURES: &[&str] = &[
    "quasi-strip-70",
    "quasi-cohort-187",
    "quasi-ternary-243",
    "quasi-cohorts-374",
    "quasi-cohorts-561",
];

fn fixture_dir(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../crates/binary-jolt-prover/benches/guests/pq-sig/guest/tests/fixtures")
        .join(name)
}

fn budget_of(claims: &[u8]) -> LadderBudget {
    let log_words = qattest_table(claims).len().trailing_zeros() as usize;
    LadderBudget::new(log_words, 1, 0.001, 128.0).expect("reference budget")
}

/// One fixture's claims bytes and qAttest digest, when the fixture is committed.
fn fixture(name: &str) -> Option<(Vec<u8>, [u8; 32])> {
    let dir = fixture_dir(name);
    let (Ok(input), Ok(expected)) = (
        std::fs::read(dir.join("input.bin")),
        std::fs::read(dir.join("expected.bin")),
    ) else {
        return None;
    };
    let digest: [u8; 32] = expected.try_into().expect("expected.bin is 32 bytes");
    Some((input, digest))
}

#[test]
fn the_qattest_folding_path_proves_and_verifies() {
    for name in FIXTURES {
        let Some((claims, digest)) = fixture(name) else {
            panic!("the {name} fixture is missing; generate it with pq-sig-inputs");
        };
        let budget = budget_of(&claims);
        let mut prover = TestChallenger::new();
        let fold = fold_qattest(&mut prover, &claims, &digest, &budget)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let mut verifier = TestChallenger::new();
        let word = verify_qattest(&mut verifier, &digest, &fold, &budget)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        // The honest fold is deterministic: the same transcript folds the same attestation.
        let mut again = TestChallenger::new();
        let repeat = fold_qattest(&mut again, &claims, &digest, &budget).expect("deterministic");
        assert_eq!(repeat, fold, "{name}: the fold is deterministic");
        // The final word's claim is the folded rounds': the word is what the caller checks.
        assert_eq!(
            word.claim, fold.proof.final_word.claim,
            "{name}: the final claim is the folded word's"
        );
    }
}

#[test]
fn the_folding_path_binds_the_claims_and_the_digest() {
    let Some((claims, digest)) = fixture("quasi-cohort-187") else {
        panic!("the quasi-cohort-187 fixture is missing");
    };
    let budget = budget_of(&claims);
    let mut prover = TestChallenger::new();
    let fold = fold_qattest(&mut prover, &claims, &digest, &budget).expect("the honest fold");
    // One tampered claims byte — the attestation the digest does not cover — moves the folded
    // word: the same transcript state folds a different table.
    let mut tampered = claims.clone();
    let at = claims.len() / 2;
    tampered[at] ^= 0x80;
    let mut other = TestChallenger::new();
    let other_fold = fold_qattest(&mut other, &tampered, &digest, &budget)
        .expect("the tampered attestation still folds");
    assert_ne!(
        fold.proof.final_word.word, other_fold.proof.final_word.word,
        "a tampered claims byte kept the folded word"
    );
    // A wrong digest breaks the point the transcript draws: the fold's point is bound to the
    // digest, so the verifier rejects the replay.
    let wrong = {
        let mut digest = digest;
        digest[0] ^= 0x01;
        digest
    };
    let mut verifier = TestChallenger::new();
    assert!(
        verify_qattest(&mut verifier, &wrong, &fold, &budget).is_err(),
        "a wrong digest verified the fold"
    );
    // The honest digest still verifies after the failed one — the transcript replays clean.
    let mut verifier = TestChallenger::new();
    assert!(verify_qattest(&mut verifier, &digest, &fold, &budget).is_ok());
}

#[test]
fn the_table_packs_claims_words_and_pads() {
    // 40 bytes of claims pack into 3 words padded to 4: the ladder's power-of-two table.
    let table = qattest_table(&[0x11; 40]);
    assert_eq!(table.len(), 4);
    use binary_jolt_beep::F128;
    assert_eq!(table[0], F128::from_raw(u128::from_le_bytes([0x11; 16])));
    // Empty claims still hold one word, all zero.
    assert_eq!(qattest_table(&[]).len(), 1);
    // A whole number of words needs no padding.
    assert_eq!(qattest_table(&[0xAB; 64]).len(), 4);
}
