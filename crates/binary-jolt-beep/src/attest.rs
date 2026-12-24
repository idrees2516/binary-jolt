//! The qAttest folding path: the aggregate attestation's claims, folded through the BEEP ladder.
//!
//! A QUASI qAttest's public input — `q | M | n verification keys | q party indices` — is the
//! committed table of the folding path. The claims bytes pack into `F_2^128` words ([`qattest_table`]),
//! the qAttest digest binds the transcript (the domain label first, then the 32 digest bytes),
//! and the evaluation point of the reduction is drawn from that transcript — verifier-derived, so
//! the claim the rounds fold binds the table at a point the digest determines. [`fold_qattest`]
//! reduces `v = <table, eq(point)>` through the BEEP rounds; the returned [`QAttestFold`] carries
//! the point, the value and the proof, and [`verify_qattest`] replays the transcript and folds the
//! claim alongside the proof's records, returning the [`FinalWord`] the caller checks against
//! its commitment of the attestation's claims.
//!
//! The digest is the statement's anchor: a qAttest whose claims bytes differ produces a different
//! digest, a different transcript, and a different point and final word — the folding path never
//! accepts one attestation's word as another's.

use crate::budget::LadderBudget;
use crate::evader::mle_at;
use crate::round::{BeepLevel, BeepProof, Challenger, FinalWord};
use crate::F128;

/// The transcript domain label of the qAttest folding path.
pub const QATTEST_DOMAIN: &[u8] = b"binary-jolt-beep-qattest-v1";

/// The qAttest claims packed as the ladder's table: 16-byte little-endian words, zero-padded to a
/// power-of-two word count (the ladder folds a variable a round, so the table's length is `2^d`).
#[must_use]
pub fn qattest_table(claims: &[u8]) -> Vec<F128> {
    let words = claims.len().div_ceil(16).max(1);
    let padded = words.next_power_of_two();
    let mut table = Vec::with_capacity(padded);
    for w in 0..padded {
        let mut bytes = [0u8; 16];
        let at = 16 * w;
        let end = (at + 16).min(claims.len());
        if at < claims.len() {
            bytes[..end - at].copy_from_slice(&claims[at..end]);
        }
        table.push(F128::from_raw(u128::from_le_bytes(bytes)));
    }
    table
}

/// One qAttest's fold: the point the digest-seeded transcript drew, the evaluation claim, and the
/// BEEP proof of the reduction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QAttestFold {
    /// The evaluation point, drawn from the transcript the qAttest digest seeds.
    pub point: Vec<F128>,
    /// The claim `v = <table, eq(point)>` the rounds reduce.
    pub value: F128,
    /// The BEEP proof of the reduction.
    pub proof: BeepProof,
}

/// Proves the folding path of one qAttest: absorb the domain and the 32-byte qAttest digest, draw
/// the evaluation point from the transcript, and reduce the table's evaluation claim through the
/// BEEP rounds.
///
/// # Errors
/// Returns [`String`] when the table's folding or the ladder's shape check fails, as
/// [`BeepLevel::prove`] does.
pub fn fold_qattest<T: Challenger>(
    challenger: &mut T,
    claims: &[u8],
    digest: &[u8; 32],
    budget: &LadderBudget,
) -> Result<QAttestFold, String> {
    let table = qattest_table(claims);
    let log_words = table.len().trailing_zeros() as usize;
    challenger.observe_bytes(QATTEST_DOMAIN);
    challenger.observe_bytes(digest);
    let point: Vec<F128> = (0..log_words).map(|_| challenger.challenge()).collect();
    let value = mle_at(&table, &point);
    let proof = BeepLevel::prove(challenger, &table, &point, value, budget)?;
    Ok(QAttestFold {
        point,
        value,
        proof,
    })
}

/// Verifies the folding path of one qAttest: replays the transcript the digest seeds — the domain,
/// the digest, and the point draws, which must match the fold's claimed point — then folds the
/// claim through the proof's rounds, returning the final word the caller authenticates against
/// its commitment of the claims table.
///
/// # Errors
/// Returns [`String`] when the fold's point does not match the transcript's draws, or the
/// proof's shape or folded claims fail, as [`BeepLevel::verify`] does.
pub fn verify_qattest<T: Challenger>(
    challenger: &mut T,
    digest: &[u8; 32],
    fold: &QAttestFold,
    budget: &LadderBudget,
) -> Result<FinalWord, String> {
    challenger.observe_bytes(QATTEST_DOMAIN);
    challenger.observe_bytes(digest);
    let log_words = fold.point.len();
    for (j, &claimed) in fold.point.iter().enumerate() {
        let drawn = challenger.challenge();
        if drawn != claimed {
            return Err(format!(
                "point coordinate {j} does not match the transcript"
            ));
        }
        let _ = log_words;
    }
    BeepLevel::verify(challenger, &fold.point, fold.value, &fold.proof, budget)
}
