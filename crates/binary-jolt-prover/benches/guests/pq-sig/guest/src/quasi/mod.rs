//! QUASI, deterministic aggregate hash-based signatures over pre-validated statements.
//!
//! The constructions are the QUASI paper's: `n ≥ 3f + 1` parties, at most `f` corrupt, attest to a statement
//! `M` (the `m`-byte input) with a quorum of `2f + 1` signature-shares (qShares), and no quorum can attest to
//! a statement the honest parties did not sign (weak-`f`-unforgeability), because the honest shares cover
//! enough Reed–Solomon coordinates to determine `M` alone.
//!
//! * The **striped construction** (the paper's 4.1, `n < 94`): `M` splits into stripes of at most `f + 1`
//!   bytes, each stripe encodes to length `n` over GF(2^8) ([`rs`]), and party `i` authenticates coordinate
//!   `i` of every stripe's codeword with leanQOTS ([`qots`]) — `d = ⌈m / (f + 1)⌉` bytes per party. Any
//!   `f + 1` honest parties cover `f + 1 ≥ k_ℓ` distinct coordinates of stripe `ℓ`, more than the `k_ℓ − 1`
//!   agreements two distinct codewords can have, so they determine the stripe and the statement.
//! * The **cohort construction** (the paper's 4.2, `n ≥ 94`): one codeword of length `m̂ ≤ 187` (a single
//!   cohort here, party `i` on coordinate `i`), each party authenticating exactly one byte.
//!
//! The guest statement [`attest`] verifies a whole qAttest: public input `q | M | n verification keys | q
//! party indices | END`, untrusted advice `q qShares | END`, one Keccak-256 digest of the public input back.
//! Every qShare walks its leanQOTS chains — 510 permutations for `d = 2`, 255 for `d = 1` — so a
//! 47-party striped attestation costs 23,970 Keccak ports and some two thousand field products, and a
//! 125-party cohort attestation 31,875 ports: one proof attests the whole quorum.
//!
//! The paper's profiles (its Table 2) as instantiated here:
//!
//! | profile | `n` (`f`) | codewords | per party `d` | quorum |
//! |---|---|---|---|---|
//! | [`STRIPED_70`] | 70 (23) | two stripes, 24 and 8 bytes, to length 70 | 2 | 47 |
//! | [`COHORT_187`] | 187 (62) | one 32-byte stripe to length 187 | 1 | 125 |
//!
//! Beyond the single codeword's 187-party bound, the paper's cohort partitioning (its Section 4.2) keeps
//! the codeword and qShare shapes fixed while the party count grows — [`cohorts::COHORTS_374`] (two
//! cohorts, `f = 124`, quorum 249) and [`cohorts::COHORTS_561`] (three cohorts, `f = 186`, quorum 373) —
//! and its Section 6, Construction 3, trades larger qShares for a small codeword on a ternary-tree
//! assignment — [`ternary::TERNARY_243`]: 243 parties, two parity bytes, `m̂ = 34`, `d = 12`, `f = 80`,
//! quorum 161.

pub mod cohorts;
pub mod gf256;
pub mod qots;
pub mod rs;
pub mod ternary;

pub use gf256::Field;
use qots::{Value, cut};

use crate::keccak::{Input, keccak256_prefix};
#[cfg(not(target_os = "none"))]
use alloc::vec::Vec;

/// A deterministic QUASI profile: the parties, the fault threshold, and the stripe split of the statement.
///
/// `stripes.len()` is the per-party byte count `d` (only `d ≤ 2` is instantiated; the paper's `d ≥ 3`
/// reverts to WOTS, future work here), each stripe is at most `f + 1` bytes and encodes to length `n`, and
/// the statement is `m = Σ stripes` bytes.
pub struct Profile {
    /// The parties, and the codeword length of every stripe.
    pub n: usize,
    /// The fault threshold: `n ≥ 3f + 1`, and a qAttest carries `2f + 1` qShares.
    pub f: usize,
    /// The stripe lengths, in statement order; also the bytes each party authenticates.
    pub stripes: &'static [usize],
}

impl Profile {
    /// The statement length in bytes.
    pub const fn m(&self) -> usize {
        let mut m = 0;
        let mut i = 0;
        while i < self.stripes.len() {
            m += self.stripes[i];
            i += 1;
        }
        m
    }

    /// The per-party byte count `d`, the stripe count.
    pub const fn d(&self) -> usize {
        self.stripes.len()
    }

    /// The quorum size `2f + 1`.
    pub const fn quorum(&self) -> usize {
        2 * self.f + 1
    }

    /// Whether the profile meets the constructions' requirements: `n ≥ 3f + 1`, stripes of at most `f + 1`
    /// bytes (the coverage lemma's hypothesis), `n ≤ 255` evaluation points, and `d ≤ 2` for leanQOTS.
    pub fn check(&self) -> bool {
        self.n >= 3 * self.f + 1
            && self.n <= 255
            && self.d() <= 2
            && self.stripes.iter().all(|&k| k >= 1 && k <= self.f + 1)
    }
}

/// The paper's headline striped profile: 70 parties, 23 faults, a 32-byte statement in two stripes (24 and
/// 8 bytes), two Reed–Solomon codewords of length 70, and every party authenticating two bytes.
pub const STRIPED_70: Profile = Profile {
    n: 70,
    f: 23,
    stripes: &[24, 8],
};

/// The paper's cohort profile at the 187-byte codeword: 187 parties, 62 faults, one 32-byte stripe to length
/// 187, and every party authenticating the single byte of its coordinate.
pub const COHORT_187: Profile = Profile {
    n: 187,
    f: 62,
    stripes: &[32],
};

/// The statement's codewords: each stripe of `statement` (the profile's split) encoded to length `n`, the
/// party-`p` authentication bytes at `codewords[stripe][p]`. The host signs with the same function the guest
/// verifies through, one source of truth for the assignment.
pub fn codewords(profile: &Profile, statement: &[u8]) -> [[u8; 255]; 2] {
    assert!(profile.check());
    assert_eq!(statement.len(), profile.m());
    let field = Field::new();
    let mut codewords = [[0u8; 255]; 2];
    let mut at = 0;
    for (stripe, &k) in profile.stripes.iter().enumerate() {
        rs::encode(&field, &statement[at..at + k], &mut codewords[stripe][..profile.n]);
        at += k;
    }
    codewords
}

/// Verifies a qAttest under the striped 70-party profile: [`attest`] with [`STRIPED_70`].
pub fn attest_striped_70(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    attest(claims, advice, &STRIPED_70)
}

/// Verifies a qAttest under the 187-party cohort profile: [`attest`] with [`COHORT_187`].
pub fn attest_cohort_187(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    attest(claims, advice, &COHORT_187)
}

/// The QUASI qVerify: a qAttest of exactly `2f + 1` distinct, sorted parties, every qShare a valid leanQOTS
/// signature of the party's assigned codeword bytes of the claimed statement, the digest of the public input
/// binding statement, keys, and quorum.
///
/// Public input: `q (one word) | M (padded to a word multiple) | n verification keys | q party indices | END`.
/// Untrusted advice: `q` qShares in party order, `chain_count(d)` values of three words each, then `END`.
pub fn attest(claims: &Input<'_>, advice: &Input<'_>, profile: &Profile) -> Option<[u8; 32]> {
    if !profile.check() || profile.d() == 0 {
        return None;
    }
    match profile.d() {
        2 => attest_quorum::<2, 3, 9>(claims, advice, profile),
        1 => attest_quorum::<1, 2, 6>(claims, advice, profile),
        _ => None,
    }
}

/// The qVerify core, `CHAINS` leanQOTS values a key and signature (`VK_WORDS` words each): reads and checks
/// the layout, re-encodes the statement, and walks every qShare's chains to its public key.
fn attest_quorum<const D: usize, const CHAINS: usize, const VK_WORDS: usize>(
    claims: &Input<'_>,
    advice: &Input<'_>,
    profile: &Profile,
) -> Option<[u8; 32]> {
    debug_assert!(VK_WORDS == 3 * CHAINS && D + 1 == CHAINS);
    let quorum = profile.quorum();
    let words = profile.m().div_ceil(8);
    let keys = 1 + words;
    let end_word = keys + VK_WORDS * profile.n + quorum;
    // The qAttest must hold exactly the quorum's count, and both streams must end.
    let count = usize::try_from(claims.lane(0)).ok()?;
    if count != quorum {
        return None;
    }
    crate::check_end(claims, end_word)?;
    crate::check_end(advice, VK_WORDS * quorum)?;
    // The statement, re-encoded: the codeword bytes the qShares authenticate.
    let statement = claims.bytes().get(8..8 + profile.m())?;
    let codewords = codewords(profile, statement);
    // Every qShare: its party's key and assigned bytes, its signature walked to the key.
    let mut previous = None;
    for k in 0..quorum {
        let party_word = keys + VK_WORDS * profile.n + k;
        let party = usize::try_from(claims.lane(8 * party_word)).ok()?;
        if party >= profile.n || previous.is_some_and(|p| party <= p) {
            return None;
        }
        previous = Some(party);
        let values: [u8; D] = core::array::from_fn(|stripe| codewords[stripe][party]);
        let (Some(key), Some(tau)) = (
            claims.array::<VK_WORDS>(keys + VK_WORDS * party),
            advice.array::<VK_WORDS>(VK_WORDS * k),
        ) else {
            return None;
        };
        let value = |words: &[u64; VK_WORDS], j| cut([words[3 * j], words[3 * j + 1], words[3 * j + 2]]);
        let pk: [Value; CHAINS] = core::array::from_fn(|j| value(key, j));
        let tau: [Value; CHAINS] = core::array::from_fn(|j| value(tau, j));
        if !qots::verify(&pk, &values, &tau) {
            return None;
        }
    }
    Some(keccak256_prefix(claims, 8 * end_word))
}

/// The public input of a qAttest: `q (one word) | M (padded to a word multiple) | n verification keys | q
/// party indices | END`. `keys` holds one [`qots::Signer`] per party (in party order), `quorum` the `2f + 1`
/// sorted party indices whose shares the attestation carries.
#[cfg(not(target_os = "none"))]
pub fn claims_bytes(
    profile: &Profile,
    statement: &[u8],
    keys: &[qots::Signer],
    quorum: &[usize],
) -> Vec<u8> {
    assert!(profile.check());
    assert_eq!(statement.len(), profile.m());
    assert_eq!(keys.len(), profile.n);
    assert_eq!(quorum.len(), profile.quorum());
    let chains = qots::chain_count(profile.d());
    let mut claims = Vec::with_capacity(8 * (2 + chains * profile.n + quorum.len() + 1));
    let word = |lane: u64, out: &mut Vec<u8>| out.extend_from_slice(&lane.to_le_bytes());
    word(profile.quorum() as u64, &mut claims);
    for chunk in statement.chunks(8) {
        let mut padded = [0u8; 8];
        padded[..chunk.len()].copy_from_slice(chunk);
        claims.extend_from_slice(&padded);
    }
    for key in keys {
        assert_eq!(key.pk.len(), chains);
        for value in &key.pk {
            word(value[0], &mut claims);
            word(value[1], &mut claims);
            word(value[2], &mut claims);
        }
    }
    let mut previous = None;
    for &party in quorum {
        assert!(party < profile.n);
        if let Some(p) = previous {
            assert!(party > p, "the quorum must be sorted and distinct");
        }
        previous = Some(party);
        word(party as u64, &mut claims);
    }
    word(crate::END, &mut claims);
    claims
}

/// One party's qShare on `statement`, the paper's qShareSign: the signer authenticates its assigned
/// codeword bytes, `chain_count(d)` values of three words. The host signs with the same [`codewords`] the
/// guest verifies through.
#[cfg(not(target_os = "none"))]
pub fn share_bytes(profile: &Profile, statement: &[u8], signer: &qots::Signer, party: usize) -> Vec<u8> {
    assert!(profile.check());
    assert_eq!(statement.len(), profile.m());
    let codewords = codewords(profile, statement);
    let values: Vec<u8> = (0..profile.d()).map(|stripe| codewords[stripe][party]).collect();
    let mut share = Vec::with_capacity(24 * qots::chain_count(profile.d()));
    for value in &signer.share(&values) {
        share.extend_from_slice(&value[0].to_le_bytes());
        share.extend_from_slice(&value[1].to_le_bytes());
        share.extend_from_slice(&value[2].to_le_bytes());
    }
    share
}

/// The public input and untrusted advice of a qAttest under one statement: [`claims_bytes`], and the
/// quorum's shares ([`share_bytes`]) in party order followed by [`crate::END`].
#[cfg(not(target_os = "none"))]
pub fn attest_inputs(
    profile: &Profile,
    statement: &[u8],
    keys: &[qots::Signer],
    quorum: &[usize],
) -> (Vec<u8>, Vec<u8>) {
    let claims = claims_bytes(profile, statement, keys, quorum);
    let mut advice = Vec::with_capacity(8 + 24 * qots::chain_count(profile.d()) * quorum.len());
    for &party in quorum {
        advice.extend_from_slice(&share_bytes(profile, statement, &keys[party], party));
    }
    advice.extend_from_slice(&crate::END.to_le_bytes());
    (claims, advice)
}
