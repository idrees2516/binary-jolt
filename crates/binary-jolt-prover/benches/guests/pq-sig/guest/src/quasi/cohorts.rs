//! The multi-cohort construction, the paper's Section 4.2 for `n ≥ 94` parties: the codeword
//! length stays bounded by 187 whatever `n` grows to, through cohort partitioning.
//!
//! `K = ⌈n / m̂⌉` cohorts of at most `m̂` parties each (contiguous party blocks), one shared
//! Reed–Solomon codeword of length `m̂` of the `m`-byte statement, party `i` in block `g` on
//! coordinate `i mod s` (`s` the block size), distinct within its cohort, so each coordinate is
//! authenticated by at most `K` parties overall. Any set of `f + 1` parties spans at least
//! `⌈(f + 1) / K⌉ ≥ m` distinct coordinates — some cohort holds that many of them, and within a
//! cohort the coordinates are distinct — leaving at most `m̂ − m` holes, under the codeword's
//! `m̂ − m + 1` minimum distance: the paper's coverage lemma.
//!
//! The codeword and qShare shapes stay fixed at the [`COHORT_187`] values — one byte a party,
//! `d = 1` — while the party count grows past the single cohort's 187: [`COHORTS_374`] (two
//! cohorts of 187) and [`COHORTS_561`] (three), the profiles the single-codeword bound leaves
//! room for.

use super::qots::{Value, cut};
use super::rs;
use crate::keccak::{Input, keccak256_prefix};
#[cfg(not(target_os = "none"))]
use alloc::vec::Vec;

/// The codeword length ceiling: the byte alphabet's Reed–Solomon needs at most 255 evaluation
/// points, and the paper's cohort bound is `m̂ ≤ 187` for a 32-byte statement.
pub const MAX_M_HAT: usize = 187;

/// A deterministic multi-cohort profile: parties, faults, statement and the shared codeword.
pub struct Cohorts {
    /// The parties, split into `⌈n / m̂⌉` cohorts.
    pub n: usize,
    /// The fault threshold: `n ≥ 3f + 1`, and a qAttest carries `2f + 1` qShares.
    pub f: usize,
    /// The statement length in bytes.
    pub m: usize,
    /// The shared codeword length: `m ≤ m̂ ≤ 187`.
    pub m_hat: usize,
}

impl Cohorts {
    /// The quorum size `2f + 1`.
    pub const fn quorum(&self) -> usize {
        2 * self.f + 1
    }

    /// The cohort count `K = ⌈n / m̂⌉`.
    pub const fn cohorts(&self) -> usize {
        Self::cohorts_of(self.n, self.m_hat)
    }

    const fn cohorts_of(n: usize, m_hat: usize) -> usize {
        (n + m_hat - 1) / m_hat
    }

    /// Each cohort's party block size `s = ⌈n / K⌉ ≤ m̂`, contiguous blocks of parties.
    pub const fn block(&self) -> usize {
        (self.n + self.cohorts() - 1) / self.cohorts()
    }

    /// Party `i`'s cohort `i / s` and codeword coordinate `i mod s`, distinct within the cohort.
    pub const fn assignment(&self, party: usize) -> (usize, usize) {
        (party / self.block(), party % self.block())
    }

    /// The codeword coordinates a set of parties covers, the coverage lemma's left side: some
    /// cohort holds at least `⌈|H| / K⌉` of them, on distinct coordinates.
    pub fn covered(&self, parties: &[usize]) -> usize {
        let mut per_cohort = [0usize; MAX_M_HAT];
        let mut covered = 0;
        for &party in parties {
            let (cohort, _) = self.assignment(party);
            per_cohort[cohort] += 1;
            covered = covered.max(per_cohort[cohort]);
        }
        covered
    }

    /// Whether the profile meets the construction's requirements: `n ≥ 3f + 1`; `m ≤ m̂ ≤ 187`;
    /// `n ≤ K · m̂` (each party a coordinate); and the coverage lemma's `f + 1 > (m − 1) K`,
    /// which gives `⌈(f + 1) / K⌉ ≥ m` distinct coordinates for every set of `f + 1` parties.
    pub fn check(&self) -> bool {
        let cohorts = self.cohorts();
        self.n >= 3 * self.f + 1
            && self.m >= 1
            && self.m <= self.m_hat
            && self.m_hat <= MAX_M_HAT
            && self.n <= cohorts * self.m_hat
            && self.f + 1 > (self.m - 1) * cohorts
            && (self.f + 1).div_ceil(cohorts) >= self.m
    }
}

/// Two cohorts of 187: 374 parties, `f = 124`, quorum 249, the 32-byte statement on the
/// 187-byte codeword, one byte a party.
pub const COHORTS_374: Cohorts = Cohorts {
    n: 374,
    f: 124,
    m: 32,
    m_hat: 187,
};

/// Three cohorts of 187: 561 parties, `f = 186`, quorum 373, the same codeword and share shape.
pub const COHORTS_561: Cohorts = Cohorts {
    n: 561,
    f: 186,
    m: 32,
    m_hat: 187,
};

/// The statement's codeword: the shared `m̂` bytes every party's qShare reads its coordinate of.
pub fn codeword(profile: &Cohorts, statement: &[u8]) -> [u8; 255] {
    debug_assert!(profile.check());
    debug_assert_eq!(statement.len(), profile.m);
    let field = super::gf256::Field::new();
    let mut out = [0u8; 255];
    rs::encode(&field, statement, &mut out[..profile.m_hat]);
    out
}

/// The byte party `i` authenticates: the codeword at its coordinate, `d = 1`.
#[inline(always)]
pub fn value(profile: &Cohorts, codeword: &[u8; 255], party: usize) -> u8 {
    let (_, coordinate) = profile.assignment(party);
    codeword[coordinate]
}

/// Verifies a qAttest under the 374-party profile: [`attest_cohorts`] with [`COHORTS_374`].
pub fn attest_cohorts_374(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    attest_cohorts::<2, 6>(claims, advice, &COHORTS_374)
}

/// Verifies a qAttest under the 561-party profile: [`attest_cohorts`] with [`COHORTS_561`].
pub fn attest_cohorts_561(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    attest_cohorts::<2, 6>(claims, advice, &COHORTS_561)
}

/// The multi-cohort qVerify: a qAttest of exactly `2f + 1` distinct, sorted parties, every
/// qShare a valid leanQOTS signature of the party's codeword byte of the claimed statement.
///
/// Public input: `q (one word) | M (padded to a word multiple) | n verification keys | q party
/// indices | END`. Untrusted advice: `q` qShares in party order, two values of three words
/// each, then `END`.
pub fn attest_cohorts<const CHAINS: usize, const VK_WORDS: usize>(
    claims: &Input<'_>,
    advice: &Input<'_>,
    profile: &Cohorts,
) -> Option<[u8; 32]> {
    if !profile.check() || CHAINS != 2 || VK_WORDS != 6 {
        return None;
    }
    let quorum = profile.quorum();
    let words = profile.m.div_ceil(8);
    let keys = 1 + words;
    let end_word = keys + VK_WORDS * profile.n + quorum;
    let count = usize::try_from(claims.lane(0)).ok()?;
    if count != quorum {
        return None;
    }
    crate::check_end(claims, end_word)?;
    crate::check_end(advice, VK_WORDS * quorum)?;
    let statement = claims.bytes().get(8..8 + profile.m)?;
    let codeword = codeword(profile, statement);
    let mut previous = None;
    for k in 0..quorum {
        let party_word = keys + VK_WORDS * profile.n + k;
        let party = usize::try_from(claims.lane(8 * party_word)).ok()?;
        if party >= profile.n || previous.is_some_and(|p| party <= p) {
            return None;
        }
        previous = Some(party);
        let word = [value(profile, &codeword, party)];
        let (Some(key), Some(tau)) = (
            claims.array::<VK_WORDS>(keys + VK_WORDS * party),
            advice.array::<VK_WORDS>(VK_WORDS * k),
        ) else {
            return None;
        };
        let value = |words: &[u64; VK_WORDS], j| cut([words[3 * j], words[3 * j + 1], words[3 * j + 2]]);
        let pk: [Value; CHAINS] = core::array::from_fn(|j| value(key, j));
        let tau: [Value; CHAINS] = core::array::from_fn(|j| value(tau, j));
        if !super::qots::verify(&pk, &word, &tau) {
            return None;
        }
    }
    Some(keccak256_prefix(claims, 8 * end_word))
}

/// The public input of a multi-cohort qAttest: `q (one word) | M (padded to a word multiple) |
/// n verification keys | q party indices | END`, in the single-codeword cohort layout.
#[cfg(not(target_os = "none"))]
pub fn claims_bytes(
    profile: &Cohorts,
    statement: &[u8],
    keys: &[super::qots::Signer],
    quorum: &[usize],
) -> Vec<u8> {
    assert!(profile.check());
    assert_eq!(statement.len(), profile.m);
    assert_eq!(keys.len(), profile.n);
    assert_eq!(quorum.len(), profile.quorum());
    let mut claims = Vec::with_capacity(8 * (2 + 2 * profile.n + quorum.len() + 1));
    let word = |lane: u64, out: &mut Vec<u8>| out.extend_from_slice(&lane.to_le_bytes());
    word(profile.quorum() as u64, &mut claims);
    for chunk in statement.chunks(8) {
        let mut padded = [0u8; 8];
        padded[..chunk.len()].copy_from_slice(chunk);
        claims.extend_from_slice(&padded);
    }
    for key in keys {
        assert_eq!(key.pk.len(), 2);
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

/// One party's qShare: the single codeword byte, the paper's `d = 1` contribution.
#[cfg(not(target_os = "none"))]
pub fn share_bytes(
    profile: &Cohorts,
    codeword: &[u8; 255],
    signer: &super::qots::Signer,
    party: usize,
) -> Vec<u8> {
    let share = signer.share(&[value(profile, codeword, party)]);
    let mut out = Vec::with_capacity(24 * share.len());
    for value in &share {
        out.extend_from_slice(&value[0].to_le_bytes());
        out.extend_from_slice(&value[1].to_le_bytes());
        out.extend_from_slice(&value[2].to_le_bytes());
    }
    out
}

/// The public input and untrusted advice of a multi-cohort qAttest under one statement.
#[cfg(not(target_os = "none"))]
pub fn attest_inputs(
    profile: &Cohorts,
    statement: &[u8],
    keys: &[super::qots::Signer],
    quorum: &[usize],
) -> (Vec<u8>, Vec<u8>) {
    let claims = claims_bytes(profile, statement, keys, quorum);
    let codeword = codeword(profile, statement);
    let mut advice = Vec::with_capacity(8 + 48 * quorum.len());
    for &party in quorum {
        advice.extend_from_slice(&share_bytes(profile, &codeword, &keys[party], party));
    }
    advice.extend_from_slice(&crate::END.to_le_bytes());
    (claims, advice)
}
