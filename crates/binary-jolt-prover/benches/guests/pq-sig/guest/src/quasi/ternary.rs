//! Construction 3, the paper's Section 6: a small codeword on a ternary-tree assignment.
//!
//! `n₀ = 3^r` parties carry labels `x ∈ F₃^r`; `L` levels carry linear forms
//! `z_ℓ(x) = ⟨v_ℓ, x⟩ mod 3` whose vectors are independent in threes — an orthogonal array of
//! strength three (the paper's Lemmas 6 and 7). Compact labels take `v_ℓ = (1, b_ℓ)` with `b_ℓ`
//! the binary expansion of `ℓ − 1`, so `L ≤ 2^{r−1}` levels fit `n₀ = 3^r` parties; tree labels
//! take the unit vectors, `L = r`.
//!
//! Codeword coordinate `k` of the length-`m̂ = m + 2e` Reed–Solomon codeword belongs to group
//! `G_{j(k)}^{ℓ(k)}` with `j(k) = (k − 1) mod 3` and `ℓ(k) = 1 + (⌊(k − 1)/3⌋ mod L)`; party
//! `x` authenticates exactly the coordinates of the groups its digits select — one per complete
//! coordinate triplet, at most `d = ⌈m̂/3⌉` bytes, padded with a repeat of the first coordinate
//! (the paper's `a_i`). Any `f + 1` parties avoid at most two cohorts (the paper's Lemma 8, via
//! the orthogonal array), so leave at most `2e` holes, under the `m̂ − m + 1` minimum distance:
//! the paper's Theorem 9.
//!
//! The paper's instance ([`TERNARY_243`]): compact labels `r = 5`, `L = 12`, `m = 32`, `e = 1`
//! — 243 parties, `m̂ = 34`, `d = 12`, `f = 80`, quorum 161; 81 parties authenticate 12
//! coordinates and 162 authenticate 11; each coordinate is authenticated by one cohort of 81.

use super::qots::{Value, cut};
use super::rs;
use crate::keccak::{Input, keccak256_prefix};
#[cfg(not(target_os = "none"))]
use alloc::vec::Vec;

/// The label width the instantiation supports: `r ≤ 5` (243 parties), `[u8; 5]` digits.
pub const MAX_R: usize = 5;

/// How a level's linear form reads the label.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Labels {
    /// Tree labels: `v_ℓ` the `ℓ`-th unit vector, `z_ℓ(x) = x_ℓ`, levels `L = r`.
    Tree,
    /// Compact labels: `v_ℓ = (1, b_ℓ)` with `b_ℓ` the binary expansion of `ℓ − 1`,
    /// `z_ℓ(x) = x_1 + Σ_s b_{ℓ,s} x_{s+1}`, levels `L ≤ 2^{r−1}`.
    Compact,
}

/// A deterministic Construction 3 profile: the labels, the levels, the parity and the statement.
pub struct Ternary {
    /// The label digits `r`: `3^r` parties.
    pub r: usize,
    /// The levels `L`, each a linear form over `F₃^r`.
    pub levels: usize,
    /// The statement length `m` in bytes.
    pub m: usize,
    /// The parity symbols `e`: the codeword grows by `2e` (the paper's Theorem 9 choice is
    /// `e = ⌈m / (3L − 2)⌉`, which [`check`](Self::check) requires).
    pub e: usize,
    /// The label kind, which fixes the linear forms.
    pub labels: Labels,
}

impl Ternary {
    /// The parties, `3^r`.
    pub const fn n(&self) -> usize {
        let mut n = 1;
        let mut i = 0;
        while i < self.r {
            n *= 3;
            i += 1;
        }
        n
    }

    /// The codeword length `m̂ = m + 2e`.
    pub const fn m_hat(&self) -> usize {
        self.m + 2 * self.e
    }

    /// The per-party byte count `d = ⌈m̂ / 3⌉`.
    pub const fn d(&self) -> usize {
        Self::m_hat_of(self.m, self.e).div_ceil(3)
    }

    /// The fault threshold `f = n/3 − 1` (the paper's choice at `n = n₀`).
    pub const fn f(&self) -> usize {
        Self::n_of(self.r) / 3 - 1
    }

    /// The quorum size `2f + 1`.
    pub const fn quorum(&self) -> usize {
        2 * Self::f_of(self.r) + 1
    }

    const fn n_of(r: usize) -> usize {
        let mut n = 1;
        let mut i = 0;
        while i < r {
            n *= 3;
            i += 1;
        }
        n
    }

    const fn f_of(r: usize) -> usize {
        Self::n_of(r) / 3 - 1
    }

    const fn m_hat_of(m: usize, e: usize) -> usize {
        m + 2 * e
    }

    /// The parity count the paper's Theorem 9 fixes: `e = ⌈m / (3L − 2)⌉`.
    const fn paper_e(&self) -> usize {
        self.m.div_ceil(3 * self.levels - 2)
    }

    /// Whether the profile meets the construction's requirements: the paper's Theorem 9 at
    /// `n = n₀` — `n ≥ 3f + 1` with `f = n₀/3 − 1`; `f + 1 > 8n₀/27`; the label kinds' level
    /// bounds; `m̂ ≤ 255` evaluation points; `d ≤ MAX_D` for leanQOTS; and `e` the theorem's
    /// choice, the tight one the coverage argument needs.
    pub fn check(&self) -> bool {
        let n = self.n();
        let labels_ok = match self.labels {
            Labels::Tree => self.levels == self.r,
            Labels::Compact => self.levels >= 1 && self.levels <= 1usize << (self.r - 1),
        };
        labels_ok
            && self.r >= 1
            && self.r <= MAX_R
            && self.levels >= 1
            && self.m >= 1
            && self.e == self.paper_e()
            && self.d() <= super::qots::MAX_D
            && self.m_hat() <= 255
            && self.f() + 1 > 8 * n / 27
            && n >= 3 * self.f() + 1
    }
}

/// The paper's instance: compact labels `r = 5`, `L = 12`, a 32-byte statement, `e = 1` — 243
/// parties, the 34-byte codeword, `d = 12` bytes a party, `f = 80`, quorum 161.
pub const TERNARY_243: Ternary = Ternary {
    r: 5,
    levels: 12,
    m: 32,
    e: 1,
    labels: Labels::Compact,
};

/// The party's label, `r` ternary digits little endian: party `i`'s digit `s` is `(i / 3^s) mod 3`.
#[inline(always)]
pub fn label(profile: &Ternary, party: usize) -> [u8; MAX_R] {
    debug_assert!(party < profile.n());
    let mut digits = [0u8; MAX_R];
    let mut rest = party;
    for digit in &mut digits[..profile.r] {
        *digit = (rest % 3) as u8;
        rest /= 3;
    }
    digits
}

/// Level `ℓ`'s digit for label `x`: `⟨v_ℓ, x⟩ mod 3`.
#[inline(always)]
pub fn z(profile: &Ternary, level: usize, x: &[u8; MAX_R]) -> u8 {
    debug_assert!(level < profile.levels);
    match profile.labels {
        // The `ℓ`-th unit vector: `x_{ℓ+1}`.
        Labels::Tree => x[level],
        // `v_ℓ = (1, b_ℓ)`, `b_ℓ` the binary expansion of `ℓ`: `x_1 + Σ_s bit(ℓ, s) x_{s+1}`.
        Labels::Compact => {
            let mut acc = x[0];
            let mut bits = level;
            for s in 1..profile.r {
                acc += ((bits & 1) as u8) * x[s];
                bits >>= 1;
            }
            acc % 3
        }
    }
}

/// Coordinate `k`'s group `(level, digit)`: `j = k mod 3`, `ℓ = (k / 3) mod L` (0-indexed).
#[inline(always)]
pub fn group(profile: &Ternary, k: usize) -> (usize, u8) {
    debug_assert!(k < profile.m_hat());
    ((k / 3) % profile.levels, (k % 3) as u8)
}

/// The codeword coordinates party `x` authenticates, increasing, padded to `d` with a repeat of
/// the first (the paper's `a_i`): one per complete coordinate triplet, at most one from the
/// final incomplete one.
pub fn assigned(profile: &Ternary, party: usize) -> [u8; super::qots::MAX_D] {
    debug_assert!(profile.check());
    let x = label(profile, party);
    let mut count = 0;
    let mut out = [0u8; super::qots::MAX_D];
    for k in 0..profile.m_hat() {
        let (level, digit) = group(profile, k);
        if z(profile, level, &x) == digit {
            out[count] = k as u8;
            count += 1;
        }
    }
    debug_assert!(count == profile.m_hat() / 3 || count == profile.d());
    // The paper's padding: parties short of `d` repeat their first coordinate.
    for slot in count..profile.d() {
        out[slot] = out[0];
    }
    out
}

/// The statement's codeword: the `m̂` bytes the qShares authenticate, the host signing and the
/// guest verifying through one function.
pub fn codeword(profile: &Ternary, statement: &[u8]) -> [u8; 255] {
    debug_assert!(profile.check());
    debug_assert_eq!(statement.len(), profile.m);
    let field = super::gf256::Field::new();
    let mut out = [0u8; 255];
    rs::encode(&field, statement, &mut out[..profile.m_hat()]);
    out
}

/// The `d` codeword bytes party `party` authenticates, the paper's `a_i(M)`.
pub fn values(profile: &Ternary, codeword: &[u8; 255], party: usize) -> [u8; super::qots::MAX_D] {
    let assigned = assigned(profile, party);
    core::array::from_fn(|u| codeword[usize::from(assigned[u])])
}

/// Verifies a qAttest under the paper's 243-party instance: [`attest_ternary`] with [`TERNARY_243`].
pub fn attest_ternary_243(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    attest_ternary::<12, 13, 39>(claims, advice, &TERNARY_243)
}

/// The Construction 3 qVerify: a qAttest of exactly `2f + 1` distinct, sorted parties, every
/// qShare a valid leanQOTS signature of the party's assigned codeword bytes of the claimed
/// statement, the digest of the public input binding statement, keys and quorum.
///
/// Public input: `q (one word) | M (padded to a word multiple) | n verification keys | q party
/// indices | END`. Untrusted advice: `q` qShares in party order, `chain_count(d)` values of
/// three words each, then `END`.
pub fn attest_ternary<const D: usize, const CHAINS: usize, const VK_WORDS: usize>(
    claims: &Input<'_>,
    advice: &Input<'_>,
    profile: &Ternary,
) -> Option<[u8; 32]> {
    if !profile.check() || D != profile.d() || CHAINS != D + 1 || VK_WORDS != 3 * CHAINS {
        return None;
    }
    let quorum = profile.quorum();
    let words = profile.m.div_ceil(8);
    let keys = 1 + words;
    let end_word = keys + VK_WORDS * profile.n() + quorum;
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
        let party_word = keys + VK_WORDS * profile.n() + k;
        let party = usize::try_from(claims.lane(8 * party_word)).ok()?;
        if party >= profile.n() || previous.is_some_and(|p| party <= p) {
            return None;
        }
        previous = Some(party);
        let word = values(profile, &codeword, party);
        let (Some(key), Some(tau)) = (
            claims.array::<VK_WORDS>(keys + VK_WORDS * party),
            advice.array::<VK_WORDS>(VK_WORDS * k),
        ) else {
            return None;
        };
        let value = |words: &[u64; VK_WORDS], j| cut([words[3 * j], words[3 * j + 1], words[3 * j + 2]]);
        let pk: [Value; CHAINS] = core::array::from_fn(|j| value(key, j));
        let tau: [Value; CHAINS] = core::array::from_fn(|j| value(tau, j));
        if !super::qots::verify(&pk, &word[..D], &tau) {
            return None;
        }
    }
    Some(keccak256_prefix(claims, 8 * end_word))
}

/// The public input of a Construction 3 qAttest: `q (one word) | M (padded to a word multiple) |
/// n verification keys | q party indices | END`. `keys` holds one [`qots::Signer`] per party (in
/// party order), `quorum` the `2f + 1` sorted party indices whose shares the attestation carries.
#[cfg(not(target_os = "none"))]
pub fn claims_bytes(
    profile: &Ternary,
    statement: &[u8],
    keys: &[super::qots::Signer],
    quorum: &[usize],
) -> Vec<u8> {
    assert!(profile.check());
    assert_eq!(statement.len(), profile.m);
    assert_eq!(keys.len(), profile.n());
    assert_eq!(quorum.len(), profile.quorum());
    let chains = super::qots::chain_count(profile.d());
    let mut claims = Vec::with_capacity(8 * (2 + chains * profile.n() + quorum.len() + 1));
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
        assert!(party < profile.n());
        if let Some(p) = previous {
            assert!(party > p, "the quorum must be sorted and distinct");
        }
        previous = Some(party);
        word(party as u64, &mut claims);
    }
    word(crate::END, &mut claims);
    claims
}

/// One party's qShare, the paper's qShareSign: the party authenticates its assigned codeword
/// bytes, `chain_count(d)` values of three words.
#[cfg(not(target_os = "none"))]
pub fn share_bytes(
    profile: &Ternary,
    codeword: &[u8; 255],
    signer: &super::qots::Signer,
    party: usize,
) -> Vec<u8> {
    let word: [u8; super::qots::MAX_D] = values(profile, codeword, party);
    let share = signer.share(&word[..profile.d()]);
    let mut out = Vec::with_capacity(24 * share.len());
    for value in &share {
        out.extend_from_slice(&value[0].to_le_bytes());
        out.extend_from_slice(&value[1].to_le_bytes());
        out.extend_from_slice(&value[2].to_le_bytes());
    }
    out
}

/// The public input and untrusted advice of a Construction 3 qAttest under one statement.
#[cfg(not(target_os = "none"))]
pub fn attest_inputs(
    profile: &Ternary,
    statement: &[u8],
    keys: &[super::qots::Signer],
    quorum: &[usize],
) -> (Vec<u8>, Vec<u8>) {
    let claims = claims_bytes(profile, statement, keys, quorum);
    let codeword = codeword(profile, statement);
    let mut advice = Vec::with_capacity(8 + 24 * super::qots::chain_count(profile.d()) * quorum.len());
    for &party in quorum {
        advice.extend_from_slice(&share_bytes(profile, &codeword, &keys[party], party));
    }
    advice.extend_from_slice(&crate::END.to_le_bytes());
    (claims, advice)
}
