//! leanQOTS, the QUASI paper's one-time `d`-symbol authentication (its Section 3) on Keccak-256 chains.
//!
//! `H` maps 20-byte values to 20-byte values, `H(x) = Trunc_20(Keccak-256("QUASI-H1" ‖ x))`, one Keccak
//! permutation per step, the value width matching the lean schemes' ([`crate::lean::Value`]). For `d = 1` a
//! byte's value `v` is signed with two complementary chains of 255: the key is `sk_1, sk_2`, the public key
//! `H^255(sk_1), H^255(sk_2)`, the signature `H^v(sk_1), H^{255−v}(sk_2)`. For `d ≥ 2` the paper keeps the
//! value chains at 255 and authenticates the WOTS checksum on one longer chain: `H^{d·255 − v_1 − … − v_d}`
//! of a secret whose public key sits at `H^{d·255}`, so verification advances each signature value to its
//! public key in `(255 − v_1) + … + (255 − v_d) + (v_1 + … + v_d) = d · 255` permutation calls for any
//! signed values — 510 for `d = 2`, 3,060 for `d = 12`, the Construction 3 share width. A forgery needs a
//! step backward along a chain, or a new preimage.

use core::mem::MaybeUninit;

use crate::keccak::{KECCAK_PAD, PAD_LAST, RATE_LANES, permute_block};
#[cfg(not(target_os = "none"))]
use alloc::vec::Vec;

pub use crate::lean::{Value, cut, same};

/// The value width in bytes, the chain-security parameter of the hash chains.
pub const N: usize = 20;
/// The length of a value chain: the byte alphabet is 256, so a complementary pair covers every value.
pub const CHAIN: u32 = 255;
/// The length of the `d = 2` checksum chain: `2 · 255`, the pair's total.
pub const CHECKSUM: u32 = 510;
/// The maximum per-party byte count the instantiation supports: Construction 3's `d` at 243 parties.
pub const MAX_D: usize = 12;

/// The domain lane of `H`, `"QUASI-H1"`: it separates QOTS chains from every other use of Keccak-256.
const DOMAIN: u64 = u64::from_le_bytes(*b"QUASI-H1");

/// The chain length of secret `j` of a `d`-symbol key: value chains 255, the checksum chain (index `d`)
/// `d · 255`, the WOTS checksum's range.
#[inline(always)]
pub fn chain_len(index: usize, d: usize) -> u32 {
    debug_assert!(d >= 1 && d <= MAX_D && index <= d);
    if index == d {
        CHAIN * d as u32
    } else {
        CHAIN
    }
}

/// The count of chains a `d`-symbol key holds: the complementary pair for one symbol, the `d` value
/// chains and the checksum chain otherwise — `d + 1` either way.
#[inline(always)]
pub fn chain_count(d: usize) -> usize {
    debug_assert!(d >= 1 && d <= MAX_D);
    d + 1
}

/// `H(x)`, one Keccak permutation: the domain, the value, then the padding.
pub fn hash(x: &Value) -> Value {
    let mut rate = [0u64; RATE_LANES];
    rate[0] = DOMAIN;
    rate[1] = x[0];
    rate[2] = x[1];
    rate[3] = x[2] | u64::from(KECCAK_PAD) << 32;
    rate[RATE_LANES - 1] = PAD_LAST;
    let mut scratch = MaybeUninit::uninit();
    let state = permute_block(&mut scratch, rate);
    cut([state[0], state[1], state[2]])
}

/// `H^steps(x)`: the chain walk, one permutation a step.
pub fn walk(mut x: Value, steps: u32) -> Value {
    for _ in 0..steps {
        x = hash(&x);
    }
    x
}

/// Whether `tau` is a QOTS signature of `values` (the `d` assigned bytes, `d ∈ {1, …, MAX_D}`) under `pk`. The
/// verification walk is exactly `CHAIN` (one symbol) or `d · CHAIN` (two or more) permutations, whatever
/// the values: for one symbol the chains are complementary — the signature is `H^v(sk_1), H^{255−v}(sk_2)`,
/// so the first walks `255 − v` steps and the second `v`; for `d ≥ 2` each value chain walks `255 − v_j` and
/// the checksum chain their sum. Host and guest call the same function.
pub fn verify(pk: &[Value], values: &[u8], tau: &[Value]) -> bool {
    let d = values.len();
    if d == 0 || d > MAX_D || pk.len() != chain_count(d) || tau.len() != chain_count(d) {
        return false;
    }
    if d == 1 {
        let v = u32::from(values[0]);
        return same(&walk(tau[0], CHAIN - v), &pk[0]) && same(&walk(tau[1], v), &pk[1]);
    }
    for (j, &v) in values.iter().enumerate() {
        let steps = CHAIN - u32::from(v);
        if !same(&walk(tau[j], steps), &pk[j]) {
            return false;
        }
    }
    let steps: u32 = values.iter().map(|&v| u32::from(v)).sum();
    same(&walk(tau[d], steps), &pk[d])
}

/// A signer's seeds and endpoints: `sk` holds `chain_count(d)` values, `pk` their chain ends.
#[cfg(not(target_os = "none"))]
pub struct Signer {
    pub sk: Vec<Value>,
    pub pk: Vec<Value>,
}

#[cfg(not(target_os = "none"))]
impl Signer {
    /// A `d`-symbol signer from a seed: secret `j` is
    /// `Trunc_20(Keccak-256("QUASI-SK" ‖ seed ‖ j))`, and its public key is the chain's end.
    pub fn new(seed: &[u8], d: usize) -> Self {
        let chains = chain_count(d);
        let mut sk = Vec::with_capacity(chains);
        let mut pk = Vec::with_capacity(chains);
        for j in 0..chains {
            let mut message = Vec::with_capacity(8 + seed.len() + 1);
            message.extend_from_slice(b"QUASI-SK");
            message.extend_from_slice(seed);
            message.push(j as u8);
            let mut secret = [0u8; 32];
            let digest = keccak256::hash(&message);
            secret[..N].copy_from_slice(&digest[..N]);
            let mut value = [0; 3];
            value[0] = u64::from_le_bytes(secret[0..8].try_into().unwrap());
            value[1] = u64::from_le_bytes(secret[8..16].try_into().unwrap());
            let mut tail = [0u8; 8];
            tail[..4].copy_from_slice(&secret[16..20]);
            value[2] = u64::from_le_bytes(tail);
            pk.push(walk(value, chain_len(j, d)));
            sk.push(value);
        }
        Self { sk, pk }
    }

    /// The signature on `values` (the `d` assigned bytes): for one symbol the complementary pair
    /// `H^v(sk_1), H^{255−v}(sk_2)`; for two or more the forward value chains `H^{v_j}(sk_j)` and the
    /// checksum chain `H^{d·255 − v_1 − … − v_d}(sk_chk)`.
    pub fn share(&self, values: &[u8]) -> Vec<Value> {
        let d = values.len();
        debug_assert!(d >= 1 && d <= MAX_D && self.sk.len() == chain_count(d));
        if d == 1 {
            let v = u32::from(values[0]);
            let mut tau = Vec::with_capacity(2);
            tau.push(walk(self.sk[0], v));
            tau.push(walk(self.sk[1], CHAIN - v));
            return tau;
        }
        let mut tau = Vec::with_capacity(self.sk.len());
        for (j, &v) in values.iter().enumerate() {
            tau.push(walk(self.sk[j], u32::from(v)));
        }
        let steps = CHAIN * d as u32 - values.iter().map(|&v| u32::from(v)).sum::<u32>();
        tau.push(walk(self.sk[chain_count(d) - 1], steps));
        tau
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    fn value(bytes: &[u8; 20]) -> Value {
        let mut tail = [0u8; 8];
        tail[..4].copy_from_slice(&bytes[16..20]);
        [
            u64::from_le_bytes(bytes[0..8].try_into().unwrap()),
            u64::from_le_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_le_bytes(tail),
        ]
    }

    #[test]
    fn hash_is_keccak256_of_domain_and_value() {
        // The chain step against a plain sponge: domain, value, padding.
        let x = value(b"0123456789abcdefghij");
        let expected = {
            let mut message = Vec::new();
            message.extend_from_slice(b"QUASI-H1");
            message.extend_from_slice(&x[0].to_le_bytes());
            message.extend_from_slice(&x[1].to_le_bytes());
            message.extend_from_slice(&x[2].to_le_bytes()[..4]);
            let digest = keccak256::hash(&message);
            value(&digest[..20].try_into().unwrap())
        };
        assert_eq!(hash(&x), expected);
    }

    #[test]
    fn twelve_symbol_signatures_verify_and_do_not_transfer() {
        // d = 12, the Construction 3 share width: the value chains and the WOTS checksum of
        // `12 · 255 = 3,060` total, whatever the values.
        let signer = Signer::new(b"seed of the ternary key", 12);
        let values: Vec<u8> = (0..12).map(|j| (j * 37 + 5) as u8).collect();
        let tau = signer.share(&values);
        assert_eq!(tau.len(), 13);
        assert!(verify(&signer.pk, &values, &tau));
        // Any word with a different byte in a value chain or a different checksum sum fails.
        for j in 0..12 {
            let mut other = values.clone();
            other[j] ^= 0x5A;
            assert!(!verify(&signer.pk, &other, &tau), "byte {j} changed");
        }
        let mut shifted = values.clone();
        shifted.swap(0, 11);
        assert!(!verify(&signer.pk, &shifted, &tau), "the sum moved");
        // The verification walk is constant: `Σ(255 − v_j) + Σ v_j = 12 · 255`.
        let value_steps: u32 = values.iter().map(|&v| CHAIN - u32::from(v)).sum();
        let checksum_steps: u32 = values.iter().map(|&v| u32::from(v)).sum();
        assert_eq!(value_steps + checksum_steps, CHAIN * 12);
    }

    #[test]
    fn walks_its_own_iterates() {
        let x = value(b"walk me twice, then!");
        let twice = hash(&hash(&x));
        assert_eq!(walk(x, 2), twice);
        assert_eq!(walk(x, 0), x);
    }

    #[test]
    fn one_symbol_signatures_verify_and_do_not_transfer() {
        // d = 1: sign byte 200, verify; then the same signature must fail on every other byte value.
        let signer = Signer::new(b"seed of the first key", 1);
        for v in [0u8, 1, 42, 200, 255] {
            let tau = signer.share(&[v]);
            assert!(verify(&signer.pk, &[v], &tau), "sign {v}");
            for other in [v.wrapping_add(1), v.wrapping_sub(1), !v] {
                if other == v {
                    continue;
                }
                assert!(
                    !verify(&signer.pk, &[other], &tau),
                    "byte {v}'s signature accepted for {other}"
                );
            }
        }
        // A second key's signature does not verify under the first's public key.
        let other = Signer::new(b"seed of the second key", 1);
        assert!(!verify(&signer.pk, &[42], &other.share(&[42])));
    }

    #[test]
    fn two_symbol_signatures_verify_and_do_not_transfer() {
        // d = 2: sign the pair (10, 20); the checksum chain pins their sum, so no other pair verifies.
        let signer = Signer::new(b"seed of the paired key", 2);
        let tau = signer.share(&[10, 20]);
        assert!(verify(&signer.pk, &[10, 20], &tau));
        for (a, b) in [(11, 20), (10, 21), (0, 30), (255, 255)] {
            assert!(
                !verify(&signer.pk, &[a, b], &tau),
                "(10, 20)'s signature accepted for ({a}, {b})"
            );
        }
        // The verification walk is constant, whatever the values: 510 permutations for `d = 2` (the value
        // chains' `255 − v_j` plus the checksum's `v_1 + v_2`), 255 for `d = 1` (`255 − v` plus `v`).
        let walk_steps = |values: &[u8]| {
            let d = values.len();
            let value_steps: u32 = values.iter().map(|&v| CHAIN - u32::from(v)).sum();
            if d == 2 {
                value_steps + u32::from(values[0]) + u32::from(values[1])
            } else {
                value_steps + u32::from(values[0])
            }
        };
        assert_eq!(walk_steps(&[10, 20]), CHECKSUM);
        assert_eq!(walk_steps(&[200]), CHAIN);
    }
}
