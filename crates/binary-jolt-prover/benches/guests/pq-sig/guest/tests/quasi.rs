//! QUASI against the paper's guarantees: a quorum attests, mutations do not verify, and no coalition of `f`
//! corrupt parties can shift an attestation to a statement the honest majority never signed (weak-`f`
//! unforgeability, the paper's Theorem 4 with its coverage lemmas).

use pq_sig_guest::keccak::{Input, padded_words};
use pq_sig_guest::quasi::{
    self, Profile, STRIPED_70, attest, attest_cohort_187, attest_inputs, attest_striped_70, qots,
};
use rand::{Rng, SeedableRng, rngs::StdRng};

/// A 10-party profile in the striped construction's shape: `n = 3f + 1`, two four-byte stripes (a
/// one-word statement), quorum 7. The coverage lemma's numbers: `E(H) = n − f − 1 = 6 < D_min = 7`.
const MINI: Profile = Profile {
    n: 10,
    f: 3,
    stripes: &[4, 4],
};

fn view(input: &[u8]) -> Input<'static> {
    let words = Vec::leak(padded_words(input));
    Input::new(words, input.len()).expect("padded")
}

/// One signer per party, deterministic seeds, the first `2f + 1` parties as the quorum.
struct Fixture {
    profile: &'static Profile,
    keys: Vec<qots::Signer>,
    input: Vec<u8>,
    advice: Vec<u8>,
    digest: [u8; 32],
}

fn fixture(profile: &'static Profile, statement: &[u8]) -> Fixture {
    let keys: Vec<_> = (0..profile.n)
        .map(|party| {
            let mut message = b"QUASI-test-party".to_vec();
            message.extend_from_slice(&(party as u64).to_le_bytes());
            let digest = keccak256::hash(&message);
            qots::Signer::new(&digest[..20], profile.d())
        })
        .collect();
    let quorum: Vec<usize> = (0..profile.quorum()).collect();
    let (input, advice) = attest_inputs(profile, statement, &keys, &quorum);
    let digest = keccak256::hash(&input[..input.len() - 8]);
    Fixture {
        profile,
        keys,
        input,
        advice,
        digest,
    }
}

impl Fixture {
    /// The guest's verdict on the fixture's own input and advice.
    fn attest(&self) -> Option<[u8; 32]> {
        attest(&view(&self.input), &view(&self.advice), self.profile)
    }
}

fn statement_32() -> Vec<u8> {
    (0..32).map(|i| (i * 17 + 5) as u8).collect()
}

#[test]
fn a_quorum_of_47_attests_two_bytes_each() {
    let fixed = fixture(&STRIPED_70, &statement_32());
    assert_eq!(fixed.attest(), Some(fixed.digest));
    // The public wrappers select the same profile.
    assert_eq!(
        attest_striped_70(&view(&fixed.input), &view(&fixed.advice)),
        Some(fixed.digest)
    );
    // The per-party reduction the paper headlines: 70 parties, 23 faults, two bytes a party.
    assert_eq!(STRIPED_70.d(), 2);
    assert_eq!(STRIPED_70.quorum(), 47);
}

#[test]
fn a_quorum_of_125_attests_one_byte_each() {
    let fixed = fixture(&quasi::COHORT_187, &statement_32());
    assert_eq!(fixed.attest(), Some(fixed.digest));
    assert_eq!(
        attest_cohort_187(&view(&fixed.input), &view(&fixed.advice)),
        Some(fixed.digest)
    );
    assert_eq!(quasi::COHORT_187.d(), 1);
    assert_eq!(quasi::COHORT_187.quorum(), 125);
}

#[test]
fn every_quorum_size_and_order_is_checked() {
    // The count must be exactly the quorum's, the indices distinct, sorted, and inside the party set.
    let fixed = fixture(&MINI, &[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]);
    assert_eq!(fixed.attest(), Some(fixed.digest));
    for byte in [fixed.profile.quorum() as u64 - 1, fixed.profile.quorum() as u64 + 1] {
        let mut input = fixed.input.clone();
        input[..8].copy_from_slice(&byte.to_le_bytes());
        assert!(
            attest(&view(&input), &view(&fixed.advice), fixed.profile).is_none(),
            "count {byte}"
        );
    }
    // Two parties out of order, and one duplicated, both fail.
    let index_start = 8 + 8 + 9 * fixed.profile.n;
    for (a, b) in [(1usize, 0), (0, 0)] {
        let mut input = fixed.input.clone();
        input[index_start..index_start + 8].copy_from_slice(&(a as u64).to_le_bytes());
        input[index_start + 8..index_start + 16].copy_from_slice(&(b as u64).to_le_bytes());
        assert!(
            attest(&view(&input), &view(&fixed.advice), fixed.profile).is_none(),
            "indices ({a}, {b})"
        );
    }
    // A party outside the party set fails.
    let mut input = fixed.input.clone();
    input[index_start..index_start + 8].copy_from_slice(&(fixed.profile.n as u64).to_le_bytes());
    assert!(attest(&view(&input), &view(&fixed.advice), fixed.profile).is_none());
}

#[test]
fn bit_mutations_never_verify_the_original_attestation() {
    // A flip anywhere in the claims either breaks the statement (None) or rebinds the attestation to a
    // different claim set (a different digest); neither accepts the original as its own. A flip in the
    // advice breaks its qShare — except in a value's cut padding, the four zero bytes above each 20-byte
    // value, which the verifier zeroes itself and so ignores: the statement is unchanged, and the proof
    // binds the claims, not the advice bytes.
    let fixed = fixture(&STRIPED_70, &statement_32());
    let mut rng = StdRng::seed_from_u64(0xB2D0_5EF8);
    let claims_len = fixed.input.len() - 8;
    let advice_len = fixed.advice.len() - 8;
    let positions: Vec<usize> = (0..claims_len)
        .step_by(53)
        .chain((0..advice_len).step_by(61).map(|i| claims_len + i))
        .chain((0..16).map(|_| rng.random_range(0..claims_len)))
        .collect();
    for &at in &positions {
        let (input, advice) = if at < claims_len {
            let mut input = fixed.input.clone();
            input[at] ^= 1 << (at % 8);
            (input, fixed.advice.clone())
        } else {
            let mut advice = fixed.advice.clone();
            let at = at - claims_len;
            advice[at] ^= 1 << (at % 8);
            (fixed.input.clone(), advice)
        };
        let verdict = attest(&view(&input), &view(&advice), fixed.profile);
        let advice_pad = at >= claims_len
            && {
                let at = at - claims_len;
                let within_value = at % 24;
                (20..24).contains(&within_value)
            };
        if advice_pad {
            assert_eq!(verdict, Some(fixed.digest), "an ignored pad byte at {at}");
        } else {
            assert_ne!(
                verdict,
                Some(fixed.digest),
                "a mutation at byte {at} kept the attestation"
            );
        }
    }
}

#[test]
fn no_corrupt_coalition_shifts_the_statement() {
    // Weak-f-unforgeability, the paper's Theorem 4: the honest shares in any quorum cover enough
    // codeword coordinates to fix the statement, so a coalition of `f` corrupt parties cannot reuse them
    // on a different one. The attack: claims name `M'`, the honest quorum members' qShares sign `M`, and
    // the corrupt members re-sign `M'` — the best the coalition can do.
    let profile = &MINI;
    let statement = [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
    let fixed = fixture(profile, &statement);
    assert_eq!(fixed.attest(), Some(fixed.digest));
    let mut rng = StdRng::seed_from_u64(0x51D5_A000);
    let mut statements: Vec<[u8; 8]> = Vec::new();
    for byte in 0..statement.len() {
        for value in [statement[byte].wrapping_add(1), !statement[byte], 0, 255] {
            if value != statement[byte] {
                let mut other = statement;
                other[byte] = value;
                statements.push(other);
            }
        }
    }
    for _ in 0..32 {
        statements.push(rng.random());
    }
    // Every quorum of `2f + 1` parties is one honest rest away from all `f` corrupt: iterate the worst cases.
    for first in 0..profile.n {
        let corrupt: Vec<usize> = (0..profile.f).map(|i| (first + i) % profile.n).collect();
        let mut quorum = corrupt.clone();
        quorum.extend((0..profile.n).filter(|p| !corrupt.contains(p)).take(profile.f + 1));
        quorum.sort_unstable();
        assert_eq!(quorum.len(), profile.quorum());
        // The coalition attests the honest statement cleanly, under its own quorum.
        let (input, advice) = quasi::attest_inputs(profile, &statement, &fixed.keys, &quorum);
        assert!(
            attest(&view(&input), &view(&advice), profile).is_some(),
            "quorum {quorum:?} failed the honest statement"
        );
        // The attack on every other statement: honest shares stay on `M`, corrupt shares re-sign `M'`.
        for other in &statements {
            let claims = quasi::claims_bytes(profile, other, &fixed.keys, &quorum);
            let mut advice = Vec::new();
            for &party in &quorum {
                let signed = if corrupt.contains(&party) { other } else { &statement };
                advice.extend_from_slice(&quasi::share_bytes(profile, signed, &fixed.keys[party], party));
            }
            advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
            let verdict = attest(&view(&claims), &view(&advice), profile);
            assert!(
                verdict.is_none(),
                "quorum {quorum:?} shifted to statement {other:02x?}"
            );
        }
        // And the lazier attack — every share left on `M`, only the claims moved to `M'`.
        for other in statements.iter().take(8) {
            let claims = quasi::claims_bytes(profile, other, &fixed.keys, &quorum);
            let mut advice = Vec::new();
            for &party in &quorum {
                advice.extend_from_slice(&quasi::share_bytes(profile, &statement, &fixed.keys[party], party));
            }
            advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
            assert!(attest(&view(&claims), &view(&advice), profile).is_none());
        }
    }
}
