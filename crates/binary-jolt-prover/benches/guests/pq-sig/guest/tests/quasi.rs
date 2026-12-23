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

// The new lanes: Construction 3 (the ternary tree) and the multi-cohort profiles beyond 187.

use pq_sig_guest::quasi::cohorts::{self as multi, Cohorts, COHORTS_374, COHORTS_561};
use pq_sig_guest::quasi::ternary::{self, Labels, Ternary, TERNARY_243};

/// A tree-labeled miniature of Construction 3: `r = L = 2`, so 9 parties, a 2-byte statement,
/// `e = 1`, `m̂ = 4`, `d = 2`, `f = 2`, quorum 5. The coverage theorem's numbers: any 3 parties
/// avoid at most 2 of the 6 cohorts (`3 > 8 · 9 / 27`), so at most `2e = 2` holes under the
/// `4 − 2 + 1 = 3` minimum distance.
const MINI_TERNARY: Ternary = Ternary {
    r: 2,
    levels: 2,
    m: 2,
    e: 1,
    labels: Labels::Tree,
};

/// A three-cohort miniature: 10 parties, `f = 3`, a 2-byte statement on the 4-byte codeword,
/// `K = 3` cohorts, quorum 7. The coverage lemma's numbers: any 4 parties span some cohort
/// twice at least, `⌈4/3⌉ = 2 = m` distinct coordinates, `2 ≤ D_min − 1 = 2` holes.
const MINI_COHORTS: Cohorts = Cohorts {
    n: 10,
    f: 3,
    m: 2,
    m_hat: 4,
};

fn attest_mini_ternary(input: &[u8], advice: &[u8]) -> Option<[u8; 32]> {
    ternary::attest_ternary::<2, 3, 9>(&view(input), &view(advice), &MINI_TERNARY)
}

fn attest_ternary_243(input: &[u8], advice: &[u8]) -> Option<[u8; 32]> {
    ternary::attest_ternary::<12, 13, 39>(&view(input), &view(advice), &TERNARY_243)
}

/// One fixture of a ternary profile: deterministic keys, the first `2f + 1` parties as the quorum.
struct TernaryFixture {
    profile: &'static Ternary,
    keys: Vec<qots::Signer>,
    input: Vec<u8>,
    advice: Vec<u8>,
    digest: [u8; 32],
}

fn ternary_fixture(profile: &'static Ternary, statement: &[u8]) -> TernaryFixture {
    let keys: Vec<_> = (0..profile.n())
        .map(|party| {
            let mut message = b"QUASI-test-party".to_vec();
            message.extend_from_slice(&(party as u64).to_le_bytes());
            let digest = keccak256::hash(&message);
            qots::Signer::new(&digest[..20], profile.d())
        })
        .collect();
    let quorum: Vec<usize> = (0..profile.quorum()).collect();
    let (input, advice) = ternary::attest_inputs(profile, statement, &keys, &quorum);
    let digest = keccak256::hash(&input[..input.len() - 8]);
    TernaryFixture {
        profile,
        keys,
        input,
        advice,
        digest,
    }
}

/// One fixture of a multi-cohort profile.
struct CohortsFixture {
    profile: &'static Cohorts,
    keys: Vec<qots::Signer>,
    input: Vec<u8>,
    advice: Vec<u8>,
    digest: [u8; 32],
}

fn cohorts_fixture(profile: &'static Cohorts, statement: &[u8]) -> CohortsFixture {
    let keys: Vec<_> = (0..profile.n)
        .map(|party| {
            let mut message = b"QUASI-test-party".to_vec();
            message.extend_from_slice(&(party as u64).to_le_bytes());
            let digest = keccak256::hash(&message);
            qots::Signer::new(&digest[..20], 1)
        })
        .collect();
    let quorum: Vec<usize> = (0..profile.quorum()).collect();
    let (input, advice) = multi::attest_inputs(profile, statement, &keys, &quorum);
    let digest = keccak256::hash(&input[..input.len() - 8]);
    CohortsFixture {
        profile,
        keys,
        input,
        advice,
        digest,
    }
}

#[test]
fn a_quorum_of_161_attests_twelve_bytes_each() {
    let fixed = ternary_fixture(&TERNARY_243, &statement_32());
    assert_eq!(
        attest_ternary_243(&fixed.input, &fixed.advice),
        Some(fixed.digest)
    );
    // The public wrapper selects the same profile.
    assert_eq!(
        pq_sig_guest::quasi::ternary::attest_ternary_243(&view(&fixed.input), &view(&fixed.advice)),
        Some(fixed.digest)
    );
    // The paper's instance: 243 parties, 80 faults, 12 bytes a party, quorum 161.
    assert_eq!(TERNARY_243.n(), 243);
    assert_eq!(TERNARY_243.f(), 80);
    assert_eq!(TERNARY_243.d(), 12);
    assert_eq!(TERNARY_243.quorum(), 161);
    assert_eq!(TERNARY_243.m_hat(), 34);
}

#[test]
fn a_quorum_of_249_and_373_attest_one_byte_across_cohorts() {
    let fixed = cohorts_fixture(&COHORTS_374, &statement_32());
    assert_eq!(
        multi::attest_cohorts_374(&view(&fixed.input), &view(&fixed.advice)),
        Some(fixed.digest)
    );
    assert_eq!(COHORTS_374.cohorts(), 2);
    assert_eq!(COHORTS_374.quorum(), 249);
    let fixed = cohorts_fixture(&COHORTS_561, &statement_32());
    assert_eq!(
        multi::attest_cohorts_561(&view(&fixed.input), &view(&fixed.advice)),
        Some(fixed.digest)
    );
    // Three cohorts of 187 parties, one shared 187-byte codeword, one byte a party.
    assert_eq!(COHORTS_561.cohorts(), 3);
    assert_eq!(COHORTS_561.block(), 187);
    assert_eq!(COHORTS_561.quorum(), 373);
}

#[test]
fn the_ternary_assignment_matches_the_paper() {
    let profile = &TERNARY_243;
    // The paper's counts: 81 parties authenticate 12 distinct coordinates, 162 authenticate 11.
    let mut with_twelve = 0;
    for party in 0..profile.n() {
        let assigned = ternary::assigned(profile, party);
        let distinct = assigned[..profile.d()]
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>()
            .len();
        assert!(distinct == 11 || distinct == 12, "party {party}");
        with_twelve += usize::from(distinct == 12);
        // The padding repeats the first coordinate, so the word is exactly `d` bytes.
        assert_eq!(
            assigned[profile.d() - 1..]
                .iter()
                .filter(|&&k| usize::from(k) >= profile.m_hat())
                .count(),
            0
        );
    }
    assert_eq!(with_twelve, 81, "81 parties of 12 coordinates");
    // The 34 coordinates lie in 34 different groups of the 3L, one coordinate per group.
    let mut groups = vec![false; 3 * profile.levels];
    for k in 0..profile.m_hat() {
        let (level, digit) = ternary::group(profile, k);
        groups[3 * level + usize::from(digit)] = true;
    }
    assert_eq!(groups.iter().filter(|&&s| s).count(), 34);
    // The coverage theorem at `f + 1 = 81`: a cohort of one level covers all but its own two
    // sibling groups — exactly the two holes the 3 minimum distance forgives.
    let cohort: Vec<usize> = (0..profile.n())
        .filter(|&party| {
            let x = ternary::label(profile, party);
            ternary::z(profile, 0, &x) == 0
        })
        .collect();
    assert_eq!(cohort.len(), 81);
    let covered = covered_coordinates(profile, &cohort);
    assert_eq!(covered, 32, "one level's cohort leaves exactly 2 holes");
    // Random 81-party sets cover at least 32 of 34 (Theorem 9, the 2e bound).
    let mut rng = StdRng::seed_from_u64(0xC0FFEE);
    for _ in 0..40 {
        let mut parties: Vec<usize> = (0..profile.n()).collect();
        for i in (1..parties.len()).rev() {
            let j = rng.random_range(0..=i);
            parties.swap(i, j);
        }
        parties.truncate(profile.f() + 1);
        assert!(
            covered_coordinates(profile, &parties) >= 32,
            "a random 81-party set covers at least 32"
        );
    }
    // The whole party set covers every coordinate.
    let all: Vec<usize> = (0..profile.n()).collect();
    assert_eq!(covered_coordinates(profile, &all), 34);
}

/// The coordinates a set of parties covers in a ternary profile.
fn covered_coordinates(profile: &Ternary, parties: &[usize]) -> usize {
    let mut covered = [false; 255];
    for &party in parties {
        let x = ternary::label(profile, party);
        for k in 0..profile.m_hat() {
            let (level, digit) = ternary::group(profile, k);
            if ternary::z(profile, level, &x) == digit {
                covered[k] = true;
            }
        }
    }
    covered[..profile.m_hat()].iter().filter(|&&c| c).count()
}

#[test]
fn the_cohort_assignment_and_coverage_match_the_paper() {
    let profile = &COHORTS_561;
    // Contiguous blocks of 187 parties, a distinct coordinate within each cohort.
    let mut per_cohort = vec![0usize; profile.cohorts()];
    for party in 0..profile.n {
        let (cohort, coordinate) = profile.assignment(party);
        assert_eq!(cohort, party / 187);
        assert_eq!(coordinate, party % 187);
        per_cohort[cohort] += 1;
    }
    assert_eq!(per_cohort, vec![187; 3]);
    // The coverage lemma at `f + 1 = 187`: any 187 parties span `⌈187/3⌉ = 63 ≥ 32`
    // distinct coordinates — some cohort holds that many, on distinct coordinates.
    let mut rng = StdRng::seed_from_u64(0x51D5_C0DE);
    for _ in 0..20 {
        let mut parties: Vec<usize> = (0..profile.n).collect();
        for i in (1..parties.len()).rev() {
            let j = rng.random_range(0..=i);
            parties.swap(i, j);
        }
        parties.truncate(profile.f + 1);
        assert!(
            profile.covered(&parties) >= 32,
            "a random 187-party set spans at least 32 distinct coordinates"
        );
    }
    // The balanced worst case: 63/63/61 parties spread over the three cohorts still covers 63.
    let spread: Vec<usize> = (0..63)
        .chain(187..250)
        .chain(374..435)
        .collect();
    assert_eq!(spread.len(), 187);
    assert_eq!(profile.covered(&spread), 63);
}

#[test]
fn ternary_count_order_and_mutations_are_checked() {
    let fixed = ternary_fixture(&TERNARY_243, &statement_32());
    // The count must be exactly the quorum's.
    for byte in [160u64, 162u64] {
        let mut input = fixed.input.clone();
        input[..8].copy_from_slice(&byte.to_le_bytes());
        assert!(
            attest_ternary_243(&input, &fixed.advice).is_none(),
            "count {byte}"
        );
    }
    // A duplicated and an out-of-order party fail.
    let index_start = 8 + 8 + 39 * 243;
    for (a, b) in [(1usize, 0), (0, 0), (243, 0)] {
        let mut input = fixed.input.clone();
        input[index_start..index_start + 8].copy_from_slice(&(a as u64).to_le_bytes());
        input[index_start + 8..index_start + 16].copy_from_slice(&(b as u64).to_le_bytes());
        assert!(
            attest_ternary_243(&input, &fixed.advice).is_none(),
            "indices ({a}, {b})"
        );
    }
    // Bit mutations of the claims and advice: rejected or rebound to a different digest.
    let mut rng = StdRng::seed_from_u64(0x7E57_1234);
    let claims_len = fixed.input.len() - 8;
    let advice_len = fixed.advice.len() - 8;
    let positions: Vec<usize> = (0..claims_len)
        .step_by(101)
        .chain((0..advice_len).step_by(157).map(|i| claims_len + i))
        .chain((0..12).map(|_| rng.random_range(0..claims_len)))
        .collect();
    for at in positions {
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
        let verdict = attest_ternary_243(&input, &advice);
        let advice_pad = at >= claims_len && {
            let at = at - claims_len;
            (20..24).contains(&(at % 24))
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
fn no_corrupt_coalition_shifts_the_ternary_statement() {
    // Weak-f-unforgeability for the tree-labeled miniature, the paper's Theorem 4 through
    // Theorem 9: the honest shares in any quorum cover enough codeword coordinates to fix the
    // statement, so two corrupt parties cannot reuse them on a different one.
    let profile = &MINI_TERNARY;
    let statement = [0xB1, 0x6E];
    let fixed = ternary_fixture(profile, &statement);
    assert_eq!(attest_mini_ternary(&fixed.input, &fixed.advice), Some(fixed.digest));
    let mut rng = StdRng::seed_from_u64(0x5EED_1234);
    let mut statements: Vec<[u8; 2]> = Vec::new();
    for byte in 0..statement.len() {
        for value in [statement[byte].wrapping_add(1), !statement[byte], 0, 255] {
            if value != statement[byte] {
                let mut other = statement;
                other[byte] = value;
                statements.push(other);
            }
        }
    }
    for _ in 0..16 {
        statements.push(rng.random());
    }
    for first in 0..profile.n() {
        let corrupt: Vec<usize> = (0..profile.f()).map(|i| (first + i) % profile.n()).collect();
        let mut quorum = corrupt.clone();
        quorum.extend((0..profile.n()).filter(|p| !corrupt.contains(p)).take(profile.f() + 1));
        quorum.sort_unstable();
        assert_eq!(quorum.len(), profile.quorum());
        // The coalition attests the honest statement cleanly, under its own quorum.
        let (input, advice) = ternary::attest_inputs(profile, &statement, &fixed.keys, &quorum);
        assert!(
            attest_mini_ternary(&input, &advice).is_some(),
            "quorum {quorum:?} failed the honest statement"
        );
        // The attack: honest shares stay on `M`, corrupt shares re-sign `M'`.
        for other in &statements {
            let claims = ternary::claims_bytes(profile, other, &fixed.keys, &quorum);
            let mut advice = Vec::new();
            for &party in &quorum {
                let signed = if corrupt.contains(&party) { other } else { &statement };
                advice.extend_from_slice(&ternary::share_bytes(
                    profile,
                    &ternary::codeword(profile, signed),
                    &fixed.keys[party],
                    party,
                ));
            }
            advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
            let verdict = attest_mini_ternary(&claims, &advice);
            assert!(
                verdict.is_none(),
                "quorum {quorum:?} shifted to statement {other:02x?}"
            );
        }
    }
}

#[test]
fn no_corrupt_coalition_shifts_the_cohorts_statement() {
    // Weak-f-unforgeability for the three-cohort miniature: the honest shares in any quorum
    // span enough distinct coordinates (the coverage lemma's `⌈(f+1)/K⌉ ≥ m`), so three
    // corrupt parties cannot shift the attestation.
    let profile = &MINI_COHORTS;
    let statement = [0x2C, 0x9A];
    let fixed = cohorts_fixture(profile, &statement);
    assert_eq!(
        multi::attest_cohorts::<2, 6>(&view(&fixed.input), &view(&fixed.advice), profile),
        Some(fixed.digest)
    );
    let mut rng = StdRng::seed_from_u64(0xDA7A_1234);
    let mut statements: Vec<[u8; 2]> = Vec::new();
    for byte in 0..statement.len() {
        for value in [statement[byte].wrapping_add(1), !statement[byte], 0, 255] {
            if value != statement[byte] {
                let mut other = statement;
                other[byte] = value;
                statements.push(other);
            }
        }
    }
    for _ in 0..16 {
        statements.push(rng.random());
    }
    for first in 0..profile.n {
        let corrupt: Vec<usize> = (0..profile.f).map(|i| (first + i) % profile.n).collect();
        let mut quorum = corrupt.clone();
        quorum.extend((0..profile.n).filter(|p| !corrupt.contains(p)).take(profile.f + 1));
        quorum.sort_unstable();
        assert_eq!(quorum.len(), profile.quorum());
        let (input, advice) = multi::attest_inputs(profile, &statement, &fixed.keys, &quorum);
        assert!(
            multi::attest_cohorts::<2, 6>(&view(&input), &view(&advice), profile).is_some(),
            "quorum {quorum:?} failed the honest statement"
        );
        for other in &statements {
            let claims = multi::claims_bytes(profile, other, &fixed.keys, &quorum);
            let mut advice = Vec::new();
            for &party in &quorum {
                let signed = if corrupt.contains(&party) { other } else { &statement };
                advice.extend_from_slice(&multi::share_bytes(
                    profile,
                    &multi::codeword(profile, signed),
                    &fixed.keys[party],
                    party,
                ));
            }
            advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
            let verdict = multi::attest_cohorts::<2, 6>(&view(&claims), &view(&advice), profile);
            assert!(
                verdict.is_none(),
                "quorum {quorum:?} shifted to statement {other:02x?}"
            );
        }
    }
}
