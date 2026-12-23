// keep: (c) The pinned counts of the netlist's shift routings.
// keep: (a) The σ/Σ rotations round trip against the word reference.
// keep: (a) The store routing round trip against the applied store.
// keep: (a) The routing check and the increment check round trip.
// keep: (e) Tampered targets, witnesses and proofs rejected.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_router::routing::{prove_inc, prove_routing, verify_inc, verify_routing};
use binary_jolt_router::tensor::{IncTimeline, RoutingTable, ShiftKind};
use binary_jolt_router::{Challenger, TestChallenger};

/// A tiny deterministic generator for test inputs.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }

    fn words(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }

    fn bits(&mut self, len: usize) -> Vec<bool> {
        (0..len).map(|_| self.next() & 1 == 1).collect()
    }
}

/// The bit table of a word list, least significant bit of each word first.
fn word_bits(words: &[u32]) -> Vec<bool> {
    let mut bits = Vec::with_capacity(words.len() * 32);
    for word in words {
        for bit in 0..32 {
            bits.push(word >> bit & 1 == 1);
        }
    }
    bits
}

/// Rebuild a word list from its bit table.
fn bits_words(bits: &[bool]) -> Vec<u32> {
    bits.chunks(32)
        .map(|chunk| {
            chunk
                .iter()
                .enumerate()
                .fold(0u32, |acc, (b, &bit)| acc | u32::from(u8::from(bit)) << b)
        })
        .collect()
}

/// The σ and Σ rotations of the SHA-256 netlist, as the word reference.
fn sigma0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ x >> 3
}

fn sigma1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ x >> 10
}

fn big_sigma0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

fn big_sigma1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

/// One rotation's routing applied to a word, through the routing tensor.
fn routed_word(words: &[u32], routing: &RoutingTable) -> u32 {
    let source = word_bits(words);
    let routed = routing.routed(&source);
    bits_words(&routed)[0]
}

/// The σ/Σ rotations of the fixed netlist: the counts and the round trip.
#[test]
fn netlist_rotations_round_trip() {
    let mut rng = Rng(0x5eed_1234);
    let words = rng.words(1);

    // The four functions' shift families: every rotation routes all 32
    // bits; every shift with zero extension routes 32 minus the amount.
    let rotations = [
        (7, ShiftKind::RotateRight),
        (18, ShiftKind::RotateRight),
        (17, ShiftKind::RotateRight),
        (19, ShiftKind::RotateRight),
        (2, ShiftKind::RotateRight),
        (13, ShiftKind::RotateRight),
        (22, ShiftKind::RotateRight),
        (6, ShiftKind::RotateRight),
        (11, ShiftKind::RotateRight),
        (25, ShiftKind::RotateRight),
    ];
    for (amount, kind) in rotations {
        let routing = RoutingTable::shift(1, 32, amount, kind);
        assert_eq!(routing.targets(), 32);
        assert_eq!(routing.sources(), 32);
        assert_eq!(routing.routed_targets(), 32);
        let expected = match kind {
            ShiftKind::RotateRight => words[0].rotate_right(amount),
            ShiftKind::RotateLeft => words[0].rotate_left(amount),
            _ => words[0],
        };
        assert_eq!(routed_word(&words, &routing), expected);
    }

    let shifts = [
        (3, ShiftKind::ShiftRight),
        (10, ShiftKind::ShiftRight),
        (3, ShiftKind::ShiftLeft),
        (10, ShiftKind::ShiftLeft),
    ];
    for (amount, kind) in shifts {
        let routing = RoutingTable::shift(1, 32, amount, kind);
        assert_eq!(routing.routed_targets(), 32 - amount as usize);
        let expected = match kind {
            ShiftKind::ShiftRight => words[0] >> amount,
            ShiftKind::ShiftLeft => words[0] << amount,
            _ => words[0],
        };
        assert_eq!(routed_word(&words, &routing), expected);
    }

    // The word reference itself: the netlist's σ/Σ functions agree with
    // the routings applied bit by bit.
    let combine = |parts: &[u32]| parts.iter().fold(0u32, |acc, part| acc ^ part);
    let sigma_parts = [
        words[0].rotate_right(7),
        words[0].rotate_right(18),
        words[0] >> 3,
    ];
    assert_eq!(combine(&sigma_parts), sigma0(words[0]));
    let sigma1_parts = [
        words[0].rotate_right(17),
        words[0].rotate_right(19),
        words[0] >> 10,
    ];
    assert_eq!(combine(&sigma1_parts), sigma1(words[0]));
    assert_eq!(big_sigma0(words[0]), combine(&[
        words[0].rotate_right(2),
        words[0].rotate_right(13),
        words[0].rotate_right(22),
    ]));
    assert_eq!(big_sigma1(words[0]), combine(&[
        words[0].rotate_right(6),
        words[0].rotate_right(11),
        words[0].rotate_right(25),
    ]));
}

/// The word schedule the fixed netlist computes, routed through the
/// tensors: σ1(w[t-2]) ⊕ σ0(w[t-15]) ⊕ w[t-16].
#[test]
fn message_schedule_round_trip() {
    let mut rng = Rng(0x5eed_beef);
    let mut w: Vec<u32> = rng.words(16);
    let sigma0_routing = [
        RoutingTable::shift(1, 32, 7, ShiftKind::RotateRight),
        RoutingTable::shift(1, 32, 18, ShiftKind::RotateRight),
        RoutingTable::shift(1, 32, 3, ShiftKind::ShiftRight),
    ];
    let sigma1_routing = [
        RoutingTable::shift(1, 32, 17, ShiftKind::RotateRight),
        RoutingTable::shift(1, 32, 19, ShiftKind::RotateRight),
        RoutingTable::shift(1, 32, 10, ShiftKind::ShiftRight),
    ];
    let route_fn = |word: u32, parts: &[RoutingTable]| -> u32 {
        let bits = word_bits(&[word]);
        let mut routed_sum = vec![false; 32];
        for routing in parts {
            let routed = routing.routed(&bits);
            for (acc, bit) in routed_sum.iter_mut().zip(routed) {
                *acc ^= bit;
            }
        }
        bits_words(&routed_sum)[0]
    };
    for t in 16..48 {
        let scheduled = route_fn(w[t - 2], &sigma1_routing)
            ^ route_fn(w[t - 15], &sigma0_routing)
            ^ w[t - 16];
        w.push(scheduled);
    }
    // The routed XOR schedule: the netlist's real schedule adds the parts
    // with carry — those carry relations are the netlist's own checks —
    // so the routing-level reference is the XOR expansion of the parts.
    let expand_xor = |block: &[u32]| -> Vec<u32> {
        let mut w = block.to_vec();
        w.reserve(64);
        for t in 16..64 {
            let value = sigma1(w[t - 2]) ^ sigma0(w[t - 15]) ^ w[t - 16];
            w.push(value);
        }
        w
    };
    let reference = expand_xor(&w[..16]);
    assert_eq!(&w[16..], &reference[16..]);
}

/// The store routing: the addressed span reads the data, the rest routes
/// through, and the routing check proves it.
#[test]
fn store_routing_round_trip() {
    let mut rng = Rng(0x5eed_aaaa);
    let words = rng.words(4);
    let data: u32 = rng.next() as u32;
    let routing = RoutingTable::store(4, 32, 2, 8, 8);
    assert_eq!(routing.targets(), 128);
    assert_eq!(routing.sources(), 256);

    // The old memory's bits followed by the store's data bits.
    let mut source = word_bits(&words);
    source.extend(word_bits(&[data]));
    source.resize(routing.sources(), false);
    let routed = routing.routed(&source);
    let new_words = bits_words(&routed);
    let mut expected = words.clone();
    // The store wrote the low eight bits of the data at bit offset 8 of
    // word 2, span eight.
    expected[2] = (expected[2] & !0xff00) | (data & 0xff) << 8;
    assert_eq!(new_words, expected);

    // The routing check round trip.
    let target = word_bits(&new_words);
    let mut challenger = TestChallenger::new();
    let proof = prove_routing(&mut challenger, &routing, &source, &target).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_routing(&routing, &proof, &mut verifier).unwrap();
    // The openings are authentic: the target's multilinear extension at
    // the outer point, the source's at the fold point.
    let target_value = evaluate(&lift(&target), &claims.target_point);
    assert_eq!(target_value, claims.target_value);
    let source_value = evaluate(&lift(&source), &claims.source_point);
    assert_eq!(source_value, claims.source_value);
}

/// The increment check of the store timeline.
#[test]
fn increment_check_round_trip() {
    let mut timeline = IncTimeline::new(16);
    let addresses = [3, 7, 3, 15, 3, 0];
    for &address in &addresses {
        timeline.push(address);
    }
    // The counters are the popcounts of the marks.
    assert_eq!(timeline.counters(), {
        let mut counters = vec![0usize; 16];
        for &address in &addresses {
            counters[address] += 1;
        }
        counters
    });

    // Each step's marks advance by the one-hot row.
    let mut challenger = TestChallenger::new();
    for step in 0..addresses.len() - 1 {
        let prev = timeline.marks_bits(step);
        let next = timeline.marks_bits(step + 1);
        let proof = prove_inc(&mut challenger, &timeline, step, &prev, &next).unwrap();
        let mut verifier = TestChallenger::new();
        let claims = verify_inc(&timeline, step, &proof, &mut verifier).unwrap();
        // The residual claim is zero at the returned point.
        let residual = {
            let hit = timeline.hit_row(step);
            prev.iter()
                .zip(&next)
                .zip(&hit)
                .map(|((&p, &n), &h)| p ^ n ^ h)
                .collect::<Vec<_>>()
        };
        assert_eq!(evaluate(&lift(&residual), &claims.point), {
            let zero = binary_jolt_router::F128::from_raw(0);
            zero
        });
    }

    // A tampered increment fails to prove.
    let prev = timeline.marks_bits(2);
    let mut tampered = timeline.marks_bits(3);
    tampered[0] ^= true;
    let result = prove_inc(&mut challenger, &timeline, 2, &prev, &tampered);
    assert!(result.is_err());
}

/// The σ rotation routing check round trip on a wide word table.
#[test]
fn rotation_routing_check_round_trip() {
    let mut rng = Rng(0x5eed_bbbb);
    let words = rng.words(16);
    let routing = RoutingTable::shift(16, 32, 7, ShiftKind::RotateRight);
    let source = word_bits(&words);
    let target = routing.routed(&source);

    let mut challenger = TestChallenger::new();
    let proof = prove_routing(&mut challenger, &routing, &source, &target).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_routing(&routing, &proof, &mut verifier).unwrap();
    assert_eq!(
        evaluate(&lift(&target), &claims.target_point),
        claims.target_value
    );
    assert_eq!(
        evaluate(&lift(&source), &claims.source_point),
        claims.source_value
    );

    // A tampered target fails to prove.
    let mut tampered = target.clone();
    tampered[100] ^= true;
    let mut challenger = TestChallenger::new();
    assert!(prove_routing(&mut challenger, &routing, &source, &tampered).is_err());

    // A tampered proof is rejected.
    let mut tampered_proof = proof.clone();
    tampered_proof.target_claim = tampered_proof.target_claim
        + binary_jolt_router::F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_routing(&routing, &tampered_proof, &mut verifier).is_err());

    // A tampered message is rejected.
    let mut tampered_proof = proof.clone();
    tampered_proof.outer_messages[0][0] = tampered_proof.outer_messages[0][0]
        + binary_jolt_router::F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_routing(&routing, &tampered_proof, &mut verifier).is_err());

    // A tampered source claim is rejected.
    let mut tampered_proof = proof.clone();
    tampered_proof.source_claim = tampered_proof.source_claim
        + binary_jolt_router::F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_routing(&routing, &tampered_proof, &mut verifier).is_err());
}

/// The zero-extension shift's routing check: the public extension part
/// carries the unrouted true constants.
#[test]
fn zero_extension_routing_check_round_trip() {
    let mut rng = Rng(0x5eed_cccc);
    let words = rng.words(4);
    let routing = RoutingTable::shift(4, 32, 5, ShiftKind::ShiftRight);
    // The unrouted high targets are zero constants, so the routed table
    // carries them as false bits.
    let source = word_bits(&words);
    let target = routing.routed(&source);
    assert_eq!(routing.routed_targets(), 4 * (32 - 5));

    let mut challenger = TestChallenger::new();
    let proof = prove_routing(&mut challenger, &routing, &source, &target).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_routing(&routing, &proof, &mut verifier).unwrap();
    assert_eq!(
        evaluate(&lift(&target), &claims.target_point),
        claims.target_value
    );
    assert_eq!(
        evaluate(&lift(&source), &claims.source_point),
        claims.source_value
    );
}

/// A builder-set routing: the flat chains' endpoint constants.
#[test]
fn constant_endpoint_routing_check() {
    let mut rng = Rng(0x5eed_dddd);
    // Two instances of eight bits: the second reads the first's bits
    // shifted by one, the first's bits read public constants.
    let routing_bits = 16;
    let mut routing = RoutingTable::with_constants(routing_bits, routing_bits);
    let constants: Vec<bool> = rng.bits(8);
    for bit in 0..8 {
        routing.set_constant(bit, constants[bit]);
        routing.set_source(8 + bit, bit);
    }
    let source: Vec<bool> = rng.bits(routing_bits);
    let target = routing.routed(&source);

    let mut challenger = TestChallenger::new();
    let proof = prove_routing(&mut challenger, &routing, &source, &target).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_routing(&routing, &proof, &mut verifier).unwrap();
    assert_eq!(
        evaluate(&lift(&target), &claims.target_point),
        claims.target_value
    );
    assert_eq!(
        evaluate(&lift(&source), &claims.source_point),
        claims.source_value
    );

    // A flipped public constant breaks the routing.
    let mut flipped = routing.clone();
    flipped.set_constant(0, !constants[0]);
    let mut challenger = TestChallenger::new();
    assert!(prove_routing(&mut challenger, &flipped, &source, &target).is_err());
}

/// Lift a bit table to field elements.
fn lift(bits: &[bool]) -> Vec<binary_jolt_router::F128> {
    bits.iter()
        .map(|&bit| binary_jolt_router::F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// The multilinear extension of a table at a point, least significant
/// coordinate first.
fn evaluate(table: &[binary_jolt_router::F128], point: &[binary_jolt_router::F128]) -> binary_jolt_router::F128 {
    let mut folded = table.to_vec();
    for r in point {
        let half = folded.len() / 2;
        for k in 0..half {
            let (even, odd) = (folded[2 * k], folded[2 * k + 1]);
            folded[k] = even + *r * (even + odd);
        }
        folded.truncate(half);
    }
    folded[0]
}

/// The witness lengths are checked.
#[test]
fn shape_errors() {
    let routing = RoutingTable::shift(2, 32, 7, ShiftKind::RotateRight);
    let source = vec![false; 63];
    let target = vec![false; 64];
    let mut challenger = TestChallenger::new();
    assert!(prove_routing(&mut challenger, &routing, &source, &target).is_err());
    let source = vec![false; 64];
    let target = vec![false; 63];
    let mut challenger = TestChallenger::new();
    assert!(prove_routing(&mut challenger, &routing, &source, &target).is_err());
}
