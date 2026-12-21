// keep: (c) The fixed netlist's counts against the book's design.
// keep: (c) Honest compression values accepted, against the sha2 reference.
// keep: (e) Tampered advice rejected by the netlist's checks.
// keep: (a) Prover and verifier round trip on the full reduction.
// keep: (e) Tampered proofs rejected by the verifier.
// keep: (c) The packed RMFE kernel against the scalar field products.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_sha256_gkr::sha256::{
    compress, compress_with_hints, digest, netlist, netlist_carry_hint, IV, K,
};
use binary_jolt_sha256_gkr::sumcheck::{prove, prove_carry_hint, verify, verify_carry_hint};
use binary_jolt_sha256_gkr::Challenger;
use binary_jolt_sha256_gkr::TestChallenger;
use binary_jolt_sha256_gkr::{
    generate_honest, generate_honest_carry_hint, CompressInput, ADVICE_BITS, ADVICE_WORDS,
    BOUNDARY_WORDS, HINTS, HINT_BOUNDARY_WORDS,
};
use binary_jolt_sha256_gkr::{packed, F128};
use sha2::{Digest, Sha256};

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
}

/// The multilinear extension of a table at a point whose first `skip` coordinates
/// cover the high bits of the index.
fn evaluate_extension(table: &[F128], point: &[F128], skip: usize) -> F128 {
    let mut folded = table.to_vec();
    for r in &point[skip..] {
        folded = fold(&folded, *r);
    }
    for r in &point[..skip] {
        folded = fold(&folded, *r);
    }
    assert_eq!(folded.len(), 1);
    folded[0]
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}

#[test]
fn netlist_counts_match_the_design() {
    let net = netlist();
    assert_eq!(net.boundary_words, BOUNDARY_WORDS);
    assert_eq!(net.depth(), 5, "the circuit checks all rounds side by side");
    assert_eq!(net.and_count(), 24_552, "the design's own trimmed count");
    assert_eq!(ADVICE_WORDS, 176);
    assert_eq!(ADVICE_BITS, 5_632);
    for layer in &net.layers {
        let wires = layer.gates.iter().filter(|g| g.out.is_some()).count();
        assert_eq!(wires, layer.wires);
        // Wire gates precede check gates, so a wire slot is its gate index.
        let first_check = layer.gates.iter().position(|g| g.out.is_none());
        let last_wire = layer.gates.iter().rposition(|g| g.out.is_some());
        if let (Some(check), Some(wire)) = (first_check, last_wire) {
            assert!(check > wire, "wire gates precede check gates");
        }
    }
    let total_gates: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total_gates, 24_864);
}

#[test]
fn honest_compression_is_accepted() {
    let mut rng = Rng(7);
    let net = netlist();
    for _ in 0..4 {
        let cv: [u32; 8] = rng.words(8).try_into().unwrap();
        let block: [u32; 16] = rng.words(16).try_into().unwrap();
        let trace = compress(&cv, &block);
        let mut row = vec![0u32; BOUNDARY_WORDS];
        row[..8].copy_from_slice(&cv);
        row[8..24].copy_from_slice(&block);
        row[24..88].copy_from_slice(&trace.a);
        row[88..152].copy_from_slice(&trace.e);
        row[152..200].copy_from_slice(&trace.w[16..64]);
        row[200..208].copy_from_slice(&trace.out);
        let mut bits = Vec::new();
        for word in row {
            for bit in 0..32 {
                bits.push((word >> bit) & 1 == 1);
            }
        }
        let (_, checks) = net.evaluate(&bits);
        let failures: usize = checks
            .iter()
            .map(|c| c.iter().filter(|v| **v).count())
            .sum();
        assert_eq!(failures, 0, "every check gate accepts the honest values");
    }
}

#[test]
fn digest_matches_the_reference_implementation() {
    let messages: [&[u8]; 5] = [
        b"",
        b"abc",
        b"The quick brown fox jumps over the lazy dog",
        &[0u8; 55],
        &[0u8; 64],
    ];
    for message in messages {
        let mine = digest(message);
        let mut hasher = Sha256::new();
        hasher.update(message);
        let theirs: [u8; 32] = hasher.finalize().into();
        for (j, word) in mine.iter().enumerate() {
            let expected = u32::from_be_bytes([
                theirs[4 * j],
                theirs[4 * j + 1],
                theirs[4 * j + 2],
                theirs[4 * j + 3],
            ]);
            assert_eq!(*word, expected, "word {j} of the digest");
        }
    }
}

#[test]
fn tampered_advice_is_rejected() {
    let mut rng = Rng(11);
    let cv: [u32; 8] = rng.words(8).try_into().unwrap();
    let block: [u32; 16] = rng.words(16).try_into().unwrap();
    let trace = compress(&cv, &block);
    let mut row = vec![0u32; BOUNDARY_WORDS];
    row[..8].copy_from_slice(&cv);
    row[8..24].copy_from_slice(&block);
    row[24..88].copy_from_slice(&trace.a);
    row[88..152].copy_from_slice(&trace.e);
    row[152..200].copy_from_slice(&trace.w[16..64]);
    row[200..208].copy_from_slice(&trace.out);
    let net = netlist();
    row[50] ^= 1;
    let mut bits = Vec::new();
    for word in row {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    let (_, checks) = net.evaluate(&bits);
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert!(failures > 0, "one flipped advice bit breaks a check gate");
}

#[test]
fn prover_and_verifier_round_trip() {
    let mut rng = Rng(3);
    let log_instances = 2;
    let mut inputs = Vec::new();
    for _ in 0..(1 << log_instances) {
        inputs.push(CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
        });
    }
    let witness = generate_honest(log_instances, &inputs).unwrap();
    assert_eq!(witness.boundary.words.len(), 1 << log_instances);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();

    // The caller's authentication: the boundary table's extension at the opening
    // point equals the claimed value.
    let net = netlist();
    let table = witness
        .boundary
        .bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut rng = Rng(5);
    let log_instances = 1;
    let mut inputs = Vec::new();
    for _ in 0..(1 << log_instances) {
        inputs.push(CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
        });
    }
    let witness = generate_honest(log_instances, &inputs).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    let last = bad_claim.layers.len() - 1;
    bad_claim.layers[last].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_opening, &mut verifier).is_err());
}

#[test]
fn packed_and_matches_scalar_products() {
    let mut rng = Rng(9);
    for len in [16, 16 * 3 + 5, 2usize.pow(10)] {
        let a: Vec<bool> = (0..len).map(|_| rng.next() & 1 == 1).collect();
        let b: Vec<bool> = (0..len).map(|_| rng.next() & 1 == 1).collect();
        let scalar = packed::and_scalar(&a, &b);
        let packed_and = packed::and_packed(&a, &b);
        let logic: Vec<bool> = a.iter().zip(&b).map(|(x, y)| *x && *y).collect();
        assert_eq!(scalar, logic);
        assert_eq!(&packed_and[..len], logic.as_slice());
        assert_eq!(packed_and.len(), len.div_ceil(16) * 16);
    }
}

#[test]
fn honest_padding_compression_is_valid() {
    // The padding instances compress the initial chaining value under a zero block,
    // and generate_honest writes that compression's sequences into the padded rows.
    let trace = compress(&IV, &[0; 16]);
    let witness = generate_honest(0, &[]).unwrap();
    let row = &witness.boundary.words[0];
    assert_eq!(&row[24..88], &trace.a);
    assert_eq!(&row[88..152], &trace.e);
    assert_eq!(&row[152..200], &trace.w[16..64]);
    assert_eq!(&row[200..208], &trace.out);
    // A message whose only block is that zero block passes through the digest.
    let mut cv = IV;
    cv = compress(&cv, &[0; 16]).out;
    assert_eq!(cv, trace.out);
}

#[test]
fn witness_length_is_checked() {
    let inputs = vec![CompressInput {
        cv: IV,
        block: [0; 16],
    }];
    assert!(generate_honest(0, &inputs).is_ok());
    let too_many = (0..3)
        .map(|_| CompressInput {
            cv: IV,
            block: [0; 16],
        })
        .collect::<Vec<_>>();
    assert!(generate_honest(1, &too_many).is_err());
}

// The carry-hint variant: the depth-1 netlist the carry-hint zerocheck spec
// (`specs/carry-hint-zerocheck.md`) records.

#[test]
fn carry_hint_netlist_counts_match_the_design() {
    let net = netlist_carry_hint();
    assert_eq!(net.boundary_words, HINT_BOUNDARY_WORDS, "208 + 544 hints");
    assert_eq!(
        net.boundary_pad(),
        1024,
        "the 752-word boundary pads to 1024"
    );
    assert_eq!(net.boundary_log(), 15);
    assert_eq!(
        net.depth(),
        1,
        "every check reads boundary-linear forms: no wire anywhere"
    );
    assert_eq!(
        net.and_count(),
        22_696,
        "the same relations as the depth-5 netlist, split into two-addend checks"
    );
    assert_eq!(net.layers[0].wires, 0, "the depth-1 netlist has no wires");
    let total_gates: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total_gates, 23_296, "22,696 ANDs plus 600 linear gates");
    assert_eq!(net.layers.len(), 1);
}

#[test]
fn carry_hint_honest_compression_is_accepted() {
    let mut rng = Rng(17);
    let net = netlist_carry_hint();
    for _ in 0..4 {
        let input = CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
        };
        let witness = generate_honest_carry_hint(0, &[input]).unwrap();
        let row = &witness.boundary.words[0];
        let mut bits = Vec::new();
        for word in row {
            for bit in 0..32 {
                bits.push((word >> bit) & 1 == 1);
            }
        }
        let (_, checks) = net.evaluate(&bits);
        let failures: usize = checks
            .iter()
            .map(|c| c.iter().filter(|v| **v).count())
            .sum();
        assert_eq!(failures, 0, "every check gate accepts the honest hints");
    }
}

#[test]
fn carry_hint_tampered_advice_is_rejected() {
    let mut rng = Rng(19);
    let input = CompressInput {
        cv: rng.words(8).try_into().unwrap(),
        block: rng.words(16).try_into().unwrap(),
    };
    let witness = generate_honest_carry_hint(0, &[input]).unwrap();
    let mut row = witness.boundary.words[0].clone();
    let net = netlist_carry_hint();
    // A flipped hint bit breaks the partial sum's own two-addend check.
    row[HINTS + 3] ^= 1;
    let mut bits = Vec::new();
    for word in row {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    let (_, checks) = net.evaluate(&bits);
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert!(failures > 0, "one flipped hint bit breaks a check gate");
}

#[test]
fn carry_hint_prover_and_verifier_round_trip() {
    let mut rng = Rng(23);
    let log_instances = 2;
    let inputs: Vec<CompressInput> = (0..(1 << log_instances))
        .map(|_| CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
        })
        .collect();
    let witness = generate_honest_carry_hint(log_instances, &inputs).unwrap();
    assert_eq!(witness.boundary.words.len(), 1 << log_instances);
    assert_eq!(witness.boundary.words[0].len(), HINT_BOUNDARY_WORDS);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove_carry_hint(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify_carry_hint(log_instances, &proof, &mut verifier).unwrap();

    let net = netlist_carry_hint();
    let table = witness
        .boundary
        .bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn carry_hint_tampered_proofs_are_rejected() {
    let mut rng = Rng(29);
    let log_instances = 1;
    let inputs: Vec<CompressInput> = (0..(1 << log_instances))
        .map(|_| CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
        })
        .collect();
    let witness = generate_honest_carry_hint(log_instances, &inputs).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_carry_hint(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_carry_hint(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.layers[0].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_carry_hint(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_carry_hint(log_instances, &bad_opening, &mut verifier).is_err());
}

#[test]
fn hinted_sequences_match_the_plain_reference() {
    // The hinted reference computes the same compression as the plain one, and
    // its partial sums recombine: p2 = p1 + Ch, p3 = p2 + K, p4 = p3 + W, the
    // relations the depth-1 netlist checks.
    let mut rng = Rng(31);
    for _ in 0..3 {
        let cv: [u32; 8] = rng.words(8).try_into().unwrap();
        let block: [u32; 16] = rng.words(16).try_into().unwrap();
        let hinted = compress_with_hints(&cv, &block);
        assert_eq!(hinted.trace, compress(&cv, &block));
        for (t, hints) in hinted.round_hints.iter().enumerate() {
            let [p1, p2, p3, p4, ch, _maj, _p5] = *hints;
            assert_eq!(p2, p1.wrapping_add(ch), "p2 = p1 + Ch");
            assert_eq!(p3, p2.wrapping_add(K[t]), "p3 = p2 + K[t]");
            assert_eq!(p4, p3.wrapping_add(hinted.trace.w[t]), "p4 = p3 + W[t]");
        }
        for (k, hints) in hinted.schedule_hints.iter().enumerate() {
            let t = k + 16;
            let [q1, q2] = *hints;
            assert_eq!(q2, q1.wrapping_add(sigma0_of(hinted.trace.w[t - 15])));
            assert_eq!(hinted.trace.w[t], q2.wrapping_add(hinted.trace.w[t - 16]));
        }
    }
}

/// The schedule's small sigma-zero of a word, FIPS 180-4.
fn sigma0_of(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}
