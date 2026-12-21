// keep: (c) The fixed netlist's counts against the design's estimate.
// keep: (c) Honest compression values accepted, against the ripemd160 reference.
// keep: (e) Tampered advice rejected by the netlist's checks.
// keep: (a) Prover and verifier round trip on the full reduction.
// keep: (e) Tampered proofs rejected by the verifier.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_ripemd160_gkr::ripemd160::{compress, digest, netlist, IV};
use binary_jolt_ripemd160_gkr::sumcheck::{prove, verify};
use binary_jolt_ripemd160_gkr::Challenger;
use binary_jolt_ripemd160_gkr::TestChallenger;
use binary_jolt_ripemd160_gkr::{
    generate_honest, CompressInput, BOUNDARY_WORDS, T_LEFT, T_RIGHT, W_LEFT, W_RIGHT,
};
use binary_jolt_ripemd160_gkr::F128;
use ripemd::{Ripemd160, Digest as RipemdDigest};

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
    assert_eq!(net.depth(), 4, "the circuit checks both lines side by side");
    // One hundred sixty steps of ~125 ANDs (the W and T checks and the f gates)
    // plus the five three-addend finalization sums: about twenty-four thousand,
    // SHA-256's own count.
    assert_eq!(net.and_count(), 24_086, "the checked-sum estimate");
    for layer in &net.layers {
        let wires = layer.gates.iter().filter(|g| g.out.is_some()).count();
        assert_eq!(wires, layer.wires);
        let first_check = layer.gates.iter().position(|g| g.out.is_none());
        let last_wire = layer.gates.iter().rposition(|g| g.out.is_some());
        if let (Some(check), Some(wire)) = (first_check, last_wire) {
            assert!(check > wire, "wire gates precede check gates");
        }
    }
}

#[test]
fn honest_compression_is_accepted() {
    let mut rng = Rng(7);
    let net = netlist();
    for _ in 0..4 {
        let cv: [u32; 5] = rng.words(5).try_into().unwrap();
        let block: [u32; 16] = rng.words(16).try_into().unwrap();
        let trace = compress(&cv, &block);
        let mut row = vec![0u32; BOUNDARY_WORDS];
        row[..5].copy_from_slice(&cv);
        row[5..21].copy_from_slice(&block);
        row[W_LEFT..W_LEFT + 80].copy_from_slice(&trace.w_left);
        row[W_RIGHT..W_RIGHT + 80].copy_from_slice(&trace.w_right);
        row[T_LEFT..T_LEFT + 80].copy_from_slice(&trace.t_left);
        row[T_RIGHT..T_RIGHT + 80].copy_from_slice(&trace.t_right);
        row[341..346].copy_from_slice(&trace.out);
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
    let messages: [&[u8]; 6] = [
        b"",
        b"abc",
        b"message digest",
        b"The quick brown fox jumps over the lazy dog",
        &[0u8; 55],
        &[0u8; 64],
    ];
    for message in messages {
        let mine = digest(message);
        let mut hasher = Ripemd160::new();
        hasher.update(message);
        let theirs: [u8; 20] = hasher.finalize().into();
        for (j, word) in mine.iter().enumerate() {
            let expected = u32::from_le_bytes([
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
    let cv: [u32; 5] = rng.words(5).try_into().unwrap();
    let block: [u32; 16] = rng.words(16).try_into().unwrap();
    let trace = compress(&cv, &block);
    let mut row = vec![0u32; BOUNDARY_WORDS];
    row[..5].copy_from_slice(&cv);
    row[5..21].copy_from_slice(&block);
    row[W_LEFT..W_LEFT + 80].copy_from_slice(&trace.w_left);
    row[W_RIGHT..W_RIGHT + 80].copy_from_slice(&trace.w_right);
    row[T_LEFT..T_LEFT + 80].copy_from_slice(&trace.t_left);
    row[T_RIGHT..T_RIGHT + 80].copy_from_slice(&trace.t_right);
    row[341..346].copy_from_slice(&trace.out);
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
            cv: rng.words(5).try_into().unwrap(),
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
    let table = witness.boundary.bit_table(log_instances);
    assert_eq!(opening.point.len(), log_instances + 14);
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
            cv: rng.words(5).try_into().unwrap(),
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
fn honest_padding_compression_is_valid() {
    // The padding instances compress the initial chaining value under a zero
    // block, and generate_honest writes that compression's sums into the padded
    // rows.
    let trace = compress(&IV, &[0; 16]);
    let witness = generate_honest(0, &[]).unwrap();
    let row = &witness.boundary.words[0];
    assert_eq!(&row[21..101], &trace.w_left);
    assert_eq!(&row[101..181], &trace.w_right);
    assert_eq!(&row[181..261], &trace.t_left);
    assert_eq!(&row[261..341], &trace.t_right);
    assert_eq!(&row[341..346], &trace.out);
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
