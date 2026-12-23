// keep: (c) The zero-check kernel on vanishing and non-vanishing residuals.
// keep: (c) The kernel's packed products against the scalar products.
// keep: (a) The flat reduction round trip against the honest witness.
// keep: (e) Tampered witnesses and proofs rejected.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_flock::flock::{prove, verify};
use binary_jolt_flock::zerocheck::{prove_zerocheck, verify_zerocheck};
use binary_jolt_flock::Challenger;
use binary_jolt_flock::TestChallenger;
use binary_jolt_flock::{generate_honest, CompressInput, HonestWitness, F128};
use binary_jolt_sha256_gkr::sha256::netlist;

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

    fn bits(&mut self, len: usize) -> Vec<bool> {
        (0..len).map(|_| self.next() & 1 == 1).collect()
    }

    fn words(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }

    fn compress_input(&mut self) -> CompressInput {
        CompressInput {
            cv: self.words(8).try_into().unwrap(),
            block: self.words(16).try_into().unwrap(),
        }
    }
}

/// The multilinear extension of a table at a point whose first `skip`
/// coordinates cover the high bits of the index.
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

fn honest_witness(log: usize, rng: &mut Rng) -> HonestWitness {
    let inputs: Vec<CompressInput> = (0..(1usize << log)).map(|_| rng.compress_input()).collect();
    generate_honest(log, &inputs).unwrap()
}

#[test]
fn kernel_proves_vanishing_residuals() {
    let mut rng = Rng(17);
    let vars = 10;
    let a = rng.bits(1 << vars);
    let b = rng.bits(1 << vars);
    // The residual vanishes: c_o is the AND of the two inputs.
    let c_o: Vec<bool> = a.iter().zip(&b).map(|(x, y)| x & y).collect();
    let mut prover = TestChallenger::new();
    let tau: Vec<F128> = (0..vars).map(|_| prover.challenge()).collect();
    let (proof, challenges) = prove_zerocheck(&mut prover, &tau, &a, &b, &c_o, vars).unwrap();
    assert_eq!(challenges.len(), vars);
    assert_eq!(proof.messages.len(), vars);
    let mut verifier = TestChallenger::new();
    let tau_v: Vec<F128> = (0..vars).map(|_| verifier.challenge()).collect();
    assert_eq!(tau, tau_v, "the same transcript state draws the same point");
    let bound = verify_zerocheck(&mut verifier, &tau_v, vars, vars, &proof).unwrap();
    assert_eq!(bound.challenges, challenges);
}

#[test]
fn kernel_rejects_non_vanishing_residuals() {
    let mut rng = Rng(19);
    let vars = 8;
    let a = rng.bits(1 << vars);
    let b = rng.bits(1 << vars);
    let mut c_o: Vec<bool> = a.iter().zip(&b).map(|(x, y)| x & y).collect();
    c_o[3] ^= true;
    let mut prover = TestChallenger::new();
    let tau: Vec<F128> = (0..vars).map(|_| prover.challenge()).collect();
    let error = prove_zerocheck(&mut prover, &tau, &a, &b, &c_o, vars);
    assert!(matches!(
        error,
        Err(binary_jolt_flock::ProveError::NonVanishing)
    ));
}

#[test]
fn kernel_rejects_tampered_proofs() {
    let mut rng = Rng(23);
    let vars = 8;
    let a = rng.bits(1 << vars);
    let b = rng.bits(1 << vars);
    let c_o: Vec<bool> = a.iter().zip(&b).map(|(x, y)| x & y).collect();
    let mut prover = TestChallenger::new();
    let tau: Vec<F128> = (0..vars).map(|_| prover.challenge()).collect();
    let (proof, _) = prove_zerocheck(&mut prover, &tau, &a, &b, &c_o, vars).unwrap();

    let mut flipped = proof.clone();
    flipped.messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_zerocheck(&mut verifier, &tau, vars, vars, &flipped).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_zerocheck(&mut verifier, &tau, vars, vars, &bad_claim).is_err());

    let mut truncated = proof.clone();
    truncated.messages.truncate(3);
    let mut verifier = TestChallenger::new();
    assert!(verify_zerocheck(&mut verifier, &tau, vars, vars, &truncated).is_err());
}

#[test]
fn kernel_packed_products_match_scalar_products() {
    let mut rng = Rng(29);
    for len in [1 << 6, 1 << 10] {
        let a = rng.bits(len);
        let b = rng.bits(len);
        let even_a: Vec<bool> = a.iter().step_by(2).copied().collect();
        let even_b: Vec<bool> = b.iter().step_by(2).copied().collect();
        let packed = binary_jolt_sha256_gkr::packed::and_packed(&even_a, &even_b);
        let scalar: Vec<bool> = even_a.iter().zip(&even_b).map(|(x, y)| x & y).collect();
        assert_eq!(&packed[..len / 2], scalar.as_slice());
    }
}

#[test]
fn flat_reduction_round_trips() {
    let mut rng = Rng(3);
    let log_instances = 2;
    let witness = honest_witness(log_instances, &mut rng);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();

    // The caller's authentication: the flat table's extension at the opening
    // point equals the claimed value.
    let net = netlist();
    let flat_coords = net.boundary_words * 32 + net.layers.iter().map(|l| l.wires).sum::<usize>();
    let flat_pad = flat_coords.next_power_of_two();
    let n = 1usize << log_instances;
    assert_eq!(opening.point.len(), log_instances + 15);
    let mut table = vec![F128::from_raw(0); n * flat_pad];
    for (i, row) in witness.boundary.words.iter().enumerate() {
        let mut bits = vec![false; net.boundary_words * 32];
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                bits[word * 32 + bit] = (value >> bit) & 1 == 1;
            }
        }
        let (buses, _) = net.evaluate(&bits);
        bits.extend(buses.iter().flat_map(|bus| bus.iter().copied()));
        for (j, bit) in bits.iter().enumerate() {
            table[i * flat_pad + j] = F128::from_raw(u128::from(u8::from(*bit)));
        }
    }
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn reduction_counts_are_pinned() {
    let mut rng = Rng(31);
    let log_instances = 2;
    let witness = honest_witness(log_instances, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();
    let net = netlist();
    assert_eq!(proof.layers.len(), 5, "one zero-check per layer");
    let flat_coords = net.boundary_words * 32 + net.layers.iter().map(|l| l.wires).sum::<usize>();
    assert_eq!(flat_coords, 25_632, "boundary bits and wire bits");
    for (top, layer_proof) in proof.layers.iter().enumerate() {
        let layer = net.depth() - 1 - top;
        let gate_log = net.layers[layer].gates.len().next_power_of_two().ilog2() as usize;
        assert_eq!(
            layer_proof.messages.len(),
            log_instances + gate_log,
            "layer {}'s zero-check rounds",
            layer + 1
        );
    }
    assert_eq!(
        proof.final_check.messages.len(),
        log_instances + 15,
        "the final batching sum-check over the flat coordinate cube"
    );
    let elements: usize = proof
        .layers
        .iter()
        .map(|l| l.messages.len() * 4 + 3)
        .sum::<usize>()
        + proof.final_check.messages.len() * 3
        + 1;
    assert_eq!(elements, 355, "field elements");
}

#[test]
fn tampered_witness_is_rejected() {
    let mut rng = Rng(7);
    let log_instances = 2;
    let mut witness = honest_witness(log_instances, &mut rng);
    witness.boundary.words[0][50] ^= 1;
    let mut prover = TestChallenger::new();
    let error = prove(&mut prover, log_instances, &witness);
    assert!(
        matches!(error, Err(binary_jolt_flock::ProveError::NonVanishing)),
        "one flipped advice bit leaves a residual nonzero, so no proof exists"
    );
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut rng = Rng(5);
    let log_instances = 2;
    let witness = honest_witness(log_instances, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.layers[0].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.final_check.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_opening, &mut verifier).is_err());

    let mut truncated = proof.clone();
    truncated.layers.truncate(3);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &truncated, &mut verifier).is_err());
}

#[test]
fn witness_length_is_checked() {
    let witness = honest_witness(2, &mut Rng(9));
    let mut prover = TestChallenger::new();
    // The witness holds four rows; the batch claims eight.
    assert!(prove(&mut prover, 3, &witness).is_err());
}
