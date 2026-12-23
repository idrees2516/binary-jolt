// keep: (c) The routing tensor's counts against the netlist's own.
// keep: (c) The subword walk's storage against the packed kernel's packing.
// keep: (a) Prover and verifier round trip on the routed reduction.
// keep: (a) A batch below one segment round trips through the padding.
// keep: (e) Tampered witnesses rejected before any message is sent.
// keep: (e) Tampered proofs rejected by the verifier.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_router::routed::{prove, verify};
use binary_jolt_router::tensor::{Family, RoutingTensor, SubwordWalk, SEGMENT};
use binary_jolt_router::{generate_honest, CompressInput, HonestWitness, F128};
use binary_jolt_router::{Challenger, TestChallenger};
use binary_jolt_sha256_gkr::packed;
use binary_jolt_sha256_gkr::sha256::{compress, IV};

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
fn routing_tensor_counts_are_pinned() {
    let tensor = RoutingTensor::new();
    let net = tensor.netlist();
    assert_eq!(tensor.boundary_bits(), 6_656);
    assert_eq!(tensor.wires_total(), 18_976, "the wire gates' outputs");
    assert_eq!(tensor.check_gates(), 5_888, "the check gates");
    assert_eq!(
        tensor.entries().len(),
        450_424,
        "one entry per term of every gate form"
    );
    assert_eq!(
        tensor.entries_st(),
        311_608,
        "the R_st family: the boundary terms by their low-order address"
    );
    assert_eq!(
        tensor.entries_sh(),
        138_816,
        "the R_sh family: the wire terms by the shift extension"
    );
    assert_eq!(
        tensor.entries_st() + tensor.entries_sh(),
        tensor.entries().len(),
        "the two families partition the tensor"
    );
    for entry in tensor.entries() {
        let family = entry.family();
        let expected = match entry.term {
            binary_jolt_sha256_gkr::netlist::Term::Wire { .. } => Family::ShiftExtension,
            binary_jolt_sha256_gkr::netlist::Term::Boundary { .. } => Family::SubwordStorage,
        };
        assert_eq!(family, expected);
    }
    // The stage schedule: the deepest layer is all check gates and holds
    // no wires, so the routed stages walk the four claimed layers below it.
    assert_eq!(net.layers[4].wires, 0, "layer 5 is all check gates");
    assert_eq!(
        tensor.stage_layers(),
        vec![4, 3, 2, 1],
        "the layers whose buses receive claims, deepest first"
    );
}

#[test]
fn subword_walk_is_the_inc_keying() {
    assert_eq!(SubwordWalk::offset(18), 2, "the low-order address bits");
    assert_eq!(SubwordWalk::segment(18), 1, "the address above the subword");
    assert_eq!(SubwordWalk::inc(15), 16, "Inc carries into the segment");
    assert_eq!(SubwordWalk::inc(31), 32);
    assert_eq!(SubwordWalk::LOG, 4, "sixteen instances per segment");
    let walk = SubwordWalk::walk(2);
    assert_eq!(walk.len(), SEGMENT);
    for (current, next) in walk.iter().zip(walk.iter().skip(1)) {
        assert_eq!(SubwordWalk::inc(*current), *next);
    }
    // The storage view: the R_st family's packing of one coordinate over the
    // walk is the packed kernel's own packing, each bit stored at its
    // low-order address.
    let mut rng = Rng(11);
    let bits: Vec<bool> = (0..SEGMENT).map(|_| rng.next() & 1 == 1).collect();
    let stored = SubwordWalk::store(&bits);
    assert_eq!(stored, packed::pack_bits(&bits)[0]);
    assert_eq!(
        packed::unpack_bits(&[stored]),
        bits,
        "the walk enumerates the packed word's cells"
    );
}

#[test]
fn honest_batch_round_trips() {
    let mut rng = Rng(3);
    let log_instances = 4;
    let witness = honest_witness(log_instances, &mut rng);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
    assert_eq!(
        opening.point.len(),
        log_instances.max(4) + 13,
        "the padded instance coordinates and the boundary coordinate cube"
    );

    // The caller's authentication: the boundary table's extension at the
    // opening point equals the claimed value. The committed table is the
    // boundary bits alone — the layered GKR's own boundary.
    let tensor = RoutingTensor::new();
    let net = tensor.netlist();
    let coord_pad = tensor.boundary_bits().next_power_of_two();
    let n = 1usize << log_instances.max(4);
    let mut table = vec![F128::from_raw(0); n * coord_pad];
    for (i, row) in witness.boundary.words.iter().enumerate() {
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                table[i * coord_pad + word * 32 + bit] =
                    F128::from_raw(u128::from((value >> bit) & 1));
            }
        }
    }
    let _ = net;
    let evaluated = evaluate_extension(&table, &opening.point, 4);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn batch_below_a_segment_round_trips() {
    let mut rng = Rng(6);
    let log_instances = 2;
    let witness = honest_witness(log_instances, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
    assert_eq!(
        opening.point.len(),
        4 + 13,
        "the padded batch of one segment"
    );
}

#[test]
fn tampered_witness_is_rejected() {
    let mut rng = Rng(7);
    let log_instances = 4;
    let mut witness = honest_witness(log_instances, &mut rng);
    witness.boundary.words[0][50] ^= 1;
    let mut prover = TestChallenger::new();
    let error = prove(&mut prover, log_instances, &witness);
    assert!(
        matches!(error, Err(binary_jolt_router::ProveError::NonVanishing)),
        "one flipped advice bit leaves a check gate nonzero, so no proof exists"
    );
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut rng = Rng(5);
    let log_instances = 4;
    let witness = honest_witness(log_instances, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.check.messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.check.claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_claim, &mut verifier).is_err());

    let mut layer_flip = proof.clone();
    layer_flip.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &layer_flip, &mut verifier).is_err());

    let mut bad_reveal = proof.clone();
    bad_reveal.reveals[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_reveal, &mut verifier).is_err());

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

#[test]
fn padding_row_is_the_zero_block_compression() {
    let trace = compress(&IV, &[0; 16]);
    let row = binary_jolt_router::routed::padding_row();
    assert_eq!(&row[24..88], &trace.a);
    assert_eq!(&row[88..152], &trace.e);
    assert_eq!(&row[152..200], &trace.w[16..64]);
    assert_eq!(&row[200..208], &trace.out);
}

#[test]
fn stage_and_reveal_counts_are_pinned() {
    let mut rng = Rng(4);
    let witness = honest_witness(4, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, 4, &witness).unwrap();
    assert_eq!(proof.layers.len(), 4, "one stage per claimed layer");
    assert_eq!(
        proof.reveals.len(),
        15,
        "ten wire claims and five source claims"
    );
    let elements = proof.check.messages.len() * 4
        + 3
        + proof
            .layers
            .iter()
            .map(|l| l.messages.len() * 4 + 3)
            .sum::<usize>()
        + proof.reveals.len()
        + proof.final_check.messages.len() * 3
        + 1;
    assert_eq!(elements, 410, "field elements at one segment");
}
