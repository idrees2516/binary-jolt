// keep: (c) The queue backend round trip on every family, mixed and alone.
// keep: (c) The queue head rejects proofs of other queues and shapes.
// keep: (e) Tampered witnesses and proofs rejected, per family.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_flock::flock::prove_family;
use binary_jolt_flock::queue::{
    generate_queue_witness, prove_queue, verify_queue, Family, PortCall, PortCallQueue,
};
use binary_jolt_flock::TestChallenger;
use binary_jolt_flock::F128;
use binary_jolt_sha256_gkr::netlist::Netlist;

/// A tiny deterministic generator.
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

    fn port_call(&mut self, family: Family) -> PortCall {
        match family {
            Family::Sha256Compression => PortCall::Sha256 {
                cv: self.words(8).try_into().unwrap(),
                block: self.words(16).try_into().unwrap(),
            },
            Family::KeccakF1600 => PortCall::KeccakF1600 {
                state: std::array::from_fn(|_| self.next()),
            },
            Family::MerkleStep => PortCall::MerkleStep {
                left: self.words(8).try_into().unwrap(),
                right: self.words(8).try_into().unwrap(),
            },
        }
    }
}

/// The flat table of one family's witness: the boundary rows' bits and the
/// netlist's wire buses, padded to the flat table's width.
fn flat_table(
    net: &Netlist,
    witness: &binary_jolt_sha256_gkr::witness::HonestWitness,
) -> Vec<F128> {
    let boundary_bits = net.boundary_words * 32;
    let wires: usize = net.layers.iter().map(|layer| layer.wires).sum();
    let flat_pad = (boundary_bits + wires).next_power_of_two();
    let mut table = vec![F128::from_raw(0); witness.boundary.words.len() * flat_pad];
    for (i, row) in witness.boundary.words.iter().enumerate() {
        let mut bits = vec![false; boundary_bits];
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                bits[word * 32 + bit] = (value >> bit) & 1 == 1;
            }
        }
        let (buses, _) = net.evaluate(&bits);
        bits.extend(buses.iter().flatten().copied());
        for (j, bit) in bits.iter().enumerate() {
            table[i * flat_pad + j] = F128::from_raw(u128::from(u8::from(*bit)));
        }
    }
    table
}

/// The multilinear extension of a table at an opening point whose first
/// `skip` coordinates are the instance cube's.
fn evaluate_extension(table: &[F128], point: &[F128], instances: usize) -> F128 {
    let per_row = table.len() / instances;
    let rows: Vec<F128> = (0..instances)
        .map(|i| {
            let row = &table[i * per_row..(i + 1) * per_row];
            let mut folded = row.to_vec();
            for r in &point[instances.ilog2() as usize..] {
                folded = fold(&folded, *r);
            }
            folded[0]
        })
        .collect();
    let mut folded = rows;
    for r in &point[..instances.ilog2() as usize] {
        folded = fold(&folded, *r);
    }
    folded[0]
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}

/// One family's honest queue of `count` calls.
fn family_queue(family: Family, count: usize) -> PortCallQueue {
    let mut rng = Rng(0xfeed_beef_cafe_f00d + family as u64);
    let mut queue = PortCallQueue::new();
    for _ in 0..count {
        queue.push(rng.port_call(family));
    }
    queue
}

// keep: (a) Every family's flat reduction round trips through the queue
// backend, and the opening authenticates against the family's flat table.
#[test]
fn every_family_round_trips() {
    for family in Family::ALL {
        let log = 2;
        let queue = family_queue(family, 3);
        let witness = generate_queue_witness(&queue, log).unwrap();
        let mut prover = TestChallenger::new();
        let proof = prove_queue(&mut prover, &queue, log, &witness).unwrap();
        let mut verifier = TestChallenger::new();
        let openings = verify_queue(&mut verifier, &queue, log, &proof).unwrap();
        assert_eq!(openings.len(), 1, "one family, one opening");
        let net = family.netlist();
        let family_witness = witness.family_witness(family).unwrap();
        let table = flat_table(net, family_witness);
        let opening = &openings[0].opening;
        assert_eq!(
            evaluate_extension(&table, &opening.point, 1 << log),
            opening.value,
            "the opening authenticates against the family's flat table"
        );
    }
}

// keep: (a) A mixed queue proves all three families on one challenger.
#[test]
fn mixed_queue_round_trips() {
    let log = 2;
    let mut rng = Rng(0x5eed_1234);
    let mut queue = PortCallQueue::new();
    for family in Family::ALL {
        for _ in 0..3 {
            queue.push(rng.port_call(family));
        }
    }
    assert_eq!(queue.total(), 9);
    let witness = generate_queue_witness(&queue, log).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_queue(&mut prover, &queue, log, &witness).unwrap();
    assert_eq!(proof.families.len(), 3);
    let mut verifier = TestChallenger::new();
    let openings = verify_queue(&mut verifier, &queue, log, &proof).unwrap();
    assert_eq!(openings.len(), 3);
    for opening in openings {
        let net = opening.family.netlist();
        let family_witness = witness.family_witness(opening.family).unwrap();
        let table = flat_table(net, family_witness);
        assert_eq!(
            evaluate_extension(&table, &opening.opening.point, 1 << log),
            opening.opening.value
        );
    }
}

// keep: (a) The queue's padding: fewer calls than the batch dimension still
// proves and verifies.
#[test]
fn queue_pads_beyond_the_calls() {
    let log = 3;
    let queue = family_queue(Family::MerkleStep, 5);
    let witness = generate_queue_witness(&queue, log).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_queue(&mut prover, &queue, log, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    let openings = verify_queue(&mut verifier, &queue, log, &proof).unwrap();
    assert_eq!(openings.len(), 1);
}

// keep: (e) A tampered witness row fails the prove path: no proof exists.
// The Keccak family is the exception that proves the rule: its netlist has
// no check gates — the permutation is fully determined, so every boundary is
// a valid instance and soundness rides the caller's committed state, which
// the opening's authentication against the flat table covers.
#[test]
fn tampered_witness_fails_to_prove() {
    for family in [Family::Sha256Compression, Family::MerkleStep] {
        let log = 1;
        let queue = family_queue(family, 2);
        let witness = generate_queue_witness(&queue, log).unwrap();
        let mut row = witness
            .family_witness(family)
            .unwrap()
            .boundary
            .words
            .clone();
        row[0][0] ^= 1;
        let tampered = binary_jolt_sha256_gkr::witness::HonestWitness {
            boundary: binary_jolt_sha256_gkr::witness::Boundary { words: row },
        };
        let mut prover = TestChallenger::new();
        assert!(
            prove_family(
                &mut prover,
                family.netlist(),
                family.label(),
                log,
                &tampered
            )
            .is_err(),
            "{family:?}'s tampered row cannot be proved"
        );
    }
}

// keep: (e) A queue proof of one queue does not verify for another.
#[test]
fn queue_proofs_do_not_cross_queues() {
    let log = 2;
    let queue = family_queue(Family::Sha256Compression, 3);
    let witness = generate_queue_witness(&queue, log).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_queue(&mut prover, &queue, log, &witness).unwrap();

    let other = family_queue(Family::Sha256Compression, 4);
    let mut verifier = TestChallenger::new();
    assert!(verify_queue(&mut verifier, &other, log, &proof).is_err());

    let mut other_verifier = TestChallenger::new();
    assert!(verify_queue(&mut other_verifier, &queue, log + 1, &proof).is_err());
}

// keep: (e) A family proof cannot be spliced into another family's segment.
#[test]
fn family_proofs_do_not_cross_families() {
    let log = 2;
    let queue = family_queue(Family::Sha256Compression, 3);
    let witness = generate_queue_witness(&queue, log).unwrap();
    let mut prover = TestChallenger::new();
    let mut proof = prove_queue(&mut prover, &queue, log, &witness).unwrap();
    // Splice the SHA-256 proof in as a Keccak segment.
    proof.families[0].family = Family::KeccakF1600;
    let mut verifier = TestChallenger::new();
    assert!(verify_queue(&mut verifier, &queue, log, &proof).is_err());
}
