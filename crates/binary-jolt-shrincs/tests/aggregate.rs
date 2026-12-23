// keep: (a) The signature layer round trip against the sha2 reference.
// keep: (c) The pinned counts of the chunk values and the link batch.
// keep: (a) The aggregate proof round trip with authentic openings.
// keep: (e) Tampered signatures, chunks and proofs rejected.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_magnetar::r1cs::{DualR1cs, SEGMENT};
use binary_jolt_shrincs::aggregate::{
    chain_links, chain_routing, prove_aggregate, routing_tables, verify_aggregate, Item,
};
use binary_jolt_shrincs::ots::{
    chain, chunk_values, digest, h1, h1_words, verify, PrivateKey, PublicKey, Signature, CHUNKS,
    CHUNK_BYTES, STEPS,
};
use binary_jolt_sha256_gkr::sha256::netlist;
use binary_jolt_shrincs::{F128, TestChallenger};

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

    fn bytes(&mut self) -> [u8; CHUNK_BYTES] {
        let mut bytes = [0u8; CHUNK_BYTES];
        for byte in bytes.iter_mut() {
            *byte = self.next() as u8;
        }
        bytes
    }
}

/// The multilinear extension of a bit table at a point, least
/// significant coordinate first.
fn evaluate_bits(bits: &[bool], point: &[F128]) -> F128 {
    let mut folded: Vec<F128> = bits
        .iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect();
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

/// The multilinear extension of a field table at a point whose first
/// `skip` coordinates are the high bits of the index.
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

/// One signed item, owned, so the items can borrow it.
struct SignedSet {
    public: PublicKey,
    dig: [u8; CHUNK_BYTES],
    signature: Signature,
}

impl SignedSet {
    /// Keygen and sign one message from one seed.
    fn new(seed: u64, message: &str) -> Self {
        let mut rng = Rng(seed);
        let mut secret = vec![0u8; CHUNKS * CHUNK_BYTES];
        for byte in secret.iter_mut() {
            *byte = rng.next() as u8;
        }
        let private = PrivateKey::from_random(&secret);
        Self {
            public: private.public(),
            dig: digest(message.as_bytes()),
            signature: private.sign(&digest(message.as_bytes())),
        }
    }

    /// The aggregate item borrowing this set.
    fn item(&self) -> Item<'_> {
        Item {
            public: &self.public,
            digest: &self.dig,
            signature: &self.signature,
        }
    }
}

/// The signature layer: the compression view of the chain function
/// agrees with the reference, the scheme round trips, and the counts
/// are pinned.
#[test]
fn signature_layer_round_trip() {
    let mut rng = Rng(0x5eed_1111);
    let input = rng.bytes();

    // The compression view of H1 — the fixed netlist's own compress on
    // the padded block — equals the sha2 reference digest.
    let reference = h1(&input);
    let words = h1_words(&input);
    let mut bytes = [0u8; CHUNK_BYTES];
    for (word, chunk) in words.iter().zip(bytes.chunks_mut(4)) {
        chunk.copy_from_slice(&word.to_be_bytes());
    }
    assert_eq!(bytes, reference);

    // The scheme round trips: keygen, sign, verify.
    let set = SignedSet::new(0x5eed_2222, "the shrincs benchmark message");
    assert!(verify(&set.public, &set.dig, &set.signature));

    // A tampered digest does not verify.
    let mut other = set.dig;
    other[0] ^= 1;
    assert!(!verify(&set.public, &other, &set.signature));

    // The pinned counts: sixty-eight chunks, chains fifteen deep, the
    // chunk values in range, the link batch the chunk values select.
    let values = chunk_values(&set.dig);
    assert_eq!(values.len(), CHUNKS);
    assert!(values.iter().all(|value| *value <= STEPS as u8));
    let links = chain_links(&[set.item()]);
    assert_eq!(
        links.len(),
        values.iter().map(|value| *value as usize).sum::<usize>()
    );
}

/// The aggregate proof round trip on two items, with authentic openings.
#[test]
fn aggregate_round_trip() {
    let sets = [
        SignedSet::new(0x5eed_3333, "message zero"),
        SignedSet::new(0x5eed_4444, "message one"),
    ];
    let items: Vec<Item> = sets.iter().map(|set| set.item()).collect();

    let mut challenger = TestChallenger::new();
    let aggregate = prove_aggregate(&mut challenger, &items).unwrap();
    let mut verifier = TestChallenger::new();
    let claims = verify_aggregate(
        &mut verifier,
        &items,
        aggregate.log_instances,
        &aggregate.proof,
    )
    .unwrap();

    // The openings are authentic: the flat table's extension at the
    // opening point equals the claimed value.
    let rcs = DualR1cs::new();
    let net = netlist();
    let log_padded = aggregate.log_instances.max(SEGMENT.ilog2() as usize);
    let coord_pad = rcs.coords().next_power_of_two();
    let instances = 1usize << aggregate.log_instances;
    let mut table = vec![F128::from_raw(0); instances * coord_pad];
    for (i, row) in aggregate.witness.boundary.words.iter().enumerate() {
        let mut bits = vec![false; rcs.boundary_bits()];
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                bits[word * 32 + bit] = value >> bit & 1 == 1;
            }
        }
        let (buses, _) = net.evaluate(&bits);
        let flat = rcs.flat_witness(&bits, &buses);
        for (j, bit) in flat.iter().enumerate() {
            table[i * coord_pad + j] = F128::from_raw(u128::from(u8::from(*bit)));
        }
    }
    let evaluated = evaluate_extension(&table, &claims.opening.point, log_padded);
    assert_eq!(evaluated, claims.opening.value, "the opening is authentic");

    // The routing openings against the boundary slices.
    let links = chain_links(&items);
    let (source, target) =
        routing_tables(&aggregate.witness.boundary, aggregate.log_instances, &links);
    assert_eq!(
        evaluate_bits(&target, &claims.routing.target_point),
        claims.routing.target_value,
        "the routing target opening is authentic"
    );
    assert_eq!(
        evaluate_bits(&source, &claims.routing.source_point),
        claims.routing.source_value,
        "the routing source opening is authentic"
    );

    // The pinned routing counts: every continuation link's block bits
    // route from its predecessor's outputs; every head, pad tail and
    // chain end is a public constant.
    let routing = chain_routing(&links);
    let heads = links.iter().filter(|link| link.head.is_some()).count();
    assert_eq!(routing.routed_targets(), (links.len() - heads) * 256);
}

/// Tampered items and proofs are rejected.
#[test]
fn tampering_rejected() {
    let sets = [
        SignedSet::new(0x5eed_5555, "message zero"),
        SignedSet::new(0x5eed_6666, "message one"),
    ];
    let items: Vec<Item> = sets.iter().map(|set| set.item()).collect();
    let mut challenger = TestChallenger::new();
    let aggregate = prove_aggregate(&mut challenger, &items).unwrap();
    let mut verifier = TestChallenger::new();
    assert!(verify_aggregate(
        &mut verifier,
        &items,
        aggregate.log_instances,
        &aggregate.proof
    )
    .is_ok());

    // A tampered compression message is rejected.
    let mut proof = aggregate.proof.clone();
    proof.compression.outer.messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    let result = verify_aggregate(&mut verifier, &items, aggregate.log_instances, &proof);
    assert!(matches!(
        result.unwrap_err(),
        binary_jolt_shrincs::VerifierError::Compression
    ));

    // A tampered routing message is rejected.
    let mut proof = aggregate.proof.clone();
    proof.routing.outer_messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    let result = verify_aggregate(&mut verifier, &items, aggregate.log_instances, &proof);
    assert!(matches!(
        result.unwrap_err(),
        binary_jolt_shrincs::VerifierError::Routing
    ));

    // A tampered routing claim is rejected.
    let mut proof = aggregate.proof.clone();
    proof.routing.target_claim += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    let result = verify_aggregate(&mut verifier, &items, aggregate.log_instances, &proof);
    assert!(matches!(
        result.unwrap_err(),
        binary_jolt_shrincs::VerifierError::Routing
    ));

    // A bad signature never proves.
    let mut set = SignedSet::new(0x5eed_7777, "another message");
    set.signature.chunks[0] = chain(&set.signature.chunks[0], 1);
    let mut challenger = TestChallenger::new();
    let result = prove_aggregate(&mut challenger, &[set.item()]);
    assert!(matches!(
        result,
        Err(binary_jolt_shrincs::ProveError::Verification)
    ));
}
