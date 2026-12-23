//! The signature aggregation lane: the quasi-aggregation of the
//! hash-based signatures through one compression proof.
//!
//! Hash-based one-time signatures have no algebraic aggregation — the
//! signature bytes do not combine — so the aggregation this lane
//! resolves is of the *verification work*: every link of every chain is
//! one compression of the fixed netlist, and one Virtual Spartan proof
//! over the whole batch of links covers them all. The quasi-integration
//! is exactly this: the aggregate proof replaces the verifier's
//! recomputation of `N` signatures' `≈ 510·N` chain links with one
//! proof whose statement is
//!
//! - the batch's compressions are honest — the flat rows of the dual
//!   R1CS hold on the flat witness table, the magnetar reduction's own
//!   statement, authenticated by the single opening it leaves;
//! - the flat table's block columns chain as the verifications require —
//!   one BinaryRouter routing check whose sparse tensor routes each
//!   continuation link's block bits from its predecessor's output bits,
//!   whose chain heads read the public signature chunks as extension
//!   constants, and whose chain ends read the public key chunks the same
//!   way;
//! - and the digest relation — the message's SHA-256, the nibble split
//!   and the checksum — is public, one compression per message the
//!   verifier does itself.
//!
//! The verification of `N` signatures then costs one digest compression,
//! one compression-proof verification and one routing-proof verification,
//! plus the caller's authentications of the openings, in place of
//! `≈ 510·N` recomputed links. The trade is measured, not promised: the
//! proof-side work is the prover's recomputation of the same links plus
//! the reduction, and the verifier's two sum-check walks are heavier
//! than a small batch's plain verification — the crossover is the
//! benchmark's to report.
//!
//! # Security
//!
//! The statement's pieces carry the family's own caveat: the compression
//! reduction and the routing check are completeness- and soundness-critical
//! protocols without a Fiat-Shamir analysis — the challenger contracts
//! are the caller's — and the openings they leave are ordinary
//! multilinear evaluations the caller authenticates against its
//! commitment. In this crate's tests and benchmark the flat boundary
//! table stands in for the commitment oracle, as the magnetar crate's
//! own tests do. The scheme layer is the classic W-OTS structure over
//! the one-compression SHA-256 under the ROM; the one-time discipline
//! is the caller's.

use crate::ots::{
    chunk_values, h1, h1_input, verify as verify_signature, PublicKey, Signature, CHUNK_BYTES,
};
use crate::{ProveError, VerifierError};
use binary_jolt_magnetar::virtual_spartan as magnetar;
use binary_jolt_router::routing::{prove_routing, verify_routing, RoutingClaims, RoutingProof};
use binary_jolt_router::tensor::RoutingTable;
use binary_jolt_sha256_gkr::witness::{generate_honest, Boundary, CompressInput, HonestWitness};

/// The challenger contract both reductions ride: the magnetar's and the
/// router's, one type.
pub trait Challenger:
    magnetar::Challenger + binary_jolt_router::routing::Challenger
{
}

impl<T> Challenger for T where
    T: magnetar::Challenger + binary_jolt_router::routing::Challenger
{
}

/// One aggregated item: a public key, a digest and a signature.
#[derive(Clone)]
pub struct Item<'a> {
    /// The signer's public key.
    pub public: &'a PublicKey,
    /// The message digest the signature attests.
    pub digest: &'a [u8; CHUNK_BYTES],
    /// The signature over the digest.
    pub signature: &'a Signature,
}

/// One link of one chain, as placed in the batch: the compression
/// instance, the public chunk when the link starts its chain, and the
/// public chunk when it ends one.
#[derive(Clone, Debug)]
pub struct Link {
    /// The link's compression input.
    pub input: CompressInput,
    /// The chain head's public chunk when this link starts a chain.
    pub head: Option<[u8; CHUNK_BYTES]>,
    /// The chain end's public chunk when this link ends a chain.
    pub end: Option<[u8; CHUNK_BYTES]>,
}

/// The batch's links in order: every chain's links, one chain after the
/// other, the chains of one item's chunks consecutive. Zero-value chunks
/// need no link — their signature chunk already is the public chunk, a
/// clear check the verifier does.
#[must_use]
pub fn chain_links(items: &[Item<'_>]) -> Vec<Link> {
    let mut links = Vec::new();
    for item in items {
        let values = chunk_values(item.digest);
        for (chunk_index, (chunk, &value)) in item
            .signature
            .chunks
            .iter()
            .zip(&values)
            .enumerate()
        {
            if value == 0 {
                continue;
            }
            let mut current = *chunk;
            for step in 0..value {
                links.push(Link {
                    input: h1_input(&current),
                    head: (step == 0).then_some(*chunk),
                    end: (step == value - 1).then_some(item.public.chunks[chunk_index]),
                });
                current = h1(&current);
            }
        }
    }
    links
}

/// The routing table of a link batch: the chaining routes, the public
/// chain-head and chain-end constants, and the fixed pad tail.
#[must_use]
pub fn chain_routing(links: &[Link]) -> RoutingTable {
    let instances = links.len();
    let ends = links.iter().filter(|link| link.end.is_some()).count();
    let targets = (instances * 512 + ends * 256).next_power_of_two().max(2);
    let sources = (instances * 256).next_power_of_two().max(2);
    let mut routing = RoutingTable::with_constants(targets, sources);

    // The block column's first half: the chain head reads the public
    // signature chunk, the continuation reads its predecessor's output.
    let mut predecessor: Option<usize> = None;
    for (j, link) in links.iter().enumerate() {
        let target_base = j * 512;
        match link.head {
            Some(head) => {
                for (p, bit) in chunk_boundary_bits(&head).iter().enumerate() {
                    routing.set_constant(target_base + p, *bit);
                }
            }
            None => {
                if let Some(prev) = predecessor {
                    for b in 0..256 {
                        routing.set_source(target_base + b, prev * 256 + b);
                    }
                }
            }
        }
        predecessor = Some(j);
    }

    // The block column's second half: the fixed pad of a thirty-two-byte
    // string's compression — the `0x80` byte, zeros and the bit length.
    let pad_bits = pad_tail_bits();
    for j in 0..instances {
        let target_base = j * 512;
        for (b, bit) in pad_bits.iter().enumerate() {
            routing.set_constant(target_base + 256 + b, *bit);
        }
    }

    // The chain ends: the end link's output bits read the public key
    // chunk, as constant targets after the block columns.
    let mut end_slot = instances * 512;
    for link in links {
        if let Some(end) = link.end {
            for (p, bit) in chunk_boundary_bits(&end).iter().enumerate() {
                routing.set_constant(end_slot + p, *bit);
            }
            end_slot += 256;
        }
    }
    routing
}

/// A chunk's boundary bit order: the block's first eight words — each
/// the chunk's four bytes big-endian, the word's bits least significant
/// first — as the flat boundary table lays them.
fn chunk_boundary_bits(chunk: &[u8; CHUNK_BYTES]) -> Vec<bool> {
    chunk
        .chunks(4)
        .flat_map(|bytes| {
            let word = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            (0..32).map(move |bit| word >> bit & 1 == 1)
        })
        .collect()
}

/// The fixed pad tail of every link's block: bytes 32..64 of the padded
/// block, as bits.
fn pad_tail_bits() -> Vec<bool> {
    let block = crate::ots::pad_block(&[0u8; CHUNK_BYTES]);
    let mut bits = Vec::with_capacity(256);
    for word in &block[8..16] {
        for bit in 0..32 {
            bits.push(word >> bit & 1 == 1);
        }
    }
    bits
}

/// The target and source bit tables of a link batch, cut from the
/// boundary table the honest witness holds.
///
/// The source table is every link's output column, zero-padded; the
/// target table is every link's block column followed by the chain
/// ends' output columns, zero-padded.
#[must_use]
pub fn routing_tables(
    boundary: &Boundary,
    log_instances: usize,
    links: &[Link],
) -> (Vec<bool>, Vec<bool>) {
    let _ = log_instances;
    let stride = 256 * 32;
    // The boundary's bit view: one row of 208 words per instance, the
    // least significant bit of each word first.
    let mut boundary_bits = vec![false; boundary.words.len() * stride];
    for (j, row) in boundary.words.iter().enumerate() {
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                boundary_bits[j * stride + word * 32 + bit] = value >> bit & 1 == 1;
            }
        }
    }
    let instances = links.len();
    let ends = links.iter().filter(|link| link.end.is_some()).count();

    // The source table: every link's output column, zero-padded.
    let sources = (instances * 256).next_power_of_two().max(2);
    let mut source = vec![false; sources];
    for j in 0..instances {
        for b in 0..256 {
            source[j * 256 + b] = boundary_bits[j * stride + (200 + b / 32) * 32 + b % 32];
        }
    }

    // The target table: every link's block column, the chain ends'
    // output columns, zero-padded.
    let targets = (instances * 512 + ends * 256).next_power_of_two().max(2);
    let mut target = vec![false; targets];
    for j in 0..instances {
        for b in 0..512 {
            target[j * 512 + b] = boundary_bits[j * stride + (8 + b / 32) * 32 + b % 32];
        }
    }
    let mut end_slot = instances * 512;
    for (j, link) in links.iter().enumerate() {
        if link.end.is_some() {
            for b in 0..256 {
                target[end_slot + b] = boundary_bits[j * stride + (200 + b / 32) * 32 + b % 32];
            }
            end_slot += 256;
        }
    }
    (source, target)
}

/// A complete aggregate proof: the compression proof over the batch and
/// the routing proof of the chaining.
#[derive(Clone, Debug)]
pub struct AggregateProof {
    /// The Virtual Spartan proof over the batch's compressions.
    pub compression: magnetar::Proof,
    /// The BinaryRouter proof of the chaining.
    pub routing: RoutingProof,
}

/// An aggregate's proof-side material: the proof, the batch dimension
/// and the honest witness the flat table's authentication reads.
///
/// The witness is host-side material for the benchmark's
/// commitment-oracle stand-in; it is not part of the proof.
pub struct Aggregate {
    /// The proof itself.
    pub proof: AggregateProof,
    /// The batch dimension, in powers of two.
    pub log_instances: usize,
    /// The honest boundary of the batch: the commitment-oracle stand-in.
    pub witness: HonestWitness,
}

/// Prove one aggregate: every link of every chain, one compression proof
/// and one routing proof.
///
/// Bind the commitment digest of the flat table to the challenger before
/// calling.
///
/// # Errors
/// Returns [`ProveError`] when an item does not verify in the clear —
/// no proof exists — or the reduction rejects the witness.
pub fn prove_aggregate<T: Challenger>(
    challenger: &mut T,
    items: &[Item<'_>],
) -> Result<Aggregate, ProveError> {
    // The prover verifies the batch first: a failing item leaves nothing
    // to prove.
    for item in items {
        if !verify_signature(item.public, item.digest, item.signature) {
            return Err(ProveError::Verification);
        }
    }

    let links = chain_links(items);
    let instances = links.len();
    let log_instances = instances
        .checked_next_power_of_two()
        .ok_or(ProveError::Shape)?
        .ilog2() as usize;
    let inputs: Vec<CompressInput> = links.iter().map(|link| link.input.clone()).collect();
    let witness = generate_honest(log_instances, &inputs).map_err(map_witness)?;
    let compression = magnetar::prove(challenger, log_instances, &witness).map_err(map_prove)?;

    let (source, target) = routing_tables(&witness.boundary, log_instances, &links);
    let routing = prove_routing(challenger, &chain_routing(&links), &source, &target)
        .map_err(map_router)?;

    Ok(Aggregate {
        proof: AggregateProof {
            compression,
            routing,
        },
        log_instances,
        witness,
    })
}

/// The claims an aggregate verification leaves: the compression opening
/// and the routing openings, the caller's to authenticate.
#[derive(Clone, Debug)]
pub struct AggregateClaims {
    /// The flat table's opening from the compression proof.
    pub opening: magnetar::Opening,
    /// The routing check's openings.
    pub routing: RoutingClaims,
}

/// Verify one aggregate proof.
///
/// The routing table is public — the verifier rebuilds it from the
/// items' digests, signatures and public keys — and the zero-value
/// chunks are checked in the clear: their signature chunk already is the
/// public chunk. The digest relation is the caller's own work: one
/// digest compression per item. Returns the claims the caller must
/// authenticate.
///
/// # Errors
/// Returns [`VerifierError`] when an item's zero-value chunk does not
/// match its public chunk, or either proof is rejected.
pub fn verify_aggregate<T: Challenger>(
    challenger: &mut T,
    items: &[Item<'_>],
    log_instances: usize,
    proof: &AggregateProof,
) -> Result<AggregateClaims, VerifierError> {
    for item in items {
        let values = chunk_values(item.digest);
        for (chunk_index, (chunk, &value)) in item
            .signature
            .chunks
            .iter()
            .zip(&values)
            .enumerate()
        {
            if value == 0 && *chunk != item.public.chunks[chunk_index] {
                return Err(VerifierError::ZeroLink);
            }
        }
    }

    let links = chain_links(items);
    let opening = magnetar::verify(log_instances, &proof.compression, challenger)
        .map_err(|_| VerifierError::Compression)?;
    let routing = verify_routing(&chain_routing(&links), &proof.routing, challenger)
        .map_err(|_| VerifierError::Routing)?;
    Ok(AggregateClaims {
        opening,
        routing,
    })
}

fn map_witness(error: binary_jolt_sha256_gkr::ProveError) -> ProveError {
    match error {
        binary_jolt_sha256_gkr::ProveError::InputLength => ProveError::Verification,
        binary_jolt_sha256_gkr::ProveError::Memory => ProveError::Memory,
        _ => ProveError::NonVanishing,
    }
}

fn map_prove(error: binary_jolt_magnetar::ProveError) -> ProveError {
    match error {
        binary_jolt_magnetar::ProveError::InputLength => ProveError::Verification,
        binary_jolt_magnetar::ProveError::Memory => ProveError::Memory,
        _ => ProveError::NonVanishing,
    }
}

fn map_router(error: binary_jolt_router::ProveError) -> ProveError {
    match error {
        binary_jolt_router::ProveError::InputLength => ProveError::Verification,
        binary_jolt_router::ProveError::Memory => ProveError::Memory,
        _ => ProveError::NonVanishing,
    }
}

/// The deterministic test challenger, for tests and examples only: one
/// type implementing both reductions' contracts.
#[cfg(feature = "test-utils")]
pub mod test_challenger {
    use crate::F128;

    /// A deterministic challenger that mixes observations into a 64-bit state
    /// and draws challenges from a counter. Test use only: its challenges are
    /// not cryptographically uniform.
    #[derive(Clone, Debug)]
    pub struct TestChallenger {
        state: u64,
        counter: u64,
    }

    impl Default for TestChallenger {
        fn default() -> Self {
            Self::new()
        }
    }

    impl TestChallenger {
        /// A fresh challenger.
        pub fn new() -> Self {
            Self {
                state: 0x9e37_79b9_7f4a_7c15,
                counter: 0,
            }
        }

        fn absorb(&mut self, bytes: &[u8]) {
            for byte in bytes {
                self.state = self
                    .state
                    .wrapping_mul(0x100_0000_01b3)
                    .wrapping_add(u64::from(*byte));
                self.state ^= self.state >> 29;
            }
        }

        fn challenge_impl(&mut self) -> F128 {
            self.counter = self.counter.wrapping_add(1);
            let mut z = self.state ^ self.counter.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            let low = z ^ z.wrapping_mul(0xd1b5_4a32_d192_ed03);
            let high = low.rotate_left(37) ^ z.wrapping_add(0x1656_67f1_9e37_79f9);
            F128::from_raw(u128::from(high) << 64 | u128::from(low))
        }
    }

    impl binary_jolt_magnetar::virtual_spartan::Challenger for TestChallenger {
        fn observe(&mut self, value: &F128) {
            self.absorb(&value.to_raw().to_le_bytes());
        }

        fn observe_bytes(&mut self, bytes: &[u8]) {
            let framed = bytes.len().to_le_bytes();
            self.absorb(&framed);
            self.absorb(bytes);
        }

        fn challenge(&mut self) -> F128 {
            self.challenge_impl()
        }
    }

    impl binary_jolt_router::routing::Challenger for TestChallenger {
        fn observe(&mut self, value: &F128) {
            self.absorb(&value.to_raw().to_le_bytes());
        }

        fn observe_bytes(&mut self, bytes: &[u8]) {
            let framed = bytes.len().to_le_bytes();
            self.absorb(&framed);
            self.absorb(bytes);
        }

        fn challenge(&mut self) -> F128 {
            self.challenge_impl()
        }
    }

}
