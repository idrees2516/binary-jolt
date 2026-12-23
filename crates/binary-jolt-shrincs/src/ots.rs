//! The hash-based one-time signature the aggregation lane rides: the
//! classic Winternitz structure over the one-compression SHA-256.
//!
//! The chain function is `H1`, the SHA-256 of a thirty-two-byte string —
//! exactly one compression of the fixed netlist, the initial chaining
//! value and the padded block — so every link of every chain is one
//! instance of the same compression the magnetar reduction proves. The
//! scheme is the classic W-OTS shape, `w = 4`: sixty-four nibble chunks
//! of the message digest plus four nibble chunks of the checksum
//! `Σ (15 − v)`, each chunk chained `2^4 − 1 = 15` times. Keygen chains
//! every secret chunk fifteen times to its public chunk; signing reveals
//! the chain prefix `15 − v` deep; verification walks the remaining `v`
//! links and expects the public chunk. The checksum keeps the chunk
//! values from being lifted: a digest change moves at least one chunk
//! deeper than the signature covers.
//!
//! This is the benchmark's signature layer, not a reviewed production
//! scheme: no W-OTS+ address-keyed tweaks, no key derivation, the
//! randomness is the caller's, and the one-time discipline — one message
//! per key — is the caller's to enforce. The ROM view is the ordinary
//! one: `H1` as a random oracle over the fixed compression. The
//! aggregation lane — the SHRINCS benchmark of [`crate::aggregate`] —
//! verifies batches of these signatures through one compression proof
//! over all the links.

use binary_jolt_sha256_gkr::sha256::{compress, IV};
use binary_jolt_sha256_gkr::witness::CompressInput;
use sha2::{Digest, Sha256};

/// The chain width: one nibble per chunk, chains fifteen links deep.
pub const W: usize = 4;
/// The chain depth: `2^w - 1`.
pub const STEPS: usize = 15;
/// The chunk count: sixty-four digest nibbles plus four checksum nibbles.
pub const CHUNKS: usize = 68;
/// One chunk's byte width: the chain function's input and output.
pub const CHUNK_BYTES: usize = 32;

/// The SHA-256 of a thirty-two-byte string: one compression.
#[must_use]
pub fn h1(input: &[u8; CHUNK_BYTES]) -> [u8; CHUNK_BYTES] {
    let digest = Sha256::digest(input);
    let mut out = [0u8; CHUNK_BYTES];
    out.copy_from_slice(digest.as_slice());
    out
}

/// The compression input of one chain link: the initial chaining value
/// and the padded block of the thirty-two-byte input.
#[must_use]
pub fn h1_input(input: &[u8; CHUNK_BYTES]) -> CompressInput {
    CompressInput {
        cv: IV,
        block: pad_block(input),
    }
}

/// The padded block of a thirty-two-byte string: the string, the `0x80`
/// byte, twenty-three zero bytes and the bit length `256`.
#[must_use]
pub fn pad_block(input: &[u8; CHUNK_BYTES]) -> [u32; 16] {
    let mut block = [0u32; 16];
    for (word, bytes) in block.iter_mut().zip(input.chunks(4)) {
        *word = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    }
    block[8] = 0x8000_0000;
    block[15] = 256;
    block
}

/// The compression view of the chain function, through the fixed netlist's
/// own `compress`: the output words of the padded compression.
#[must_use]
pub fn h1_words(input: &[u8; CHUNK_BYTES]) -> [u32; 8] {
    let trace = compress(&IV, &pad_block(input));
    trace.out
}

/// Chain a chunk `steps` times through `H1`.
#[must_use]
pub fn chain(input: &[u8; CHUNK_BYTES], steps: usize) -> [u8; CHUNK_BYTES] {
    let mut value = *input;
    for _ in 0..steps {
        value = h1(&value);
    }
    value
}

/// A private key: one chunk per chunk, thirty-two bytes each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivateKey {
    /// The secret chunks, in chunk order.
    pub chunks: Vec<[u8; CHUNK_BYTES]>,
}

/// A public key: the chain ends of the private chunks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    /// The public chunks, in chunk order.
    pub chunks: Vec<[u8; CHUNK_BYTES]>,
}

/// A signature: the chain prefixes the digest's chunk values select.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// The revealed chains, in chunk order.
    pub chunks: Vec<[u8; CHUNK_BYTES]>,
}

impl PrivateKey {
    /// A private key from the caller's randomness: `chunks` secret chunks.
    #[must_use]
    pub fn from_random(chunks: &[u8]) -> Self {
        let parts: Vec<[u8; CHUNK_BYTES]> = chunks
            .chunks(CHUNK_BYTES)
            .map(|part| {
                let mut chunk = [0u8; CHUNK_BYTES];
                chunk.copy_from_slice(part);
                chunk
            })
            .collect();
        Self { chunks: parts }
    }

    /// The public key: every secret chunk chained [`STEPS`] deep.
    #[must_use]
    pub fn public(&self) -> PublicKey {
        PublicKey {
            chunks: self
                .chunks
                .iter()
                .map(|chunk| chain(chunk, STEPS))
                .collect(),
        }
    }
}

/// The chunk values a digest selects: sixty-four nibbles and the
/// checksum's four, each in `0..2^w`.
#[must_use]
pub fn chunk_values(digest: &[u8; CHUNK_BYTES]) -> Vec<u8> {
    let mut values = Vec::with_capacity(CHUNKS);
    for byte in digest {
        values.push(byte & 0xf);
        values.push(byte >> 4);
    }
    let mut checksum: u32 = 0;
    for &value in &values {
        checksum += u32::from(STEPS as u8 - value);
    }
    let bytes = [(checksum >> 8) as u8, checksum as u8];
    for byte in bytes {
        values.push(byte & 0xf);
        values.push(byte >> 4);
    }
    values
}

impl PrivateKey {
    /// Sign a digest: reveal every chunk `STEPS − v` deep.
    #[must_use]
    pub fn sign(&self, digest: &[u8; CHUNK_BYTES]) -> Signature {
        let values = chunk_values(digest);
        Signature {
            chunks: self
                .chunks
                .iter()
                .zip(&values)
                .map(|(chunk, &value)| chain(chunk, STEPS - value as usize))
                .collect(),
        }
    }
}

/// Verify a signature in the clear: every chunk walks its `v` links to the
/// public chunk.
#[must_use]
pub fn verify(
    public: &PublicKey,
    digest: &[u8; CHUNK_BYTES],
    signature: &Signature,
) -> bool {
    if public.chunks.len() != CHUNKS || signature.chunks.len() != CHUNKS {
        return false;
    }
    let values = chunk_values(digest);
    signature
        .chunks
        .iter()
        .zip(&values)
        .zip(&public.chunks)
        .all(|((sig_chunk, &value), pub_chunk)| chain(sig_chunk, value as usize) == *pub_chunk)
}

/// Verify a batch in the clear: the same links, one tight pass.
#[must_use]
pub fn verify_batch(items: &[(PublicKey, [u8; CHUNK_BYTES], Signature)]) -> bool {
    items
        .iter()
        .all(|(public, digest, signature)| verify(public, digest, signature))
}

/// The digest of a message, the public input of the verification.
#[must_use]
pub fn digest(message: &[u8]) -> [u8; CHUNK_BYTES] {
    let digest = Sha256::digest(message);
    let mut out = [0u8; CHUNK_BYTES];
    out.copy_from_slice(digest.as_slice());
    out
}
