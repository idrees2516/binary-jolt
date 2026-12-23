//! The BLAKE3 chunk compression on the shared G machinery.
//!
//! BLAKE3 reuses BLAKE2s' G mixing function with seven rounds instead of ten,
//! the same IV and the same message permutation, so the family
//! parameterization of [`crate::blake2s::Family`] carries it: [`CHUNK`] is the
//! second instance. The counter's halves, the block length and the flags
//! replace four IV words in the working state — where BLAKE2s XORs its fold
//! words into the IV, BLAKE3 replaces them — and the feedforward is the same,
//! so the record and netlist shapes carry over: 56 G calls, 224 advice words
//! (7,168 advice bits, the book's own BLAKE3 row), a 260-word boundary that
//! zero-pads to the 512-word table, and depth-2/depth-1 netlists of the same
//! gate counts per G call as BLAKE2s'.
//!
//! The module's digest covers single-chunk messages — up to 1,024 bytes, one
//! chunk, the root — which the `blake3` reference crate validates. The tree
//! above (parent nodes, extended output) is future work this crate records in
//! its README and the book's precompiles chapter carries.

use crate::blake2s::{
    compress_family, compress_family_with_hints, netlist_family, netlist_family_carry_hint, Family,
    FeedMode, FoldMode, IV,
};
use binary_jolt_sha256_gkr::netlist::Netlist;

/// BLAKE3's message-word permutation of each of the seven rounds, distinct
/// from BLAKE2s' SIGMA: the seven rows the reference's `MSG_SCHEDULE` carries.
#[rustfmt::skip]
pub const SIGMA: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

/// The first block of a chunk, BLAKE3's flag bit 0.
pub const CHUNK_START: u32 = 1 << 0;
/// The last block of a chunk, BLAKE3's flag bit 1.
pub const CHUNK_END: u32 = 1 << 1;
/// A parent node's compression, BLAKE3's flag bit 2.
pub const PARENT: u32 = 1 << 2;
/// The root node's compression, BLAKE3's flag bit 3.
pub const ROOT: u32 = 1 << 3;

/// Bytes per block, BLAKE3.
pub const BLOCK_LEN: usize = 64;

/// Bytes per chunk, BLAKE3.
pub const CHUNK_LEN: usize = 16 * BLOCK_LEN;

/// The BLAKE3 chunk compression family: seven rounds, the BLAKE2s IV, the
/// counter's halves, block length and flags replacing `v[12]`..`v[15]`, the
/// feedforward leaving the chaining value out.
pub const CHUNK: Family = Family {
    rounds: 7,
    iv: IV,
    sigma: &SIGMA,
    folds: &[
        (12, FoldMode::Replace),
        (13, FoldMode::Replace),
        (14, FoldMode::Replace),
        (15, FoldMode::Replace),
    ],
    feed: FeedMode::Plain,
};

/// G calls per chunk compression.
pub const G_CALLS: usize = 7 * 8;

/// Advice words the chunk record commits: the four sums of every G call.
pub const ADVICE_WORDS: usize = G_CALLS * 4;

/// Advice bits the chunk record commits.
pub const ADVICE_BITS: usize = ADVICE_WORDS * 32;

/// The committed and read words of one chunk compression, 260 in all: 8
/// chaining words, 16 block words, 2 counter words, 1 length word, 1 flags
/// word, 224 advice words, 8 output words.
pub const BOUNDARY_WORDS: usize = 260;

/// The carry-hint boundary: the record's 260 words plus two hint words per G
/// call, 372 in all — still inside the 512-word table.
pub const HINT_BOUNDARY_WORDS: usize = BOUNDARY_WORDS + 2 * G_CALLS;

/// One BLAKE3 compression call: a chaining value, a block, the block counter,
/// the block's valid byte length and the flags word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, little-endian words.
    pub block: [u32; 16],
    /// The block counter, the chunk's index — one counter per chunk, shared by
    /// every block in it.
    pub t: u64,
    /// The block's valid byte length, 0..=64; interior blocks carry 64.
    pub len: u32,
    /// The flags word, the four flag bits of this module.
    pub flags: u32,
}

/// Compress one BLAKE3 block, recording the committed sums.
///
/// The four sum checks, the counter/length/flag folds and the feedforward are
/// the family template's; only the round count, fold modes and fold words
/// differ from BLAKE2s.
#[must_use]
pub fn compress(input: &CompressInput) -> crate::blake2s::FamilyTrace {
    let fold_words = [
        input.t as u32,
        (input.t >> 32) as u32,
        input.len,
        input.flags,
    ];
    compress_family(&CHUNK, &input.cv, &input.block, &fold_words)
}

/// Compress one BLAKE3 block, recording the sums and the carry-hint words of
/// the depth-1 netlist.
#[must_use]
pub fn compress_with_hints(input: &CompressInput) -> crate::blake2s::FamilyHintedTrace {
    let fold_words = [
        input.t as u32,
        (input.t >> 32) as u32,
        input.len,
        input.flags,
    ];
    compress_family_with_hints(&CHUNK, &input.cv, &input.block, &fold_words)
}

/// The BLAKE3 digest of a single-chunk message, at most 1,024 bytes, as eight
/// little-endian words: the chunk's blocks compressed in sequence — `t` the
/// chunk counter, zero for the first chunk, `CHUNK_START` on the first block —
/// with the final block carrying the valid byte count and
/// `CHUNK_END | ROOT`, whose feedforward is the digest.
///
/// # Panics
/// Panics when the message spans more than one chunk.
#[must_use]
pub fn digest(message: &[u8]) -> [u32; 8] {
    assert!(
        message.len() <= CHUNK_LEN,
        "the single-chunk digest covers at most 1,024 bytes"
    );
    let blocks = message.len().div_ceil(BLOCK_LEN).max(1);
    let mut cv = IV;
    for j in 0..blocks {
        let start = j * BLOCK_LEN;
        let end = ((j + 1) * BLOCK_LEN).min(message.len());
        let mut buf = [0u8; BLOCK_LEN];
        buf[..end - start].copy_from_slice(&message[start..end]);
        let mut flags = 0;
        if j == 0 {
            flags |= CHUNK_START;
        }
        if j + 1 == blocks {
            flags |= CHUNK_END | ROOT;
        }
        let input = CompressInput {
            cv,
            block: crate::blake2s::block_words(&buf),
            t: 0,
            len: (end - start) as u32,
            flags,
        };
        cv = compress(&input).out;
    }
    cv
}

/// Build the fixed BLAKE3 chunk compression netlist: 224 advice words, a
/// 260-word boundary, depth 2, 10,416 ANDs — the book's own BLAKE3 row is
/// "about 10,800" untrimmed.
#[must_use]
pub fn netlist() -> Netlist {
    netlist_family(&CHUNK)
}

/// Build the BLAKE3 chunk carry-hint netlist, the depth-1 variant: the
/// record's 224 advice words plus 112 hint words, a 372-word boundary still
/// inside the 512-word table.
#[must_use]
pub fn netlist_carry_hint() -> Netlist {
    netlist_family_carry_hint(&CHUNK)
}
