//! The BLAKE3 reference: the honest compression, its committed trace and the
//! chunk-tree hash.
//!
//! The compression follows the BLAKE3 reference implementation: the state
//! initialises as the chaining value, the IV's first four words, the counter's
//! halves, the block length and the flags, then seven rounds of eight G calls
//! with the message permuted once per round after the first. The output is
//! sixteen words, `v[i] ⊕ v[i+8]` then `v[i+8] ⊕ cv[i]`: the first eight are
//! the new chaining value, the whole sixteen the root output. The trace
//! records the four sums of every G call the netlist commits (224 words).
//!
//! The hash follows the reference's chunk tree: a chunk's blocks chain with
//! `CHUNK_START`/`CHUNK_END`, the chunk counter in the counter input, and the
//! subtrees merge bottom-up with the `PARENT` flag, the root output adding
//! `ROOT`. The chaining value never leaves the precompile table.

use crate::blake2s::{g_traced, GTrace};
use crate::params::{blake3_params, IV32};

/// The chunk length in bytes.
pub const CHUNK_LEN: usize = 1024;
/// The block length in bytes.
pub const BLOCK_LEN: usize = 64;

/// One compression call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, sixteen little-endian words.
    pub block: [u32; 16],
    /// The number of bytes in the block.
    pub block_len: u32,
    /// The chunk counter.
    pub counter: u64,
    /// The block flags.
    pub flags: u32,
}

/// The honest trace of one compression: the G sums in call order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// Fifty-six G traces, seven rounds of eight calls.
    pub gs: Vec<GTrace>,
    /// The sixteen output words.
    pub out: [u32; 16],
}

/// The BLAKE3 working state's initialization.
#[must_use]
pub fn init_state(cv: &[u32; 8], block_len: u32, counter: u64, flags: u32) -> [u32; 16] {
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(cv);
    v[8..12].copy_from_slice(&IV32[..4]);
    v[12] = counter as u32;
    v[13] = u32::try_from(counter >> 32).unwrap_or(0);
    v[14] = block_len;
    v[15] = flags;
    v
}

/// Compress one block, recording the G sums.
#[must_use]
pub fn compress_traced(
    cv: &[u32; 8],
    block: &[u32; 16],
    block_len: u32,
    counter: u64,
    flags: u32,
) -> Trace {
    let params = blake3_params();
    let sigma = params.sigma;
    let mut v = init_state(cv, block_len, counter, flags);
    let mut gs = Vec::with_capacity(8 * params.rounds);
    for sigma_row in &sigma {
        for (j, &[a, b, c, d]) in crate::params::G_INDICES.iter().enumerate() {
            let x = block[sigma_row[2 * j]];
            let y = block[sigma_row[2 * j + 1]];
            gs.push(g_traced(&mut v, a, b, c, d, x, y));
        }
    }
    let mut out = [0u32; 16];
    for i in 0..8 {
        out[i] = v[i] ^ v[i + 8];
        out[i + 8] = v[i + 8] ^ cv[i];
    }
    Trace { gs, out }
}

/// Compress one block, RFC the BLAKE3 compression function.
#[must_use]
pub fn compress(
    cv: &[u32; 8],
    block: &[u32; 16],
    block_len: u32,
    counter: u64,
    flags: u32,
) -> [u32; 16] {
    compress_traced(cv, block, block_len, counter, flags).out
}

/// The words of a byte block, little-endian.
fn block_words(block: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    for (j, word) in words.iter_mut().enumerate() {
        let mut four = [0u8; 4];
        four.copy_from_slice(&block[4 * j..4 * j + 4]);
        *word = u32::from_le_bytes(four);
    }
    words
}

/// The chaining value of one compression's output.
#[must_use]
pub fn chaining_value(
    cv: &[u32; 8],
    block: &[u32; 16],
    block_len: u32,
    counter: u64,
    flags: u32,
) -> [u32; 8] {
    let mut out = [0u32; 8];
    out.copy_from_slice(&compress(cv, block, block_len, counter, flags)[..8]);
    out
}

/// One chunk's chaining value: its blocks chained with `CHUNK_START` on the
/// first, `CHUNK_END` on the last.
#[must_use]
fn chunk_cv(chunk: &[u8], counter: u64) -> [u32; 8] {
    let mut cv = IV32;
    let mut blocks: Vec<&[u8]> = Vec::new();
    let mut rest = chunk;
    while rest.len() > BLOCK_LEN {
        blocks.push(&rest[..BLOCK_LEN]);
        rest = &rest[BLOCK_LEN..];
    }
    blocks.push(rest);
    let count = blocks.len();
    for (i, block) in blocks.iter().enumerate() {
        let first = i == 0;
        let last = i + 1 == count;
        let mut bytes = [0u8; 64];
        bytes[..block.len().min(BLOCK_LEN)].copy_from_slice(&block[..block.len().min(BLOCK_LEN)]);
        let mut flags = 0;
        if first {
            flags |= crate::params::CHUNK_START;
        }
        if last {
            flags |= crate::params::CHUNK_END;
        }
        cv = chaining_value(
            &cv,
            &block_words(&bytes),
            u32::try_from(block.len()).unwrap_or(0),
            counter,
            flags,
        );
    }
    cv
}

/// The parent chaining value of two child values: `PARENT` on the
/// left-then-right block.
#[must_use]
fn parent_cv(left: [u32; 8], right: [u32; 8], flags: u32) -> [u32; 8] {
    let mut block = [0u32; 16];
    block[..8].copy_from_slice(&left);
    block[8..].copy_from_slice(&right);
    chaining_value(
        &IV32,
        &block,
        BLOCK_LEN as u32,
        0,
        crate::params::PARENT | flags,
    )
}

/// The BLAKE3-256 digest of a message: the chunk tree of the reference
/// implementation, the root output's first thirty-two bytes.
#[must_use]
pub fn hash(message: &[u8]) -> [u8; 32] {
    // The final chunk's output, with the root flag on its last block.
    let root_output = |chunk: &[u8], counter: u64| -> [u32; 16] {
        let mut cv = IV32;
        let mut blocks: Vec<&[u8]> = Vec::new();
        let mut rest = chunk;
        while rest.len() > BLOCK_LEN {
            blocks.push(&rest[..BLOCK_LEN]);
            rest = &rest[BLOCK_LEN..];
        }
        blocks.push(rest);
        let count = blocks.len();
        let mut out16 = [0u32; 16];
        for (i, block) in blocks.iter().enumerate() {
            let first = i == 0;
            let last = i + 1 == count;
            let mut bytes = [0u8; 64];
            bytes[..block.len().min(BLOCK_LEN)]
                .copy_from_slice(&block[..block.len().min(BLOCK_LEN)]);
            let mut flags = 0;
            if first {
                flags |= crate::params::CHUNK_START;
            }
            if last {
                flags |= crate::params::CHUNK_END;
                flags |= crate::params::ROOT;
            }
            out16 = compress(
                &cv,
                &block_words(&bytes),
                u32::try_from(block.len()).unwrap_or(0),
                counter,
                flags,
            );
            cv.copy_from_slice(&out16[..8]);
        }
        out16
    };

    let chunks: Vec<&[u8]> = if message.is_empty() {
        vec![&[][..]]
    } else {
        message.chunks(CHUNK_LEN).collect()
    };
    if chunks.len() == 1 {
        let out16 = root_output(chunks[0], 0);
        let mut out = [0u8; 32];
        for (j, word) in out16[..8].iter().enumerate() {
            out[4 * j..4 * j + 4].copy_from_slice(&word.to_le_bytes());
        }
        return out;
    }

    // Push each completed chunk's chaining value, merging the subtrees the
    // chunk completes; the last chunk stays unpushed and feeds the merge
    // chain as the first right child. The root flag lands on the final
    // parent's compress, as in the reference's `root_output_bytes`.
    let n = chunks.len();
    let mut cv_stack: Vec<[u32; 8]> = Vec::new();
    for (index, chunk) in chunks[..n - 1].iter().enumerate() {
        let mut new_cv = chunk_cv(chunk, index as u64);
        let mut total = index + 1;
        while total % 2 == 0 {
            // The stack holds the left child: `total` is even only once the
            // chunk's subtree has a sibling below it.
            if let Some(left) = cv_stack.pop() {
                new_cv = parent_cv(left, new_cv, 0);
            }
            total /= 2;
        }
        cv_stack.push(new_cv);
    }
    let mut accumulated = chunk_cv(chunks[n - 1], (n - 1) as u64);
    let mut out16 = [0u32; 16];
    while let Some(left) = cv_stack.pop() {
        let block = {
            let mut b = [0u32; 16];
            b[..8].copy_from_slice(&left);
            b[8..].copy_from_slice(&accumulated);
            b
        };
        let is_last = cv_stack.is_empty();
        let mut flags = crate::params::PARENT;
        if is_last {
            flags |= crate::params::ROOT;
        }
        out16 = compress(&IV32, &block, BLOCK_LEN as u32, 0, flags);
        let mut next = [0u32; 8];
        next.copy_from_slice(&out16[..8]);
        accumulated = next;
    }
    let mut out = [0u8; 32];
    for (j, word) in out16[..8].iter().enumerate() {
        out[4 * j..4 * j + 4].copy_from_slice(&word.to_le_bytes());
    }
    out
}
