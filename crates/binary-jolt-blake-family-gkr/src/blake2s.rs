//! The BLAKE2s reference: the honest compression, its committed trace and the
//! multi-block digest.
//!
//! The compression follows RFC 7693. The honest trace records exactly the four
//! sums of every G call the netlist commits as advice (`s1..s4`, one word
//! each, 320 words over ten rounds), the working state's other words being
//! linear in them. The digest chains compressions over the message's blocks
//! with the final-block flag on the last, the model for the multi-block
//! port-call ABI: the chaining value never leaves the precompile table.

use crate::params::{blake2s_params, IV32, SIGMA};

/// One compression call: a chaining value, a block, the counter and the
/// final-block flag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, sixteen little-endian words.
    pub block: [u32; 16],
    /// The number of message bytes fed so far, including this block's.
    pub t: u64,
    /// Whether this is the final block.
    pub last: bool,
}

/// The four sums of one G call, in the order the G function computes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GTrace {
    /// `v[a] + v[b] + x`.
    pub s1: u32,
    /// `v[c] + d1`, `d1 = (v[d] ⊕ s1) >>> 16`.
    pub s2: u32,
    /// `s1 + b1 + y`, `b1 = (v[b] ⊕ s2) >>> 12`.
    pub s3: u32,
    /// `s2 + d2`, `d2 = (d1 ⊕ s3) >>> 8`.
    pub s4: u32,
}

/// The honest trace of one compression: the G sums in call order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// Eighty G traces, ten rounds of eight calls.
    pub gs: Vec<GTrace>,
    /// The output chaining value.
    pub out: [u32; 8],
}

/// The G mixing function over mutable word references, RFC 7693.
pub fn g(a: &mut u32, b: &mut u32, c: &mut u32, d: &mut u32, x: u32, y: u32) {
    *a = a.wrapping_add(*b).wrapping_add(x);
    *d = (*d ^ *a).rotate_right(16);
    *c = c.wrapping_add(*d);
    *b = (*b ^ *c).rotate_right(12);
    *a = a.wrapping_add(*b).wrapping_add(y);
    *d = (*d ^ *a).rotate_right(8);
    *c = c.wrapping_add(*d);
    *b = (*b ^ *c).rotate_right(7);
}

/// One G call recording its four sums, on the working state's slots.
pub fn g_traced(
    v: &mut [u32; 16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    x: u32,
    y: u32,
) -> GTrace {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    let s1 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    let s2 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(12);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    let s3 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(8);
    v[c] = v[c].wrapping_add(v[d]);
    let s4 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(7);
    GTrace { s1, s2, s3, s4 }
}

/// The BLAKE2s working state's initialization: the chaining value below, the
/// IV above, the counter's halves folded into slots twelve and thirteen, and
/// the final-block flag complementing slot fourteen.
#[must_use]
pub fn init_state(cv: &[u32; 8], t: u64, last: bool) -> [u32; 16] {
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(cv);
    v[8..16].copy_from_slice(&IV32);
    v[12] ^= t as u32;
    v[13] ^= u32::try_from(t >> 32).unwrap_or(0);
    if last {
        v[14] = !v[14];
    }
    v
}

/// Compress one block under a chaining value, RFC 7693, recording the G sums.
#[must_use]
pub fn compress_traced(cv: &[u32; 8], block: &[u32; 16], t: u64, last: bool) -> Trace {
    let params = blake2s_params();
    let mut v = init_state(cv, t, last);
    let mut gs = Vec::with_capacity(8 * params.rounds);
    for round in 0..params.rounds {
        let sigma = SIGMA[round % 12];
        for (j, &[a, b, c, d]) in crate::params::G_INDICES.iter().enumerate() {
            let x = block[sigma[2 * j]];
            let y = block[sigma[2 * j + 1]];
            gs.push(g_traced(&mut v, a, b, c, d, x, y));
        }
    }
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = cv[i] ^ v[i] ^ v[i + 8];
    }
    Trace { gs, out }
}

/// Compress one block under a chaining value, RFC 7693.
#[must_use]
pub fn compress(cv: &[u32; 8], block: &[u32; 16], t: u64, last: bool) -> [u32; 8] {
    compress_traced(cv, block, t, last).out
}

/// The BLAKE2s-256 digest of a message: no key, a 32-byte output, the blocks
/// chained with the final-block flag on the last.
#[must_use]
pub fn digest(message: &[u8]) -> [u8; 32] {
    let mut h = IV32;
    // No key, digest length thirty-two: the parameter block's first word.
    h[0] ^= 0x0101_0000 ^ 32;
    let total = message.len();
    let mut blocks: Vec<&[u8]> = Vec::new();
    let mut rest = message;
    while rest.len() > 64 {
        blocks.push(&rest[..64]);
        rest = &rest[64..];
    }
    blocks.push(rest);
    let count = blocks.len();
    let mut fed = 0u64;
    let mut words = [0u32; 16];
    for (i, block) in blocks.iter().enumerate() {
        let last = i + 1 == count;
        fed += u64::try_from(block.len()).unwrap_or(0);
        let mut bytes = [0u8; 64];
        bytes[..block.len().min(64)].copy_from_slice(&block[..block.len().min(64)]);
        for (j, word) in words.iter_mut().enumerate() {
            let mut four = [0u8; 4];
            four.copy_from_slice(&bytes[4 * j..4 * j + 4]);
            *word = u32::from_le_bytes(four);
        }
        h = compress(&h, &words, fed, last);
    }
    let _ = total;
    let mut out = [0u8; 32];
    for (j, word) in h.iter().enumerate() {
        out[4 * j..4 * j + 4].copy_from_slice(&word.to_le_bytes());
    }
    out
}
