//! The BLAKE2s compression reference and the fixed compression netlist.
//!
//! The reference follows RFC 7693 and records the committed sequences the book's
//! precompile design names (`docs/book/src/future/precompiles.md`): the four sums of
//! every G call, with every other word linear in them. The netlist checks each sum
//! by carry relations instead of computing it, through the family-generic builder
//! of [`binary_jolt_sha256_gkr::builder`].
//!
//! Each G call is `G(a, b, c, d, x, y)` with two modular additions of three
//! addends and two of two: the record commits all four sums, 320 words (10,240
//! bits). The rotations and XORs around them stay in the circuit, so every form a
//! check reads is linear in the boundary: the circuit has depth 2. The trimmed
//! form drops the ANDs whose product constrains a dropped carry-out, exactly as
//! the SHA-256 trim does, giving 14,880 ANDs — the book's own estimate for this
//! row is "about 15,400" untrimmed.
//!
//! The boundary holds the chaining value at words 0..8, the block at 8..24, the
//! counter's two halves at 24 and 25, the final-block flag word at 26 (0 or
//! `0xFFFF_FFFF`, folding the flag into the initialization), the 320 advice words
//! at 27..347 and the eight output words at 347..355: 355 words in all, which
//! zero-pads to the 512-word boundary table.

use binary_jolt_sha256_gkr::builder::{
    constant_word, finish, rotr_form, word_form, xor3_words, xor_words, Builder, WordForms,
};
use binary_jolt_sha256_gkr::netlist::Netlist;

/// The BLAKE2s initialization vector, RFC 7693 (the SHA-256 IV).
#[rustfmt::skip]
pub const IV: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

/// The message-word permutation of each round, RFC 7693.
#[rustfmt::skip]
pub const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

/// Rounds per compression, RFC 7693.
pub const ROUNDS: usize = 10;

/// G calls per round, RFC 7693.
pub const G_PER_ROUND: usize = 8;

/// G calls per compression.
pub const G_CALLS: usize = ROUNDS * G_PER_ROUND;

/// The v-index quadruples of a round's eight G calls, RFC 7693.
pub const G_INDICES: [(usize, usize, usize, usize); G_PER_ROUND] = [
    (0, 4, 8, 12),
    (1, 5, 9, 13),
    (2, 6, 10, 14),
    (3, 7, 11, 15),
    (0, 5, 10, 15),
    (1, 6, 11, 12),
    (2, 7, 8, 13),
    (3, 4, 9, 14),
];

/// The committed and read words of one compression, 355 in all: 8 chaining words,
/// 16 block words, 2 counter words, 1 flag word, 320 advice words, 8 output words.
pub const BOUNDARY_WORDS: usize = 355;

/// Boundary word index of `h[0]`.
pub const CV: usize = 0;
/// Boundary word index of `m[0]`.
pub const BLOCK: usize = 8;
/// Boundary word index of the counter's low half.
pub const T0: usize = 24;
/// Boundary word index of the counter's high half.
pub const T1: usize = 25;
/// Boundary word index of the final-block flag word, 0 or `0xFFFF_FFFF`.
pub const F: usize = 26;
/// Boundary word index of the first committed sum.
pub const ADVICE: usize = 27;
/// Advice words the record commits: the four sums of every G call.
pub const ADVICE_WORDS: usize = G_CALLS * 4;

/// Advice bits the record commits.
pub const ADVICE_BITS: usize = ADVICE_WORDS * 32;

/// Boundary word index of the first output word.
pub const OUT: usize = ADVICE + ADVICE_WORDS;

/// The honest sequences of one compression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// The four sums of each G call: `sums[call] = [s1, s2, s3, s4]`.
    pub sums: [[u32; 4]; G_CALLS],
    /// The output words `h'`.
    pub out: [u32; 8],
}

/// The mixing function G over the working state, RFC 7693, recording its four sums.
fn g(v: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) -> [u32; 4] {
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
    [s1, s2, s3, s4]
}

/// Compress one block under a chaining value, recording the committed sums.
///
/// `t` is the byte offset of the block's end (the counter BLAKE2s mixes into the
/// state), and `last` sets the final-block flag.
#[must_use]
pub fn compress(cv: &[u32; 8], block: &[u32; 16], t: u64, last: bool) -> Trace {
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(cv);
    v[8..].copy_from_slice(&IV);
    v[12] ^= u32::try_from(t & u64::from(u32::MAX)).unwrap_or(0);
    v[13] ^= u32::try_from(t >> 32).unwrap_or(0);
    if last {
        v[14] = !v[14];
    }
    let mut sums = [[0u32; 4]; G_CALLS];
    for (r, sigma) in SIGMA.iter().enumerate() {
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = block[sigma[2 * j]];
            let y = block[sigma[2 * j + 1]];
            sums[r * G_PER_ROUND + j] = g(&mut v, a, b, c, d, x, y);
        }
    }
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = cv[i] ^ v[i] ^ v[i + 8];
    }
    Trace { sums, out }
}

/// The BLAKE2s-256 digest of a message, as eight little-endian words.
#[must_use]
pub fn digest(message: &[u8]) -> [u32; 8] {
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ 32; // unkeyed, 32-byte digest, RFC 7693
    let mut t = 0u64;
    // The full blocks more input follows, RFC 7693's lazy buffering: a block is
    // only non-last when another one comes after it.
    let non_last = message.len().div_ceil(64).saturating_sub(1);
    for i in 0..non_last {
        t = t.wrapping_add(64);
        let block = block_words(&message[64 * i..64 * (i + 1)]);
        h = compress(&h, &block, t, false).out;
    }
    // The final block: the tail from there, zero-padded to 64 bytes.
    let start = 64 * non_last;
    let mut buf = [0u8; 64];
    buf[..message.len() - start].copy_from_slice(&message[start..]);
    t = u64::try_from(message.len()).unwrap_or(0);
    compress(&h, &block_words(&buf), t, true).out
}

/// The sixteen little-endian words of a 64-byte buffer.
fn block_words(buf: &[u8]) -> [u32; 16] {
    let mut block = [0u32; 16];
    for (word, bytes) in block.iter_mut().zip(buf.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    block
}

/// Build the fixed BLAKE2s compression netlist.
///
/// The record's 320 advice words are the four sums of every G call, at words
/// 27..347, four per call in call order; the chaining value, block, counter and
/// flag occupy words 0..27 and the outputs words 347..355. Every sum check reads
/// forms linear in the boundary, so the circuit has depth 2 with 14,880 ANDs.
#[must_use]
pub fn netlist() -> Netlist {
    let mut builder = Builder::new();
    // The working state as forms: v[0..8] from the chaining value, v[8..16] the
    // IV constants, with the counter folded into v[12] and v[13] and the
    // final-block flag into v[14].
    let iv: [WordForms; 8] = std::array::from_fn(|i| constant_word(IV[i]));
    let mut v: Vec<WordForms> = (0..8).map(|i| word_form(CV + i)).collect();
    v.extend(iv);
    v[12] = xor_words(&v[12], &word_form(T0));
    v[13] = xor_words(&v[13], &word_form(T1));
    v[14] = xor_words(&v[14], &word_form(F));

    for (r, sigma) in SIGMA.iter().enumerate() {
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = word_form(BLOCK + sigma[2 * j]);
            let y = word_form(BLOCK + sigma[2 * j + 1]);
            let base = ADVICE + (r * G_PER_ROUND + j) * 4;
            // s1 = v[a] + v[b] + x, three addends.
            let s1 = word_form(base);
            builder.add_check3(&s1, &v[a], &v[b], &x);
            // d1 = rotr16(v[d] ^ s1), linear.
            let d1 = rotr_form(&xor_words(&v[d], &s1), 16);
            // s2 = v[c] + d1, two addends.
            let s2 = word_form(base + 1);
            builder.add_check(&s2, &v[c], &d1);
            // b1 = rotr12(v[b] ^ s2), linear.
            let b1 = rotr_form(&xor_words(&v[b], &s2), 12);
            // s3 = s1 + b1 + y, three addends.
            let s3 = word_form(base + 2);
            builder.add_check3(&s3, &s1, &b1, &y);
            // d2 = rotr8(d1 ^ s3), linear.
            let d2 = rotr_form(&xor_words(&d1, &s3), 8);
            // s4 = s2 + d2, two addends: the working state's `c` is the second
            // committed sum by the check above.
            let s4 = word_form(base + 3);
            builder.add_check(&s4, &s2, &d2);
            // b2 = rotr7(b1 ^ s4), linear.
            let b2 = rotr_form(&xor_words(&b1, &s4), 7);
            v[a] = s3;
            v[b] = b2;
            v[c] = s4;
            v[d] = d2;
        }
    }

    // The feedforward check `h'_i = h_i ^ v_i ^ v_{i+8}`, linear in the boundary.
    for i in 0..8 {
        let sum = xor_words(
            &word_form(OUT + i),
            &xor3_words(&word_form(CV + i), &v[i], &v[i + 8]),
        );
        builder.add_zero_check(&sum);
    }
    finish(BOUNDARY_WORDS, builder)
}
