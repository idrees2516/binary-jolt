//! The BLAKE family's shared G machinery: parameterized compression and netlists.
//!
//! This module holds the RFC 7693 BLAKE2s reference and the fixed compression
//! netlist, and the family parameterization ([`Family`]) that generalizes both
//! past BLAKE2s: the same G mixing function, rotations and message schedule,
//! with the round count, initialization vector and the boundary words folded
//! into the working state's second half as parameters. BLAKE3's chunk
//! compression is the second instance — seven rounds, the same IV, the
//! counter, block length and flags replacing four IV words — built by
//! [`crate::blake3`].
//!
//! The reference records the committed sequences the book's precompile design
//! names (`docs/book/src/future/precompiles.md`): the four sums of every G
//! call, with every other word linear in them. The netlist checks each sum by
//! carry relations instead of computing it, through the family-generic builder
//! of [`binary_jolt_sha256_gkr::builder`].
//!
//! Each G call is `G(a, b, c, d, x, y)` with two modular additions of three
//! addends and two of two: the record commits all four sums. The rotations and
//! XORs around them stay in the circuit, so every form a check reads is linear
//! in the boundary: the circuit has depth 2. The trimmed form drops the ANDs
//! whose product constrains a dropped carry-out, exactly as the SHA-256 trim
//! does, giving 14,880 ANDs — the book's own estimate for this row is "about
//! 15,400" untrimmed.
//!
//! The boundary holds the chaining value at words 0..8, the block at 8..24,
//! the family's fold words next — BLAKE2s' the counter's two halves and the
//! final-block flag word (0 or `0xFFFF_FFFF`) at 24, 25 and 26 — the four sums
//! of every G call after them, and the eight output words last.
//!
//! # The carry-hint variant
//!
//! [`netlist_family_carry_hint`] builds the depth-1 variant the carry-hint
//! zerocheck spec records (`specs/carry-hint-zerocheck.md`): the record
//! additionally commits two partial sums per G call — `t1 = v[a] + v[b]` and
//! `t3 = s1 + b1`, the prefixes of the two three-addend sums — so every
//! checked sum is a two-addend check between boundary words and no gate reads
//! a wire. BLAKE2s' boundary grows from 355 to 515 words (the 512-word table
//! doubles to 1,024); BLAKE3's, from 260 to 372, stays inside the 512-word
//! table.

use binary_jolt_sha256_gkr::builder::{
    constant_word, finish, rotr_form, word_form, xor3_words, xor_words, Builder, WordForms,
};
use binary_jolt_sha256_gkr::netlist::Netlist;

/// The BLAKE2s initialization vector, RFC 7693 (the SHA-256 IV).
#[rustfmt::skip]
pub const IV: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

/// The message-word permutation of each round, RFC 7693. BLAKE3 takes the
/// same rows round-robin for its seven rounds.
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

/// Rounds per BLAKE2s compression, RFC 7693.
pub const ROUNDS: usize = 10;

/// G calls per round, RFC 7693.
pub const G_PER_ROUND: usize = 8;

/// G calls per BLAKE2s compression.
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

/// How a boundary word folds into its working-state slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldMode {
    /// XOR with the slot's IV word: BLAKE2s' counter halves and final-block
    /// flag.
    Xor,
    /// Replace the slot's IV word: BLAKE3's counter halves, block length and
    /// flags.
    Replace,
}

/// The feedforward's shape: how the output words leave the working state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeedMode {
    /// `h'_i = cv_i ⊕ v_i ⊕ v_{i+8}`, BLAKE2s', RFC 7693.
    XorChainingValue,
    /// `h'_i = v_i ⊕ v_{i+8}`, BLAKE3's: the chaining value stays out.
    Plain,
}

/// A BLAKE family parameter set: the G mixing function shared by BLAKE2s and
/// BLAKE3 with the round count, initialization vector, message permutation
/// and the boundary words folded into the working state's second half as
/// parameters.
#[derive(Clone, Debug)]
pub struct Family {
    /// G rounds per compression: BLAKE2s ten, BLAKE3 seven.
    pub rounds: usize,
    /// The initialization vector, `v[8..16]`.
    pub iv: [u32; 8],
    /// The message-word permutation rows, taken round-robin: row
    /// `round % sigma.len()`.
    pub sigma: &'static [[usize; 16]],
    /// The boundary words beyond the block, in boundary order at words
    /// `24..24 + folds.len()`, with their working-state slots and fold modes:
    /// BLAKE2s' counter halves and final-block flag, BLAKE3's counter halves,
    /// block length and flags.
    pub folds: &'static [(usize, FoldMode)],
    /// The feedforward's shape: BLAKE2s' XORs the chaining value, BLAKE3's
    /// does not.
    pub feed: FeedMode,
}

impl Family {
    /// G calls per compression.
    #[must_use]
    pub fn g_calls(&self) -> usize {
        self.rounds * G_PER_ROUND
    }

    /// Boundary word index of the first advice word (the first G call's first
    /// sum): after the chaining value, block and fold words.
    #[must_use]
    pub fn advice(&self) -> usize {
        24 + self.folds.len()
    }

    /// Advice words the record commits: the four sums of every G call.
    #[must_use]
    pub fn advice_words(&self) -> usize {
        self.g_calls() * 4
    }

    /// Boundary word index of the first output word.
    #[must_use]
    pub fn out(&self) -> usize {
        self.advice() + self.advice_words()
    }

    /// Words one compression commits and reads: chaining value, block, fold
    /// words, advice and outputs.
    #[must_use]
    pub fn boundary_words(&self) -> usize {
        self.out() + 8
    }

    /// The BLAKE2s family, RFC 7693: ten rounds, the SHA-256 IV, the
    /// counter's halves and the final-block flag word XOR-folded into `v[12]`,
    /// `v[13]` and `v[14]`, the feedforward XORing the chaining value.
    pub const BLAKE2S: Family = Family {
        rounds: ROUNDS,
        iv: IV,
        sigma: &SIGMA,
        folds: &[
            (12, FoldMode::Xor),
            (13, FoldMode::Xor),
            (14, FoldMode::Xor),
        ],
        feed: FeedMode::XorChainingValue,
    };
}

/// The committed and read words of one BLAKE2s compression, 355 in all: 8
/// chaining words, 16 block words, 2 counter words, 1 flag word, 320 advice
/// words, 8 output words.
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

/// The honest sequences of one family compression: the four sums of every G
/// call, in call order, and the output words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyTrace {
    /// The four sums of each G call: `sums[call] = [s1, s2, s3, s4]`.
    pub sums: Vec<[u32; 4]>,
    /// The output words `h'`.
    pub out: [u32; 8],
}

/// The honest sequences of one BLAKE2s compression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// The four sums of each G call: `sums[call] = [s1, s2, s3, s4]`.
    pub sums: [[u32; 4]; G_CALLS],
    /// The output words `h'`.
    pub out: [u32; 8],
}

/// The mixing function G over the working state, RFC 7693, recording its four
/// sums.
fn g(v: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) -> [u32; 4] {
    let (sums, _hints) = g_hinted(v, a, b, c, d, x, y);
    sums
}

/// The mixing function G, recording its four sums and the two partial sums the
/// carry-hint variant commits: `t1 = v[a] + v[b]`, the prefix of the first
/// three-addend sum, and `t3 = s1 + b1`, the prefix of the third.
fn g_hinted(
    v: &mut [u32; 16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    x: u32,
    y: u32,
) -> ([u32; 4], [u32; 2]) {
    let t1 = v[a].wrapping_add(v[b]);
    v[a] = t1.wrapping_add(x);
    let s1 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    let s2 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(12);
    let t3 = s1.wrapping_add(v[b]);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    let s3 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(8);
    v[c] = v[c].wrapping_add(v[d]);
    let s4 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(7);
    ([s1, s2, s3, s4], [t1, t3])
}

/// The working state's initialization under a family: the chaining value
/// below eight, the IV above, the fold words entering their slots.
fn init_state(fam: &Family, cv: &[u32; 8], fold_words: &[u32]) -> [u32; 16] {
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(cv);
    v[8..].copy_from_slice(&fam.iv);
    for (j, &(slot, mode)) in fam.folds.iter().enumerate() {
        let w = fold_words[j];
        v[slot] = match mode {
            FoldMode::Xor => fam.iv[slot - 8] ^ w,
            FoldMode::Replace => w,
        };
    }
    v
}

/// Compress one block under a family, recording the committed sums.
///
/// `fold_words` holds the family's boundary words beyond the block, in family
/// order: BLAKE2s' the counter's halves and the final-block flag word,
/// BLAKE3's the counter's halves, the block length and the flags.
#[must_use]
pub fn compress_family(
    fam: &Family,
    cv: &[u32; 8],
    block: &[u32; 16],
    fold_words: &[u32],
) -> FamilyTrace {
    debug_assert_eq!(
        fold_words.len(),
        fam.folds.len(),
        "one fold word per family fold"
    );
    let mut v = init_state(fam, cv, fold_words);
    let mut sums = vec![[0u32; 4]; fam.g_calls()];
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = block[sigma[2 * j]];
            let y = block[sigma[2 * j + 1]];
            sums[r * G_PER_ROUND + j] = g(&mut v, a, b, c, d, x, y);
        }
    }
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = match fam.feed {
            FeedMode::XorChainingValue => cv[i] ^ v[i] ^ v[i + 8],
            FeedMode::Plain => v[i] ^ v[i + 8],
        };
    }
    FamilyTrace { sums, out }
}

/// The hinted sequences of one family compression: the record's sums plus the
/// carry-hint words the depth-1 netlist commits, two partial sums per G call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyHintedTrace {
    /// The record's honest sequences.
    pub trace: FamilyTrace,
    /// The two partial sums of each G call: `[t1, t3]`.
    pub hints: Vec<[u32; 2]>,
}

/// Compress one block under a family, recording the sums and the carry-hint
/// words of the depth-1 netlist: `t1 = v[a] + v[b]` and `t3 = s1 + b1` per G
/// call, the prefixes of the two three-addend sums.
#[must_use]
pub fn compress_family_with_hints(
    fam: &Family,
    cv: &[u32; 8],
    block: &[u32; 16],
    fold_words: &[u32],
) -> FamilyHintedTrace {
    debug_assert_eq!(
        fold_words.len(),
        fam.folds.len(),
        "one fold word per family fold"
    );
    let mut v = init_state(fam, cv, fold_words);
    let mut sums = vec![[0u32; 4]; fam.g_calls()];
    let mut hints = vec![[0u32; 2]; fam.g_calls()];
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = block[sigma[2 * j]];
            let y = block[sigma[2 * j + 1]];
            let (call_sums, call_hints) = g_hinted(&mut v, a, b, c, d, x, y);
            sums[r * G_PER_ROUND + j] = call_sums;
            hints[r * G_PER_ROUND + j] = call_hints;
        }
    }
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = match fam.feed {
            FeedMode::XorChainingValue => cv[i] ^ v[i] ^ v[i + 8],
            FeedMode::Plain => v[i] ^ v[i + 8],
        };
    }
    FamilyHintedTrace {
        trace: FamilyTrace { sums, out },
        hints,
    }
}

/// Compress one block under a chaining value, recording the committed sums.
///
/// `t` is the byte offset of the block's end (the counter BLAKE2s mixes into the
/// state), and `last` sets the final-block flag.
#[must_use]
pub fn compress(cv: &[u32; 8], block: &[u32; 16], t: u64, last: bool) -> Trace {
    let fold_words = [
        u32::try_from(t & u64::from(u32::MAX)).unwrap_or(0),
        u32::try_from(t >> 32).unwrap_or(0),
        if last { u32::MAX } else { 0 },
    ];
    let family = compress_family(&Family::BLAKE2S, cv, block, &fold_words);
    Trace {
        sums: family.sums.try_into().unwrap_or([[0; 4]; G_CALLS]),
        out: family.out,
    }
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
pub(crate) fn block_words(buf: &[u8]) -> [u32; 16] {
    let mut block = [0u32; 16];
    for (word, bytes) in block.iter_mut().zip(buf.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    block
}

/// Build the fixed netlist of a family: the record's advice is the four sums
/// of every G call, every other word linear in them.
///
/// The working state's forms: `v[0..8]` from the chaining value, `v[8..16]`
/// from the IV with the fold words entering their slots, the G calls' sums
/// committed as advice, and every check reading boundary-linear forms.
#[must_use]
pub fn netlist_family(fam: &Family) -> Netlist {
    let mut builder = Builder::new();
    let mut v = working_state(fam);
    let advice = fam.advice();
    let out = fam.out();
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = word_form(BLOCK + sigma[2 * j]);
            let y = word_form(BLOCK + sigma[2 * j + 1]);
            let base = advice + (r * G_PER_ROUND + j) * 4;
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

    // The feedforward check `h'_i = cv_i ⊕ v_i ⊕ v_{i+8}` (BLAKE2s) or
    // `h'_i = v_i ⊕ v_{i+8}` (BLAKE3), linear in the boundary.
    for i in 0..8 {
        let mixed = match fam.feed {
            FeedMode::XorChainingValue => xor3_words(&word_form(CV + i), &v[i], &v[i + 8]),
            FeedMode::Plain => xor_words(&v[i], &v[i + 8]),
        };
        let sum = xor_words(&word_form(out + i), &mixed);
        builder.add_zero_check(&sum);
    }
    finish(fam.boundary_words(), builder)
}

/// Build the fixed BLAKE2s compression netlist.
///
/// The record's 320 advice words are the four sums of every G call, at words
/// 27..347, four per call in call order; the chaining value, block, counter and
/// flag occupy words 0..27 and the outputs words 347..355. Every sum check reads
/// forms linear in the boundary, so the circuit has depth 2 with 14,880 ANDs.
#[must_use]
pub fn netlist() -> Netlist {
    netlist_family(&Family::BLAKE2S)
}

/// Build the carry-hint netlist of a family, the depth-1 variant.
///
/// The boundary appends two hint words per G call after the outputs — the
/// partial sums `t1 = v[a] + v[b]` and `t3 = s1 + b1` — so each three-addend
/// sum splits into two two-addend checks between boundary words and no gate
/// reads a wire: the circuit has depth 1, the rotations and XORs riding the
/// layer's linear gates. The AND count is unchanged.
#[must_use]
pub fn netlist_family_carry_hint(fam: &Family) -> Netlist {
    let mut builder = Builder::new();
    let mut v = working_state(fam);
    let advice = fam.advice();
    let out = fam.out();
    let hints = fam.boundary_words();
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = word_form(BLOCK + sigma[2 * j]);
            let y = word_form(BLOCK + sigma[2 * j + 1]);
            let base = advice + (r * G_PER_ROUND + j) * 4;
            let call = r * G_PER_ROUND + j;
            // t1 = v[a] + v[b], then s1 = t1 + x: two two-addend checks.
            let t1 = word_form(hints + 2 * call);
            builder.add_check(&t1, &v[a], &v[b]);
            let s1 = word_form(base);
            builder.add_check(&s1, &t1, &x);
            // d1 = rotr16(v[d] ^ s1), linear.
            let d1 = rotr_form(&xor_words(&v[d], &s1), 16);
            // s2 = v[c] + d1, two addends.
            let s2 = word_form(base + 1);
            builder.add_check(&s2, &v[c], &d1);
            // b1 = rotr12(v[b] ^ s2), linear.
            let b1 = rotr_form(&xor_words(&v[b], &s2), 12);
            // t3 = s1 + b1, then s3 = t3 + y: two two-addend checks.
            let t3 = word_form(hints + 2 * call + 1);
            builder.add_check(&t3, &s1, &b1);
            let s3 = word_form(base + 2);
            builder.add_check(&s3, &t3, &y);
            // d2 = rotr8(d1 ^ s3), linear.
            let d2 = rotr_form(&xor_words(&d1, &s3), 8);
            // s4 = s2 + d2, two addends.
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

    // The feedforward check, unchanged.
    for i in 0..8 {
        let mixed = match fam.feed {
            FeedMode::XorChainingValue => xor3_words(&word_form(CV + i), &v[i], &v[i + 8]),
            FeedMode::Plain => xor_words(&v[i], &v[i + 8]),
        };
        let sum = xor_words(&word_form(out + i), &mixed);
        builder.add_zero_check(&sum);
    }
    finish(fam.boundary_words() + 2 * fam.g_calls(), builder)
}

/// Build the fixed BLAKE2s carry-hint netlist, the depth-1 variant: the
/// record's 320 advice words plus 160 hint words, a 515-word boundary that
/// zero-pads to the 1,024-word table.
#[must_use]
pub fn netlist_carry_hint() -> Netlist {
    netlist_family_carry_hint(&Family::BLAKE2S)
}

/// The working state's word forms under a family: the chaining value below
/// eight, the IV above, the fold words entering their slots as forms.
fn working_state(fam: &Family) -> Vec<WordForms> {
    let mut v: Vec<WordForms> = (0..8).map(|i| word_form(CV + i)).collect();
    let iv: [WordForms; 8] = std::array::from_fn(|i| constant_word(fam.iv[i]));
    v.extend(iv);
    for (j, &(slot, mode)) in fam.folds.iter().enumerate() {
        let w = word_form(24 + j);
        v[slot] = match mode {
            FoldMode::Xor => xor_words(&v[slot], &w),
            FoldMode::Replace => w,
        };
    }
    v
}
