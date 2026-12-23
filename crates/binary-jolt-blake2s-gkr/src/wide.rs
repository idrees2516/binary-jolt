//! The BLAKE family's u64 arm: BLAKE2b and EIP-152's BLAKE2F.
//!
//! BLAKE2b is the third instance of the BLAKE template but the first over
//! u64 words: the same G mixing function, the same message permutation and
//! the same twelve-round schedule's shape, with the rotations at 32/24/16/63
//! and the sums wrapping mod 2^64. EIP-152's BLAKE2F is the same compression
//! with the flag the precompile's 213-byte input carries XOR-folded into
//! `v[14]` — the last-node flag `f_1` is not an EIP-152 input, so the wide
//! family is one parameter set serving both. This module holds the reference
//! (RFC 7693's BLAKE2b and the EIP-152 ABI), the [`WideFamily`]
//! parameterization, the fixed netlists — record and depth-1 carry-hint — and
//! the one-cycle vectorized memory port with its software baseline.
//!
//! # The paired-word boundary
//!
//! The shared reduction's boundary table `Q(instance, word, bit)` is a table
//! of 32-bit words; a u64 word rides two consecutive table words — its low
//! half at `2w`, its high half at `2w + 1` — so the netlist's forms, the
//! witness rows and the opening's word coordinates all address 32-bit table
//! words and the shared sumcheck serves the wide family unchanged. The
//! relabeling is cost-exact: BLAKE2b's 419 u64-word boundary is 838 table
//! words padding to the 1,024-word table — 32,768 boundary bits, fifteen word
//! coordinates, the bit count a true 64-bit-word table of 512 words would
//! carry exactly.
//!
//! The boundary holds the chaining value at u64 words 0..8, the block at
//! 8..24, the fold words — the counter's halves and the final-block flag at
//! 24..27 — the four sums of every G call after them (96 calls, 384 u64
//! advice words, 24,576 advice bits) and the eight output words last: 419
//! u64 words in all. The carry-hint rows append two partial sums per G call
//! after the outputs, 611 u64 words, padding to the 2,048-word table.
//!
//! # The netlists
//!
//! Every G call commits four sums and every sum is checked by carry
//! relations instead of computed, through the wide-word twin of the shared
//! builder: a two-addend sum `s = x + y mod 2^64` costs one AND per bit but
//! the top one (63 ANDs), a three-addend sum one carry-save adder and one
//! two-addend check (126 ANDs), so each G call costs 378 ANDs and the
//! circuit 36,288 ANDs at depth 2 — the u64-scale of BLAKE2s' 14,880. The
//! carry-hint variant commits `t1 = v[a] + v[b]` and `t3 = s1 + b1` per G
//! call, splitting the three-addend checks into two-addend ones between
//! boundary words: depth 1, the same 36,288 ANDs.
//!
//! # The port call
//!
//! The one-cycle vectorized memory port of `specs/blake2s-port-calls.md`
//! rides the wide family through the same span shape —
//! `[ cv ×8 | block ×16 | folds ×F | out ×8 ]` in u64 words, 35 for
//! BLAKE2b — and the chained multi-block ABI covers a whole message with
//! one call over `[cv ×8 | blocks ×16K | first_t ×2 | last_t ×2 | f | out
//! ×8]`, 128-byte blocks. The software baseline the port replaces is the
//! single-issue RV64I model of the guest loop: one load per u64 word, twelve
//! ALU ops per G call — 1,187 cycles per BLAKE2b compression the one-cycle
//! port call eliminates.

// The span-length assert at each port call's head pins the lengths the
// slice conversions check; a failed expect is this module's own bug.
#![expect(clippy::expect_used, reason = "the span's own length assert pins the conversion")]

use crate::blake2s::{G_INDICES, SIGMA};
use binary_jolt_sha256_gkr::netlist::{Form, Gate, Layer, Netlist};

/// The BLAKE2b initialization vector, RFC 7693 (the SHA-512 IV).
#[rustfmt::skip]
pub const IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908, 0xbb67_ae85_84ca_a73b, 0x3c6e_f372_fe94_f82b, 0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1, 0x9b05_688c_2b3e_6c1f, 0x1f83_d9ab_fb41_bd6b, 0x5be0_cd19_137e_2179,
];

/// Rounds per BLAKE2b compression, RFC 7693. EIP-152's BLAKE2F at its
/// standard instance; the precompile's rounds input is the reference
/// function's parameter.
pub const ROUNDS: usize = 12;

/// G calls per round, RFC 7693.
pub const G_PER_ROUND: usize = 8;

/// G calls per BLAKE2b compression.
pub const G_CALLS: usize = ROUNDS * G_PER_ROUND;

/// The feedforward's counter and flag slots, RFC 7693: `v[12] ^= t0`,
/// `v[13] ^= t1`, `v[14] ^= f0`; EIP-152's `f` is `f0` and `f1` stays zero,
/// so the wide family's folds are these three.
pub const FOLD_SLOTS: [usize; 3] = [12, 13, 14];

/// Boundary u64 word index of `h[0]`.
pub const CV: usize = 0;
/// Boundary u64 word index of `m[0]`.
pub const BLOCK: usize = 8;
/// Boundary u64 word index of the counter's low half; the high half and the
/// final-block flag follow.
pub const T0: usize = 24;
/// Boundary u64 word index of the first committed sum.
pub const ADVICE: usize = 27;
/// Advice u64 words the record commits: the four sums of every G call.
pub const ADVICE_WORDS: usize = G_CALLS * 4;
/// Advice bits the record commits.
pub const ADVICE_BITS: usize = ADVICE_WORDS * 64;
/// Boundary u64 word index of the first output word.
pub const OUT: usize = ADVICE + ADVICE_WORDS;
/// The committed and read u64 words of one BLAKE2b compression, 419 in
/// all: 8 chaining words, 16 block words, 2 counter words, 1 flag word,
/// 384 advice words, 8 output words.
pub const BOUNDARY_WORDS: usize = OUT + 8;
/// Boundary u64 word index of the first carry-hint word, after the outputs.
pub const HINTS: usize = BOUNDARY_WORDS;
/// The carry-hint boundary: the record's 419 u64 words plus two hint words
/// per G call, 611 in all.
pub const HINT_BOUNDARY_WORDS: usize = BOUNDARY_WORDS + 2 * G_CALLS;

/// A BLAKE family parameter set over u64 words: the G mixing function
/// BLAKE2b and EIP-152's BLAKE2F share, with the round count, the
/// initialization vector, the message permutation and the counter and flag
/// words folded into the working state's second half by XOR as parameters.
///
/// BLAKE2b and BLAKE2F's compressions are the same function: the EIP-152
/// precompile's `f` byte is the final-block flag `f0`, the last-node flag
/// `f1` is not an input and stays zero, and the feedforward is
/// `h'_i = cv_i ⊕ v_i ⊕ v_{i+8}` for both. The difference is the ABI: the
/// BLAKE2b digest parameterizes the initialization and pads, while EIP-152's
/// caller supplies `h`, `t` and `f` per 213-byte call and the rounds count
/// is the reference function's parameter.
#[derive(Clone, Debug)]
pub struct WideFamily {
    /// G rounds per compression: BLAKE2b and BLAKE2F twelve.
    pub rounds: usize,
    /// The initialization vector, `v[8..16]`.
    pub iv: [u64; 8],
    /// The message-word permutation rows, taken round-robin: row
    /// `round % sigma.len()` — RFC 7693's ten rows, so rounds past ten
    /// repeat from row zero.
    pub sigma: &'static [[usize; 16]],
    /// The working-state slots the boundary's counter and flag words
    /// XOR-fold into: `[12, 13, 14]`, the counter's halves and `f0`.
    pub folds: &'static [usize],
}

impl WideFamily {
    /// G calls per compression.
    #[must_use]
    pub fn g_calls(&self) -> usize {
        self.rounds * G_PER_ROUND
    }

    /// Boundary u64 word index of the first advice word (the first G call's
    /// first sum): after the chaining value, block and fold words.
    #[must_use]
    pub fn advice(&self) -> usize {
        24 + self.folds.len()
    }

    /// Advice u64 words the record commits: the four sums of every G call.
    #[must_use]
    pub fn advice_words(&self) -> usize {
        self.g_calls() * 4
    }

    /// Boundary u64 word index of the first output word.
    #[must_use]
    pub fn out(&self) -> usize {
        self.advice() + self.advice_words()
    }

    /// The committed and read u64 words of one compression.
    #[must_use]
    pub fn boundary_words(&self) -> usize {
        self.out() + 8
    }

    /// The BLAKE2b family, RFC 7693: twelve rounds, the SHA-512 IV, the
    /// counter's halves and final-block flag XOR-folded into `v[12..15]`,
    /// the feedforward XORing the chaining value — EIP-152's BLAKE2F at its
    /// standard twelve-round instance is the same compression.
    pub const BLAKE2B: WideFamily = WideFamily {
        rounds: ROUNDS,
        iv: IV,
        sigma: &SIGMA,
        folds: &FOLD_SLOTS,
    };

    /// The BLAKE2F family at an EIP-152 rounds input: the same parameter
    /// set at `rounds` rounds — twelve the standard instance, twenty-four
    /// the higher-round variant. The netlist is fixed per rounds count; the
    /// reference [`blake2f`] computes any.
    #[must_use]
    pub fn blake2f(rounds: usize) -> WideFamily {
        WideFamily {
            rounds,
            iv: IV,
            sigma: &SIGMA,
            folds: &FOLD_SLOTS,
        }
    }
}

/// The honest sequences of one wide-family compression: the four sums of
/// every G call, in call order, and the output words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideFamilyTrace {
    /// The four sums of each G call: `sums[call] = [s1, s2, s3, s4]`.
    pub sums: Vec<[u64; 4]>,
    /// The output words `h'`.
    pub out: [u64; 8],
}

/// The honest sequences of one BLAKE2b compression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideTrace {
    /// The four sums of each G call: `sums[call] = [s1, s2, s3, s4]`.
    pub sums: [[u64; 4]; G_CALLS],
    /// The output words `h'`.
    pub out: [u64; 8],
}

/// The hinted sequences of one wide-family compression: the record's sums
/// plus the carry-hint words the depth-1 netlist commits, two partial sums
/// per G call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideFamilyHintedTrace {
    /// The record's honest sequences.
    pub trace: WideFamilyTrace,
    /// The two partial sums of each G call: `[t1, t3]`.
    pub hints: Vec<[u64; 2]>,
}

/// The mixing function G over the u64 working state, RFC 7693, recording
/// its four sums.
fn g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) -> [u64; 4] {
    let (sums, _hints) = g_hinted(v, a, b, c, d, x, y);
    sums
}

/// The mixing function G over the u64 working state, recording its four
/// sums and the two partial sums the carry-hint variant commits:
/// `t1 = v[a] + v[b]`, the prefix of the first three-addend sum, and
/// `t3 = s1 + b1`, the prefix of the third. The rotations are BLAKE2b's:
/// 32, 24, 16 and 63.
fn g_hinted(
    v: &mut [u64; 16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    x: u64,
    y: u64,
) -> ([u64; 4], [u64; 2]) {
    let t1 = v[a].wrapping_add(v[b]);
    v[a] = t1.wrapping_add(x);
    let s1 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    let s2 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    let t3 = s1.wrapping_add(v[b]);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    let s3 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    let s4 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(63);
    ([s1, s2, s3, s4], [t1, t3])
}

/// The working state's initialization under a wide family: the chaining
/// value below eight, the IV above, the fold words XORed into their slots.
fn init_state(fam: &WideFamily, cv: &[u64; 8], fold_words: &[u64]) -> [u64; 16] {
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(cv);
    v[8..].copy_from_slice(&fam.iv);
    for (j, &slot) in fam.folds.iter().enumerate() {
        v[slot] ^= fold_words[j];
    }
    v
}

/// Compress one block under a wide family, recording the committed sums.
///
/// `fold_words` holds the family's boundary words beyond the block, in
/// family order: the counter's low half, its high half and the final-block
/// flag — zero or `0xFFFF_FFFF_FFFF_FFFF`.
#[must_use]
pub fn compress_wide_family(
    fam: &WideFamily,
    cv: &[u64; 8],
    block: &[u64; 16],
    fold_words: &[u64],
) -> WideFamilyTrace {
    debug_assert_eq!(
        fold_words.len(),
        fam.folds.len(),
        "one fold word per family fold"
    );
    let mut v = init_state(fam, cv, fold_words);
    let mut sums = vec![[0u64; 4]; fam.g_calls()];
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = block[sigma[2 * j]];
            let y = block[sigma[2 * j + 1]];
            sums[r * G_PER_ROUND + j] = g(&mut v, a, b, c, d, x, y);
        }
    }
    let mut out = [0u64; 8];
    for (i, word) in out.iter_mut().enumerate() {
        *word = cv[i] ^ v[i] ^ v[i + 8];
    }
    WideFamilyTrace { sums, out }
}

/// Compress one block under a wide family, recording the sums and the
/// carry-hint words of the depth-1 netlist: `t1 = v[a] + v[b]` and
/// `t3 = s1 + b1` per G call, the prefixes of the two three-addend sums.
#[must_use]
pub fn compress_wide_family_with_hints(
    fam: &WideFamily,
    cv: &[u64; 8],
    block: &[u64; 16],
    fold_words: &[u64],
) -> WideFamilyHintedTrace {
    debug_assert_eq!(
        fold_words.len(),
        fam.folds.len(),
        "one fold word per family fold"
    );
    let mut v = init_state(fam, cv, fold_words);
    let mut sums = vec![[0u64; 4]; fam.g_calls()];
    let mut hints = vec![[0u64; 2]; fam.g_calls()];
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
    let mut out = [0u64; 8];
    for (i, word) in out.iter_mut().enumerate() {
        *word = cv[i] ^ v[i] ^ v[i + 8];
    }
    WideFamilyHintedTrace {
        trace: WideFamilyTrace { sums, out },
        hints,
    }
}

/// Compress one BLAKE2b block under a chaining value, recording the
/// committed sums.
///
/// `t` is the byte offset of the block's end as BLAKE2b's 128-bit counter
/// (the counter's low half first), and `last` sets the final-block flag.
#[must_use]
pub fn compress(cv: &[u64; 8], block: &[u64; 16], t: u128, last: bool) -> WideTrace {
    let fold_words = [
        t as u64,                    // the counter's low half, t0
        (t >> 64) as u64,            // the counter's high half, t1
        if last { u64::MAX } else { 0 }, // the final-block flag, f0
    ];
    let family = compress_wide_family(&WideFamily::BLAKE2B, cv, block, &fold_words);
    WideTrace {
        sums: family.sums.try_into().unwrap_or([[0; 4]; G_CALLS]),
        out: family.out,
    }
}

/// The EIP-152 BLAKE2F compression: `rounds` rounds of the wide G over the
/// caller-supplied state, the counters and the final-block flag, RFC 7693's
/// `F` with the last-node flag zero — the precompile's shape.
///
/// `t` holds the two 64-bit offset counters `[t_0, t_1]` as the EIP's input
/// carries them, and `f` is the final block indicator.
#[must_use]
pub fn blake2f(rounds: usize, h: &[u64; 8], m: &[u64; 16], t: [u64; 2], f: bool) -> [u64; 8] {
    let fam = WideFamily::blake2f(rounds);
    let fold_words = [t[0], t[1], if f { u64::MAX } else { 0 }];
    compress_wide_family(&fam, h, m, &fold_words).out
}

/// One BLAKE2b compression call: a chaining value, a block, the 128-bit
/// counter and the final-block flag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressInput {
    /// The input chaining value.
    pub cv: [u64; 8],
    /// The message block, little-endian u64 words.
    pub block: [u64; 16],
    /// The 128-bit byte offset of the block's end, the counter BLAKE2b
    /// mixes in.
    pub t: u128,
    /// Whether this block is the message's last.
    pub last: bool,
}

impl CompressInput {
    /// The family's fold words: the counter's low and high halves and the
    /// final-block flag word.
    #[must_use]
    pub fn fold_words(&self) -> Vec<u64> {
        vec![
            self.t as u64,
            (self.t >> 64) as u64,
            if self.last { u64::MAX } else { 0 },
        ]
    }
}

/// One EIP-152 call decoded from the precompile's 213-byte input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blake2fCall {
    /// The rounds count, a 32-bit big-endian word.
    pub rounds: u32,
    /// The state vector, eight little-endian u64 words.
    pub h: [u64; 8],
    /// The message block vector, sixteen little-endian u64 words.
    pub m: [u64; 16],
    /// The offset counters `[t_0, t_1]`.
    pub t: [u64; 2],
    /// The final block indicator.
    pub f: bool,
}

/// Why a 213-byte BLAKE2F input fails to decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blake2fError {
    /// The input is not exactly 213 bytes.
    Length,
    /// The final block indicator is neither 0 nor 1.
    Flag,
}

/// Decode one EIP-152 BLAKE2F call from the precompile's 213-byte input:
/// four bytes of rounds big-endian, sixty-four of state and one hundred
/// twenty-eight of message little-endian, sixteen of counters and one flag
/// byte, `0` or `1`.
///
/// # Errors
/// Returns [`Blake2fError::Length`] for any length but 213 and
/// [`Blake2fError::Flag`] for a flag byte besides 0 or 1.
pub fn blake2f_calldata(input: &[u8]) -> Result<Blake2fCall, Blake2fError> {
    if input.len() != 213 {
        return Err(Blake2fError::Length);
    }
    let flag = input[212];
    if flag > 1 {
        return Err(Blake2fError::Flag);
    }
    let word = |at: usize| -> u64 {
        let mut bytes = [0u8; 8];
        bytes.copy_from_slice(&input[at..at + 8]);
        u64::from_le_bytes(bytes)
    };
    let mut rounds_bytes = [0u8; 4];
    rounds_bytes.copy_from_slice(&input[0..4]);
    Ok(Blake2fCall {
        rounds: u32::from_be_bytes(rounds_bytes),
        h: std::array::from_fn(|i| word(4 + 8 * i)),
        m: std::array::from_fn(|i| word(68 + 8 * i)),
        t: [word(196), word(204)],
        f: flag == 1,
    })
}

/// The BLAKE2b-512 digest of a message, as eight little-endian words.
#[must_use]
pub fn digest(message: &[u8]) -> [u64; 8] {
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ 64; // unkeyed, 64-byte digest, RFC 7693
    let mut t = 0u128;
    // The full blocks more input follows, RFC 7693's lazy buffering.
    let non_last = message.len().div_ceil(128).saturating_sub(1);
    for i in 0..non_last {
        t = t.wrapping_add(128);
        let block = block_words(&message[128 * i..128 * (i + 1)]);
        h = compress(&h, &block, t, false).out;
    }
    // The final block: the tail from there, zero-padded to 128 bytes.
    let start = 128 * non_last;
    let mut buf = [0u8; 128];
    buf[..message.len() - start].copy_from_slice(&message[start..]);
    t = u128::try_from(message.len()).unwrap_or(0);
    compress(&h, &block_words(&buf), t, true).out
}

/// The sixteen little-endian u64 words of a 128-byte buffer.
pub(crate) fn block_words(buf: &[u8]) -> [u64; 16] {
    let mut block = [0u64; 16];
    for (word, bytes) in block.iter_mut().zip(buf.as_chunks::<8>().0) {
        *word = u64::from_le_bytes(*bytes);
    }
    block
}

/// Pack one row of u64 boundary words into the paired 32-bit table words the
/// shared reduction's boundary carries: low half at `2w`, high at `2w + 1`.
#[must_use]
pub fn pack_row(row: &[u64]) -> Vec<u32> {
    let mut words = Vec::with_capacity(2 * row.len());
    for value in row {
        words.push(u32::try_from(value & u64::from(u32::MAX)).unwrap_or(0));
        words.push(u32::try_from(*value >> 32).unwrap_or(0));
    }
    words
}

/// Bits per wide word.
pub(crate) const WORD: usize = 64;

/// The word forms of one u64 word of the boundary: bit `b`'s affine form,
/// addressed through the paired table words — the low half's bits read
/// boundary word `2w`, the high half's word `2w + 1`.
pub type WideForms = [Form; WORD];

/// The forms of one boundary u64 word at `word`.
#[must_use]
pub fn wide_word_form(word: usize) -> WideForms {
    std::array::from_fn(|bit| {
        if bit < 32 {
            Form::bit(2 * word, bit)
        } else {
            Form::bit(2 * word + 1, bit - 32)
        }
    })
}

/// The forms of one constant u64 word, least significant bit first.
#[must_use]
pub fn wide_constant(value: u64) -> WideForms {
    std::array::from_fn(|bit| Form::constant((value >> bit) & 1 == 1))
}

/// The XOR of two u64 words, bit by bit.
#[must_use]
pub fn wide_xor(x: &WideForms, y: &WideForms) -> WideForms {
    std::array::from_fn(|bit| x[bit].xor(&y[bit]))
}

/// The XOR of three u64 words, bit by bit.
#[must_use]
pub fn wide_xor3(x: &WideForms, y: &WideForms, z: &WideForms) -> WideForms {
    wide_xor(&wide_xor(x, y), z)
}

/// `ROTR^n(x)` over u64: result bit `b` is bit `(b + n) mod 64` of `x`.
#[must_use]
pub fn wide_rotr(x: &WideForms, n: usize) -> WideForms {
    std::array::from_fn(|bit| x[(bit + n) % WORD].clone())
}

/// `2v`: the carry word of a u64 carry-save adder, shifted one bit left.
/// The top bit of `v` leaves the word, so its AND is never built.
#[must_use]
fn wide_shift(v: &WideForms) -> WideForms {
    std::array::from_fn(|bit| {
        if bit == 0 {
            Form::constant(false)
        } else {
            v[bit - 1].clone()
        }
    })
}

/// A netlist under construction over u64 word forms, the wide twin of the
/// shared crate's [`Builder`](binary_jolt_sha256_gkr::builder::Builder): one
/// gate list per layer, the layer of each gate `1 +` the deepest wire its
/// forms read, wire slots contiguous from zero per layer. The gate shapes
/// and the finish reordering are identical, so the shared sumcheck serves
/// the wide netlists unchanged; only the word width differs.
#[derive(Default)]
pub struct WideBuilder {
    layers: Vec<Layer>,
}

impl WideBuilder {
    /// A builder with no layers yet; layers grow as gates demand them.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The layer list, extended to hold layer `layer` (one-based).
    fn layers_for(&mut self, layer: usize) -> &mut Vec<Layer> {
        while self.layers.len() < layer {
            self.layers.push(Layer::default());
        }
        &mut self.layers
    }

    /// The deepest wire layer the kept forms read, zero for boundary-only
    /// forms.
    fn wire_depth(forms: &[&Form]) -> usize {
        forms
            .iter()
            .flat_map(|form| form.terms.iter())
            .filter_map(|term| match *term {
                binary_jolt_sha256_gkr::netlist::Term::Boundary { .. } => None,
                binary_jolt_sha256_gkr::netlist::Term::Wire { layer, .. } => Some(layer),
            })
            .max()
            .unwrap_or(0)
    }

    /// Add the wire gate word `o = a·b ⊕ c` for the bits in `keep`, each
    /// bit's output in its own layer as its forms demand. Returns the
    /// output's word forms, constant outside `keep`.
    #[must_use]
    pub fn add_gate(
        &mut self,
        a: &WideForms,
        b: &WideForms,
        c: &WideForms,
        keep: &[usize],
    ) -> WideForms {
        let mut out: WideForms = std::array::from_fn(|_| Form::constant(false));
        for &bit in keep {
            let forms = [&a[bit], &b[bit], &c[bit]];
            let layer = 1 + Self::wire_depth(&forms);
            let slot = self.layers_for(layer)[layer - 1].wires;
            self.layers_for(layer)[layer - 1].gates.push(Gate {
                layer,
                a: a[bit].clone(),
                b: b[bit].clone(),
                c: c[bit].clone(),
                out: Some(slot),
            });
            self.layers_for(layer)[layer - 1].wires += 1;
            out[bit] = Form {
                terms: vec![binary_jolt_sha256_gkr::netlist::Term::Wire { layer, slot }],
                flip: false,
            };
        }
        out
    }

    /// One u64 carry-save adder: `x + y + z = u + 2v`, `u` linear and `v`
    /// the AND word `v = z ⊕ (x ⊕ z)(y ⊕ z)` with the ANDs for the kept
    /// bits below the top.
    #[must_use]
    pub fn csa(&mut self, x: &WideForms, y: &WideForms, z: &WideForms) -> (WideForms, WideForms) {
        let u = wide_xor3(x, y, z);
        let a = wide_xor(x, z);
        let b = wide_xor(y, z);
        let keep: Vec<usize> = (0..WORD - 1).collect();
        let v = self.add_gate(&a, &b, z, &keep);
        (u, v)
    }

    /// The check gates for `s = x + y mod 2^64`: one AND relation per bit
    /// but the top one, whose product would constrain the dropped
    /// carry-out, and the linear constraint `c_0 = 0`.
    pub fn add_check(&mut self, s: &WideForms, x: &WideForms, y: &WideForms) {
        for bit in 0..WORD - 1 {
            let c_here = s[bit].xor(&x[bit]).xor(&y[bit]);
            let c_next = s[bit + 1].xor(&x[bit + 1]).xor(&y[bit + 1]);
            let a = s[bit].xor(&y[bit]);
            let b = s[bit].xor(&x[bit]);
            let c = c_here.xor(&c_next);
            let forms = [&a, &b, &c];
            let layer = 1 + Self::wire_depth(&forms);
            let layers = self.layers_for(layer);
            layers[layer - 1].gates.push(Gate {
                layer,
                a,
                b,
                c,
                out: None,
            });
        }
        let c0 = s[0].xor(&x[0]).xor(&y[0]);
        let one = Form::constant(true);
        let zero = Form::constant(false);
        let forms = [&c0, &one, &zero];
        let layer = 1 + Self::wire_depth(&forms);
        let layers = self.layers_for(layer);
        layers[layer - 1].gates.push(Gate {
            layer,
            a: c0,
            b: one,
            c: zero,
            out: None,
        });
    }

    /// The check gates for the three-addend sum `s = x + y + z mod 2^64`:
    /// one u64 carry-save adder and one two-addend check, 126 ANDs in all.
    pub fn add_check3(&mut self, s: &WideForms, x: &WideForms, y: &WideForms, z: &WideForms) {
        let (u, v) = self.csa(x, y, z);
        self.add_check(s, &u, &wide_shift(&v));
    }

    /// The zero-check gates for a linear u64 word: each bit's form
    /// constrained to zero, one gate per bit, no ANDs.
    pub fn add_zero_check(&mut self, sum: &WideForms) {
        let one = Form::constant(true);
        let zero = Form::constant(false);
        for form in &sum[..] {
            let forms = [form, &one, &zero];
            let layer = 1 + Self::wire_depth(&forms);
            let layers = self.layers_for(layer);
            layers[layer - 1].gates.push(Gate {
                layer,
                a: form.clone(),
                b: one.clone(),
                c: zero.clone(),
                out: None,
            });
        }
    }
}

/// Close a wide builder into a netlist of `boundary_table_words` 32-bit
/// table words: wire gates before check gates in every layer — a wire slot
/// is its gate index and the sumcheck's gate space keeps wires contiguous —
/// trailing layers without gates folding away.
#[must_use]
pub fn finish_wide(boundary_table_words: usize, mut builder: WideBuilder) -> Netlist {
    for layer in &mut builder.layers {
        layer.gates.sort_by_key(|gate| gate.out.is_none());
    }
    while builder
        .layers
        .last()
        .is_some_and(|layer| layer.gates.is_empty())
    {
        let _unused = builder.layers.pop();
    }
    Netlist {
        boundary_words: boundary_table_words,
        layers: builder.layers,
    }
}

/// The working state's u64 word forms under a wide family: the chaining
/// value below eight, the IV above, the fold words XOR-folded into their
/// slots as forms.
fn working_state(fam: &WideFamily) -> Vec<WideForms> {
    let mut v: Vec<WideForms> = (0..8).map(|i| wide_word_form(CV + i)).collect();
    let iv: [WideForms; 8] = std::array::from_fn(|i| wide_constant(fam.iv[i]));
    v.extend(iv);
    for (j, &slot) in fam.folds.iter().enumerate() {
        let w = wide_word_form(24 + j);
        v[slot] = wide_xor(&v[slot], &w);
    }
    v
}

/// Build the fixed netlist of a wide family: the record's advice is the
/// four sums of every G call, every other word linear in them.
///
/// The working state's forms: `v[0..8]` from the chaining value, `v[8..16]`
/// from the IV with the fold words XORed into their slots, the G calls'
/// sums committed as advice, and every check reading boundary-linear forms
/// or the carry-save wires of the two three-addend sums per call: the
/// circuit has depth 2 with 378 ANDs per G call — 36,288 for BLAKE2b's
/// ninety-six.
#[must_use]
pub fn netlist_wide_family(fam: &WideFamily) -> Netlist {
    let mut builder = WideBuilder::new();
    let mut v = working_state(fam);
    let advice = fam.advice();
    let out = fam.out();
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = wide_word_form(BLOCK + sigma[2 * j]);
            let y = wide_word_form(BLOCK + sigma[2 * j + 1]);
            let base = advice + (r * G_PER_ROUND + j) * 4;
            // s1 = v[a] + v[b] + x, three addends.
            let s1 = wide_word_form(base);
            builder.add_check3(&s1, &v[a], &v[b], &x);
            // d1 = rotr32(v[d] ^ s1), linear.
            let d1 = wide_rotr(&wide_xor(&v[d], &s1), 32);
            // s2 = v[c] + d1, two addends.
            let s2 = wide_word_form(base + 1);
            builder.add_check(&s2, &v[c], &d1);
            // b1 = rotr24(v[b] ^ s2), linear.
            let b1 = wide_rotr(&wide_xor(&v[b], &s2), 24);
            // s3 = s1 + b1 + y, three addends.
            let s3 = wide_word_form(base + 2);
            builder.add_check3(&s3, &s1, &b1, &y);
            // d2 = rotr16(d1 ^ s3), linear.
            let d2 = wide_rotr(&wide_xor(&d1, &s3), 16);
            // s4 = s2 + d2, two addends.
            let s4 = wide_word_form(base + 3);
            builder.add_check(&s4, &s2, &d2);
            // b2 = rotr63(b1 ^ s4), linear.
            let b2 = wide_rotr(&wide_xor(&b1, &s4), 63);
            v[a] = s3;
            v[b] = b2;
            v[c] = s4;
            v[d] = d2;
        }
    }

    // The feedforward check `h'_i = cv_i ⊕ v_i ⊕ v_{i+8}`, linear in the
    // boundary.
    for i in 0..8 {
        let mixed = wide_xor3(&wide_word_form(CV + i), &v[i], &v[i + 8]);
        let sum = wide_xor(&wide_word_form(out + i), &mixed);
        builder.add_zero_check(&sum);
    }
    finish_wide(2 * fam.boundary_words(), builder)
}

/// Build the fixed BLAKE2b compression netlist.
///
/// The record's 384 u64 advice words are the four sums of every G call; the
/// 419-u64-word boundary is 838 table words padding to the 1,024-word table
/// — fifteen word coordinates. Depth 2 with 36,288 ANDs.
#[must_use]
pub fn netlist() -> Netlist {
    netlist_wide_family(&WideFamily::BLAKE2B)
}

/// Build the carry-hint netlist of a wide family, the depth-1 variant.
///
/// The boundary appends two hint u64 words per G call after the outputs —
/// the partial sums `t1 = v[a] + v[b]` and `t3 = s1 + b1` — so each
/// three-addend sum splits into two two-addend checks between boundary
/// words and no gate reads a wire: the circuit has depth 1, the rotations
/// and XORs riding the layer's linear gates. The AND count is unchanged.
#[must_use]
pub fn netlist_wide_family_carry_hint(fam: &WideFamily) -> Netlist {
    let mut builder = WideBuilder::new();
    let mut v = working_state(fam);
    let advice = fam.advice();
    let out = fam.out();
    let hints = fam.boundary_words();
    for r in 0..fam.rounds {
        let sigma = &fam.sigma[r % fam.sigma.len()];
        for j in 0..G_PER_ROUND {
            let (a, b, c, d) = G_INDICES[j];
            let x = wide_word_form(BLOCK + sigma[2 * j]);
            let y = wide_word_form(BLOCK + sigma[2 * j + 1]);
            let base = advice + (r * G_PER_ROUND + j) * 4;
            let call = r * G_PER_ROUND + j;
            // t1 = v[a] + v[b], then s1 = t1 + x: two two-addend checks.
            let t1 = wide_word_form(hints + 2 * call);
            builder.add_check(&t1, &v[a], &v[b]);
            let s1 = wide_word_form(base);
            builder.add_check(&s1, &t1, &x);
            // d1 = rotr32(v[d] ^ s1), linear.
            let d1 = wide_rotr(&wide_xor(&v[d], &s1), 32);
            // s2 = v[c] + d1, two addends.
            let s2 = wide_word_form(base + 1);
            builder.add_check(&s2, &v[c], &d1);
            // b1 = rotr24(v[b] ^ s2), linear.
            let b1 = wide_rotr(&wide_xor(&v[b], &s2), 24);
            // t3 = s1 + b1, then s3 = t3 + y: two two-addend checks.
            let t3 = wide_word_form(hints + 2 * call + 1);
            builder.add_check(&t3, &s1, &b1);
            let s3 = wide_word_form(base + 2);
            builder.add_check(&s3, &t3, &y);
            // d2 = rotr16(d1 ^ s3), linear.
            let d2 = wide_rotr(&wide_xor(&d1, &s3), 16);
            // s4 = s2 + d2, two addends.
            let s4 = wide_word_form(base + 3);
            builder.add_check(&s4, &s2, &d2);
            // b2 = rotr63(b1 ^ s4), linear.
            let b2 = wide_rotr(&wide_xor(&b1, &s4), 63);
            v[a] = s3;
            v[b] = b2;
            v[c] = s4;
            v[d] = d2;
        }
    }

    // The feedforward check, unchanged.
    for i in 0..8 {
        let mixed = wide_xor3(&wide_word_form(CV + i), &v[i], &v[i + 8]);
        let sum = wide_xor(&wide_word_form(out + i), &mixed);
        builder.add_zero_check(&sum);
    }
    finish_wide(
        2 * (fam.boundary_words() + 2 * fam.g_calls()),
        builder,
    )
}

/// Build the fixed BLAKE2b carry-hint netlist, the depth-1 variant: the
/// record's 384 advice u64 words plus 192 hint u64 words, a 611-u64-word
/// boundary — 1,222 table words padding to the 2,048-word table.
#[must_use]
pub fn netlist_carry_hint() -> Netlist {
    netlist_wide_family_carry_hint(&WideFamily::BLAKE2B)
}

/// A chained sequence of u64 compressions: the multi-block ABI's
/// guest-side shape over BLAKE2b's 128-byte blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideChainInput {
    /// The initial chaining value, the only one read from RAM.
    pub cv: [u64; 8],
    /// The message blocks, little-endian u64 words.
    pub blocks: Vec<[u64; 16]>,
    /// The 128-bit counter of the chain's first block, its byte offset.
    pub first_t: u128,
    /// The 128-bit counter of the chain's final block, its byte offset.
    pub last_t: u128,
    /// The final-block flag on the last block.
    pub last: bool,
}

impl WideChainInput {
    /// The chain's length, its block count.
    #[must_use]
    pub fn blocks(&self) -> usize {
        self.blocks.len()
    }

    /// The 128-bit counter of block `j`: the interior blocks advance by the
    /// 128-byte block size from `first_t`, the final block carries
    /// `last_t` — a partial final block's byte count closes below its
    /// full-block offset.
    #[must_use]
    pub fn t(&self, j: usize) -> u128 {
        if j + 1 == self.blocks.len() {
            self.last_t
        } else {
            self.first_t + u128::try_from(128 * j).unwrap_or(0)
        }
    }

    /// Whether block `j` is the chain's last.
    #[must_use]
    pub fn is_last(&self, j: usize) -> bool {
        self.last && j + 1 == self.blocks.len()
    }
}

/// The multi-block compression of a u64 chain: `K` consecutive BLAKE2b
/// compressions with each output feeding the next chaining value, RFC
/// 7693's BLAKE2b-512 without the parameterized initialization and padding.
#[must_use]
pub fn chained_compress(chain: &WideChainInput) -> [u64; 8] {
    let mut cv = chain.cv;
    for (j, block) in chain.blocks.iter().enumerate() {
        cv = compress(&cv, block, chain.t(j), chain.is_last(j)).out;
    }
    cv
}

/// The chains of a multi-block message under a parameterized chaining
/// value, RFC 7693's lazy buffering over 128-byte blocks: `K` blocks with
/// the last zero-padded to 128 bytes, the first counter at 128 and the
/// last at the message's byte length.
#[must_use]
pub fn message_chain(h0: [u64; 8], message: &[u8]) -> WideChainInput {
    let non_last = message.len().div_ceil(128).saturating_sub(1);
    let mut blocks = Vec::with_capacity(non_last + 1);
    for i in 0..non_last {
        blocks.push(block_words(&message[128 * i..128 * (i + 1)]));
    }
    let start = 128 * non_last;
    let mut buf = [0u8; 128];
    buf[..message.len() - start].copy_from_slice(&message[start..]);
    blocks.push(block_words(&buf));
    WideChainInput {
        cv: h0,
        blocks,
        first_t: 128,
        last_t: u128::try_from(message.len()).unwrap_or(0),
        last: true,
    }
}

/// The number of cycles one port call burns: the ABI's own invariant, one
/// compression per cycle through the vectorized memory ports.
pub const PORT_CYCLES: u64 = 1;

/// The u64 word offset of the chaining value in the span.
pub const SPAN_CV: usize = 0;

/// The u64 word offset of the message block in the span.
pub const SPAN_BLOCK: usize = 8;

/// The u64 word offset of the fold words in the span.
pub const SPAN_FOLDS: usize = 24;

/// The u64 words one single-block wide port call spans: chaining value,
/// block, fold words and output.
#[must_use]
pub fn span_words(_fam: &WideFamily) -> usize {
    24 + _fam.folds.len() + 8
}

/// The u64 word offset of the first output word in the span.
#[must_use]
pub fn out_at(fam: &WideFamily) -> usize {
    24 + fam.folds.len()
}

/// One single-block wide compression through the vectorized memory port.
///
/// The span holds `[ cv ×8 | block ×16 | folds ×F | out ×8 ]` in u64 words
/// and one call reads the input words, performs the compression and writes
/// the eight output words back into the span, all in [`PORT_CYCLES`]
/// cycles. The fold words pass through as the record reads them: the
/// counter's halves and the final-block flag.
///
/// # Panics
/// Panics when the span's length is not [`span_words`].
pub fn port_call(fam: &WideFamily, span: &mut [u64]) -> [u64; 8] {
    assert_eq!(
        span.len(),
        span_words(fam),
        "the port span is {} words",
        span_words(fam)
    );
    let cv: [u64; 8] = span[SPAN_CV..SPAN_CV + 8]
        .try_into()
        .expect("eight chaining words");
    let block: [u64; 16] = span[SPAN_BLOCK..SPAN_BLOCK + 16]
        .try_into()
        .expect("sixteen block words");
    let fold_words: Vec<u64> = span[SPAN_FOLDS..SPAN_FOLDS + fam.folds.len()].to_vec();
    let trace = compress_wide_family(fam, &cv, &block, &fold_words);
    let at = out_at(fam);
    span[at..at + 8].copy_from_slice(&trace.out);
    trace.out
}

/// The software baseline one wide port call replaces: a single-issue RV64I
/// model of the guest loop.
///
/// The model counts the memory traffic and the mixing arithmetic the loop
/// must issue: the input words moved one u64 word per RV64 load, the output
/// words one per store, and the G calls' additions, rotations and XORs —
/// twelve per call over the family's round count. It is a floor, not an
/// estimate of any compiler's output.
#[must_use]
pub fn software_cycles(fam: &WideFamily) -> u64 {
    let loads = (24 + fam.folds.len()) as u64;
    let stores = 8u64;
    let alu = fam.g_calls() as u64 * 12;
    loads + stores + alu
}

/// The u64 words a chain's port span holds: chaining value, the `K` blocks,
/// the first and final 128-bit counters, the final-block flag and the
/// output.
#[must_use]
pub fn chain_span_words(blocks: usize) -> usize {
    SPAN_BLOCK + 16 * blocks + 5 + 8
}

/// One multi-block wide compression through the vectorized memory port: the
/// chained ABI of [`WideChainInput`] as one call.
///
/// The span holds `[cv ×8 | blocks ×16K | first_t0, first_t1, last_t0,
/// last_t1, f | out ×8]` in u64 words and one call performs every
/// compression of the chain, reading only the first chaining value from RAM
/// and writing only the last output back, in [`PORT_CYCLES`] cycles for the
/// whole call. The interior chaining values stay inside the committed
/// table; the port never moves them through guest RAM.
///
/// # Panics
/// Panics when the span's length is not [`chain_span_words`] for the span's
/// own block count.
pub fn port_call_chain(span: &mut [u64]) -> [u64; 8] {
    let blocks = {
        // The block count is implied by the span's own length.
        let tail = SPAN_BLOCK + 5 + 8;
        assert!(span.len() >= tail, "the chain span holds at least the tail");
        (span.len() - tail) / 16
    };
    assert_eq!(
        span.len(),
        chain_span_words(blocks),
        "the chain span is {} words for {} blocks",
        chain_span_words(blocks),
        blocks
    );
    let cv: [u64; 8] = span[SPAN_CV..SPAN_CV + 8]
        .try_into()
        .expect("eight chaining words");
    let mut block_words = Vec::with_capacity(16 * blocks);
    for b in 0..blocks {
        block_words.extend_from_slice(&span[SPAN_BLOCK + 16 * b..SPAN_BLOCK + 16 * (b + 1)]);
    }
    let folds = SPAN_BLOCK + 16 * blocks;
    let first_t = u128::from(span[folds]) | u128::from(span[folds + 1]) << 64;
    let last_t = u128::from(span[folds + 2]) | u128::from(span[folds + 3]) << 64;
    let last = span[folds + 4] != 0;
    let chain = WideChainInput {
        cv,
        blocks: block_words
            .chunks(16)
            .map(|c| c.try_into().expect("sixteen words"))
            .collect(),
        first_t,
        last_t,
        last,
    };
    let out = chained_compress(&chain);
    let at = folds + 5;
    span[at..at + 8].copy_from_slice(&out);
    out
}

/// The software baseline a wide chain's port call replaces: the
/// single-block loop's cost once per block plus the chaining traffic the
/// chained ABI removes — two port traversals of eight u64 words per
/// interior block.
#[must_use]
pub fn software_cycles_chain(fam: &WideFamily, blocks: usize) -> u64 {
    let per_block = software_cycles(fam);
    let chaining = 2u64 * blocks.saturating_sub(1) as u64 * 8;
    per_block * blocks as u64 + chaining
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]
    use super::*;

    fn blake2b_span(cv: [u64; 8], block: &[u64], t: u128, last: bool) -> Vec<u64> {
        let mut span = Vec::new();
        span.extend_from_slice(&cv);
        span.extend_from_slice(block);
        span.push(t as u64);
        span.push((t >> 64) as u64);
        span.push(u64::from(last) * u64::MAX);
        span.extend_from_slice(&[0u64; 8]);
        span
    }

    /// (a) The wide port call matches the family reference and writes the
    /// output words back into the span.
    #[test]
    fn port_call_matches_the_family_reference() {
        let cv = [
            0x0B0C_0D0E_0F10_1112u64,
            1,
            2,
            3,
            4,
            5,
            6,
            7,
        ];
        let block: [u64; 16] =
            std::array::from_fn(|i| 0xA000_0000_0000_0000u64 + u64::try_from(i).unwrap_or(0) * 0x0101);
        let mut span = blake2b_span(cv, &block, 128, true);
        let port_out = port_call(&WideFamily::BLAKE2B, &mut span);
        let fold_words = [
            128u64,
            0,
            u64::MAX,
        ];
        let expected =
            compress_wide_family(&WideFamily::BLAKE2B, &cv, &block, &fold_words).out;
        assert_eq!(port_out, expected);
        assert_eq!(&span[out_at(&WideFamily::BLAKE2B)..out_at(&WideFamily::BLAKE2B) + 8], &expected);
    }

    /// (c) The span layout is the contract: the lengths and offsets follow
    /// the family's fold count, and one cycle per call with the software
    /// baseline the bloat it removes.
    #[test]
    fn span_layout_and_cycles() {
        assert_eq!(span_words(&WideFamily::BLAKE2B), 35);
        assert_eq!(out_at(&WideFamily::BLAKE2B), 27);
        assert_eq!(PORT_CYCLES, 1);
        assert_eq!(
            software_cycles(&WideFamily::BLAKE2B),
            1187,
            "27 loads, 8 stores, 96 G calls of twelve ALU ops"
        );
        assert!(software_cycles(&WideFamily::BLAKE2B) > 100 * PORT_CYCLES);
    }

    /// (c) The chained wide port call matches the chained reference over a
    /// multi-block message and the span length contract holds.
    #[test]
    fn chained_port_call_matches_the_chain_reference() {
        let cv = [7u64, 6, 5, 4, 3, 2, 1, 0];
        let blocks: Vec<Vec<u64>> = (0..4u64)
            .map(|b| {
                std::array::from_fn::<u64, 16, _>(|i| {
                    0xB000u64 + b * 0x100 + u64::try_from(i).unwrap_or(0)
                })
                .to_vec()
            })
            .collect();
        let mut span = Vec::new();
        span.extend_from_slice(&cv);
        for b in &blocks {
            span.extend_from_slice(b);
        }
        span.extend_from_slice(&[128u64, 0, 512, 0, u64::MAX]);
        span.extend_from_slice(&[0u64; 8]);
        let expected = {
            let chain = WideChainInput {
                cv,
                blocks: blocks.iter().map(|b| b.clone().try_into().unwrap()).collect(),
                first_t: 128,
                last_t: 512,
                last: true,
            };
            chained_compress(&chain)
        };
        let out = port_call_chain(&mut span);
        assert_eq!(out, expected);
        assert_eq!(chain_span_words(4), span.len());
    }
}
