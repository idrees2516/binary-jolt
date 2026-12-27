//! The SHA-256 compression reference and the fixed compression netlist.
//!
//! The reference follows FIPS 180-4 and records the committed sequences the book's
//! precompile design names (`docs/book/src/future/precompiles.md`): `a_1..a_64` and
//! `e_1..e_64`, the two registers that change per round, with the other six registers
//! read as older values of the same two, the schedule words `W_16..W_63`, and the
//! output words.
//!
//! The netlist is built through the family-generic [`crate::builder`], the word
//! forms and carry-checked sums BLAKE2s builds its circuit with too. Every modular
//! sum is checked by carry relations instead of computed. A two-addend sum
//! `s = x + y mod 2^32` is checked by the linear carry vector `c_i = s_i ⊕ x_i ⊕ y_i`
//! with `c_0 = 0` and the per-bit relation `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`,
//! one AND per bit, and a `k`-addend sum reduces to two with `k − 2` carry-save
//! adders `u = x ⊕ y ⊕ z`, `v = z ⊕ (x ⊕ z)(y ⊕ z)`, each one AND per bit. The
//! trimmed form drops the ANDs for the top bit of every carry-save word (its doubled
//! `2v` carries that bit into the dropped carry-out) and the top-bit product of
//! every final check (it would constrain the dropped carry-out); the two
//! carry-save gates per round whose shifted inputs leave bit zero constant fold
//! away entirely. The resulting count, **24,552 ANDs at depth 5**, matches the
//! design's own estimate exactly.

use crate::builder::{
    constant_word, rotr_form, shift_word, shr_form, word_form, xor_words, Builder, WordForms,
};
use crate::netlist::Netlist;

/// Round constants, FIPS 180-4.
#[rustfmt::skip]
pub const K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

/// The initial chaining value of SHA-256, FIPS 180-4.
#[rustfmt::skip]
pub const IV: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

/// The committed and read words of one compression, 208 in all: 8 chaining words, 16
/// block words, 176 advice words, 8 output words.
pub const BOUNDARY_WORDS: usize = 208;

/// Boundary word index of `cv[0]`.
pub const CV: usize = 0;
/// Boundary word index of `W_0`.
pub const BLOCK: usize = 8;
/// Boundary word index of `a_1`.
pub const A: usize = 24;
/// Boundary word index of `e_1`.
pub const E: usize = 88;
/// Boundary word index of the first committed schedule word, `W_16`.
pub const W16: usize = 152;
/// Boundary word index of the first output word.
pub const OUT: usize = 200;

/// The honest sequences of one compression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// The message schedule `W_0..W_63`.
    pub w: [u32; 64],
    /// `a_1..a_64`, the `a` register after each round.
    pub a: [u32; 64],
    /// `e_1..e_64`, the `e` register after each round.
    pub e: [u32; 64],
    /// The output words `H'_0..H'_7`.
    pub out: [u32; 8],
}

/// Compress one block under a chaining value, recording the committed sequences.
#[must_use]
pub fn compress(cv: &[u32; 8], block: &[u32; 16]) -> Trace {
    let mut w = [0u32; 64];
    w[..16].copy_from_slice(block);
    for t in 16..64 {
        w[t] = sigma1(w[t - 2])
            .wrapping_add(w[t - 7])
            .wrapping_add(sigma0(w[t - 15]))
            .wrapping_add(w[t - 16]);
    }
    let (mut a, mut b, mut c, mut d) = (cv[0], cv[1], cv[2], cv[3]);
    let (mut e, mut f, mut g, mut h) = (cv[4], cv[5], cv[6], cv[7]);
    let mut a_seq = [0u32; 64];
    let mut e_seq = [0u32; 64];
    for t in 0..64 {
        let t1 = h
            .wrapping_add(big_sigma1(e))
            .wrapping_add((e & f) ^ (!e & g))
            .wrapping_add(K[t])
            .wrapping_add(w[t]);
        let t2 = big_sigma0(a).wrapping_add((a & b) ^ (a & c) ^ (b & c));
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        a_seq[t] = a;
        e_seq[t] = e;
    }
    let out = [
        cv[0].wrapping_add(a_seq[63]),
        cv[1].wrapping_add(a_seq[62]),
        cv[2].wrapping_add(a_seq[61]),
        cv[3].wrapping_add(a_seq[60]),
        cv[4].wrapping_add(e_seq[63]),
        cv[5].wrapping_add(e_seq[62]),
        cv[6].wrapping_add(e_seq[61]),
        cv[7].wrapping_add(e_seq[60]),
    ];
    Trace {
        w,
        a: a_seq,
        e: e_seq,
        out,
    }
}

/// The SHA-256 digest of a message, as eight big-endian words.
#[must_use]
pub fn digest(message: &[u8]) -> [u32; 8] {
    let mut padded: Vec<u8> = message.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    let bits = u64::try_from(message.len()).unwrap_or(0) * 8;
    padded.extend_from_slice(&bits.to_be_bytes());
    let mut cv = IV;
    for chunk in padded.as_chunks::<64>().0 {
        let mut block = [0u32; 16];
        for (j, word) in block.iter_mut().enumerate() {
            let mut bytes = [0u8; 4];
            bytes.copy_from_slice(&chunk[4 * j..4 * j + 4]);
            *word = u32::from_be_bytes(bytes);
        }
        cv = compress(&cv, &block).out;
    }
    cv
}

const fn sigma0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

const fn sigma1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

const fn big_sigma0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

const fn big_sigma1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

fn big_sigma0_form(x: &WordForms) -> WordForms {
    let (r2, r13, r22) = (rotr_form(x, 2), rotr_form(x, 13), rotr_form(x, 22));
    xor_words(&xor_words(&r2, &r13), &r22)
}

fn big_sigma1_form(x: &WordForms) -> WordForms {
    let (r6, r11, r25) = (rotr_form(x, 6), rotr_form(x, 11), rotr_form(x, 25));
    xor_words(&xor_words(&r6, &r11), &r25)
}

fn sigma0_form(x: &WordForms) -> WordForms {
    let (r7, r18, s3) = (rotr_form(x, 7), rotr_form(x, 18), shr_form(x, 3));
    xor_words(&xor_words(&r7, &r18), &s3)
}

fn sigma1_form(x: &WordForms) -> WordForms {
    let (r17, r19, s10) = (rotr_form(x, 17), rotr_form(x, 19), shr_form(x, 10));
    xor_words(&xor_words(&r17, &r19), &s10)
}

/// The readable words of one compression inside a family netlist: the
/// chaining value's and block's word forms — constants where the family
/// fixes them, boundary words where the instance supplies them — and the
/// boundary word indices of the advice sequences and the outputs.
///
/// The compression netlist's own compression is the all-boundary instance;
/// the Merkle family's first compression holds the initial chaining value
/// and the second the fixed padding block, both folded into the forms.
#[derive(Clone)]
pub(crate) struct Compression {
    /// The chaining value's word forms, `cv[0..8]`.
    pub(crate) cv: [WordForms; 8],
    /// The block's word forms, `block[0..16]`.
    pub(crate) block: [WordForms; 16],
    /// Boundary word index of `a_1`.
    pub(crate) a: usize,
    /// Boundary word index of `e_1`.
    pub(crate) e: usize,
    /// Boundary word index of `W_16`.
    pub(crate) w16: usize,
    /// Boundary word index of the first output word.
    pub(crate) out: usize,
}

impl Compression {
    /// The compression netlist's own compression: every readable word a
    /// boundary word, the advice and outputs at the record's indices.
    fn standard() -> Self {
        Self {
            cv: std::array::from_fn(|j| word_form(CV + j)),
            block: std::array::from_fn(|k| word_form(BLOCK + k)),
            a: A,
            e: E,
            w16: W16,
            out: OUT,
        }
    }

    /// The `a`-register value at round entry `s`, `s` in `-3..=64`.
    fn a_form(&self, s: i32) -> WordForms {
        match s {
            s if s >= 1 => word_form(self.a + s as usize - 1),
            0 => self.cv[0].clone(),
            -1 => self.cv[1].clone(),
            -2 => self.cv[2].clone(),
            _ => self.cv[3].clone(),
        }
    }

    /// The `e`-register value at round entry `s`, `s` in `-3..=64`.
    fn e_form(&self, s: i32) -> WordForms {
        match s {
            s if s >= 1 => word_form(self.e + s as usize - 1),
            0 => self.cv[4].clone(),
            -1 => self.cv[5].clone(),
            -2 => self.cv[6].clone(),
            _ => self.cv[7].clone(),
        }
    }

    /// The schedule word `W_k`.
    fn w_form(&self, k: usize) -> WordForms {
        if k < 16 {
            self.block[k].clone()
        } else {
            word_form(self.w16 + k - 16)
        }
    }

    /// The output word `H'_j`.
    fn out_form(&self, j: usize) -> WordForms {
        word_form(self.out + j)
    }
}

/// Build the fixed SHA-256 compression netlist.
///
/// The record's 176 advice words are `a_1..a_64` at words 24..88, `e_1..e_64` at
/// words 88..152 and `W_16..W_63` at words 152..200; the chaining value and block
/// occupy words 0..24 and the outputs words 200..208. The netlist checks all 64
/// rounds side by side at depth 5 with 24,552 ANDs, the design's own trimmed
/// count.
#[must_use]
pub fn netlist() -> Netlist {
    let comp = Compression::standard();
    let mut builder = Builder::new();
    for s in 1..=64 {
        round_gates(&mut builder, s, &comp);
    }
    for k in 16..64 {
        schedule_gates(&mut builder, k, &comp);
    }
    feedforward_gates(&mut builder, &comp);
    crate::builder::finish(BOUNDARY_WORDS, builder)
}

/// The gates of round `s`, one-based: `Ch`, `Maj`, the `T` reduction, and the two
/// sum checks. The registers entering round `s` are `a_{s-1}` and `e_{s-1}`, with
/// the other six read as older values of the same two sequences.
pub(crate) fn round_gates(builder: &mut Builder, s: usize, comp: &Compression) {
    let round = i32::try_from(s).unwrap_or(1);
    let e_now = comp.e_form(round - 1);
    let e_prev = comp.e_form(round - 2);
    let e_prev2 = comp.e_form(round - 3);
    let e_prev3 = comp.e_form(round - 4);
    let a_now = comp.a_form(round - 1);
    let a_prev = comp.a_form(round - 2);
    let a_prev2 = comp.a_form(round - 3);
    let a_prev3 = comp.a_form(round - 4);
    let k_word = constant_word(K[s - 1]);
    let w_now = comp.w_form(s - 1);
    let bits: Vec<usize> = (0..crate::builder::WORD).collect();

    // Ch(e, f, g) = e·(f ⊕ g) ⊕ g, one AND per bit.
    let ch = {
        let a = e_now.clone();
        let b = xor_words(&e_prev, &e_prev2);
        builder.add_gate(&a, &b, &e_prev2, &bits)
    };

    // Maj(a, b, c) = (a ⊕ c)(b ⊕ c) ⊕ c, one AND per bit.
    let maj = {
        let a = xor_words(&a_now, &a_prev2);
        let b = xor_words(&a_prev, &a_prev2);
        builder.add_gate(&a, &b, &a_prev2, &bits)
    };

    // T = h + Σ1(e) + Ch(e, f, g) + K_{s-1} + W_{s-1}, with the registers entering
    // round s, folded into two words.
    let sigma1 = big_sigma1_form(&e_now);
    let (u1, v1) = builder.csa(&e_prev3, &sigma1, &w_now);
    let (u2, v2) = builder.csa(&ch, &k_word, &u1);
    let (u3, v3) = builder.csa(&shift_word(&v1), &u2, &shift_word(&v2));

    // e_s = a_{s-3} + T, three addends: one more carry-save adder and the final check.
    let (u4, v4) = builder.csa(&a_prev3, &u3, &shift_word(&v3));
    let e_result = word_form(comp.e + s - 1);
    builder.add_check(&e_result, &u4, &shift_word(&v4));

    // a_s = T + Σ0(a_s) + Maj(a_s, a_{s-1}, a_{s-2}), four addends.
    let sigma0 = big_sigma0_form(&a_now);
    let (u5, v5) = builder.csa(&sigma0, &maj, &u3);
    let (u6, v6) = builder.csa(&shift_word(&v3), &u5, &shift_word(&v5));
    let a_result = word_form(comp.a + s - 1);
    builder.add_check(&a_result, &u6, &shift_word(&v6));
}

/// The schedule check `W_k = σ1(W_{k-2}) + W_{k-7} + σ0(W_{k-15}) + W_{k-16}`.
pub(crate) fn schedule_gates(builder: &mut Builder, k: usize, comp: &Compression) {
    let sigma1 = sigma1_form(&comp.w_form(k - 2));
    let w7 = comp.w_form(k - 7);
    let sigma0 = sigma0_form(&comp.w_form(k - 15));
    let w16 = comp.w_form(k - 16);
    let (u1, v1) = builder.csa(&sigma1, &w7, &sigma0);
    let (u2, v2) = builder.csa(&u1, &shift_word(&v1), &w16);
    let result = comp.w_form(k);
    builder.add_check(&result, &u2, &shift_word(&v2));
}

/// The feedforward checks `H'_j = cv[j] + final register j`.
pub(crate) fn feedforward_gates(builder: &mut Builder, comp: &Compression) {
    let finals = [
        comp.a_form(64),
        comp.a_form(63),
        comp.a_form(62),
        comp.a_form(61),
        comp.e_form(64),
        comp.e_form(63),
        comp.e_form(62),
        comp.e_form(61),
    ];
    for (j, final_reg) in finals.iter().enumerate() {
        let cv_word = comp.cv[j].clone();
        let result = comp.out_form(j);
        builder.add_check(&result, &cv_word, final_reg);
    }
}

/// Words one carry-hint compression commits and reads: the record's 208 plus
/// 544 carry-hint words, 752 in all.
pub const HINT_BOUNDARY_WORDS: usize = BOUNDARY_WORDS + HINT_WORDS;

/// Carry-hint words one compression commits: the record's sums plus the depth-1
/// hints, 544 words.
pub const HINT_WORDS: usize = ROUNDS_HINTS + SCHEDULE_HINTS;

/// Boundary word index of the first carry-hint word, after the outputs.
pub const HINTS: usize = OUT + 8;

/// Round hint words: seven per round, `t1` through `t4`, `Ch`, `Maj` and the
/// `a`-chain partial sum.
pub const ROUND_HINTS: usize = 7;

/// Rounds whose hints are committed.
pub const ROUNDS_HINTS: usize = 64 * ROUND_HINTS;

/// Schedule hint words: two per schedule word, the two partial sums.
pub const SCHEDULE_HINTS: usize = 48 * 2;

/// The hinted sequences of one compression: the record's sequences plus the
/// carry-hint words the depth-1 netlist commits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintedTrace {
    /// The record's honest sequences.
    pub trace: Trace,
    /// The round hints `[t1, t2, t3, t4, ch, maj, p1]` of rounds `1..=64`.
    pub round_hints: [[u32; ROUND_HINTS]; 64],
    /// The schedule hints `[q1, q2]` of schedule words `16..64`.
    pub schedule_hints: [[u32; 2]; 48],
}

/// Compress one block under a chaining value, recording the record's sequences
/// and the carry-hint words of the depth-1 netlist.
///
/// The hints split every multi-addend sum into two-addend checks: the round's
/// `T` reduction becomes `t1 = h + Σ1(e)`, `t2 = t1 + Ch`, `t3 = t2 + K`,
/// `t4 = t3 + W`, the two committed registers close with `e = a_{-3} + t4`
/// and `a = p1 + Maj` under `p1 = t4 + Σ0(a)`, and every schedule word
/// `W_k = σ1(W_{k-2}) + W_{k-7} + σ0(W_{k-15}) + W_{k-16}` becomes
/// `q1 = σ1 + W_{k-7}`, `q2 = q1 + σ0`, `W_k = q2 + W_{k-16}`.
#[must_use]
pub fn compress_with_hints(cv: &[u32; 8], block: &[u32; 16]) -> HintedTrace {
    let mut w = [0u32; 64];
    w[..16].copy_from_slice(block);
    let mut schedule_hints = [[0u32; 2]; 48];
    for t in 16..64 {
        let sigma1 = sigma1(w[t - 2]);
        let q1 = sigma1.wrapping_add(w[t - 7]);
        let q2 = q1.wrapping_add(sigma0(w[t - 15]));
        w[t] = q2.wrapping_add(w[t - 16]);
        schedule_hints[t - 16] = [q1, q2];
    }
    let (mut a, mut b, mut c, mut d) = (cv[0], cv[1], cv[2], cv[3]);
    let (mut e, mut f, mut g, mut h) = (cv[4], cv[5], cv[6], cv[7]);
    let mut a_seq = [0u32; 64];
    let mut e_seq = [0u32; 64];
    let mut round_hints = [[0u32; ROUND_HINTS]; 64];
    for t in 0..64 {
        let ch = (e & f) ^ (!e & g);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t1 = h
            .wrapping_add(big_sigma1(e))
            .wrapping_add(ch)
            .wrapping_add(K[t])
            .wrapping_add(w[t]);
        let t2 = big_sigma0(a).wrapping_add(maj);
        // The T reduction's partial sums, in the order the netlist checks them.
        let p1 = h.wrapping_add(big_sigma1(e));
        let p2 = p1.wrapping_add(ch);
        let p3 = p2.wrapping_add(K[t]);
        let p4 = p3.wrapping_add(w[t]);
        let p5 = t1.wrapping_add(big_sigma0(a));
        round_hints[t] = [p1, p2, p3, p4, ch, maj, p5];
        debug_assert_eq!(p4, t1, "the partial sums recombine to the round's T");
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        a_seq[t] = a;
        e_seq[t] = e;
    }
    let out = [
        cv[0].wrapping_add(a_seq[63]),
        cv[1].wrapping_add(a_seq[62]),
        cv[2].wrapping_add(a_seq[61]),
        cv[3].wrapping_add(a_seq[60]),
        cv[4].wrapping_add(e_seq[63]),
        cv[5].wrapping_add(e_seq[62]),
        cv[6].wrapping_add(e_seq[61]),
        cv[7].wrapping_add(e_seq[60]),
    ];
    let trace = Trace {
        w,
        a: a_seq,
        e: e_seq,
        out,
    };
    HintedTrace {
        trace,
        round_hints,
        schedule_hints,
    }
}

/// Build the fixed SHA-256 carry-hint netlist, the depth-1 variant.
///
/// The record's advice is unchanged — `a_1..a_64`, `e_1..e_64`, `W_16..W_63`
/// at words 24..200 — and the boundary appends 544 carry-hint words after the
/// outputs: seven per round and two per schedule word, in the order
/// [`compress_with_hints`] records them. Every checked sum is then a
/// two-addend check between boundary words, the `Ch` and `Maj` hint words
/// carry their own AND checks, and no gate reads a wire: **the circuit has
/// depth 1 with 22,696 ANDs**, the XOR and rotation relations riding the
/// layer's linear gates — the lincheck — as before.
#[must_use]
pub fn netlist_carry_hint() -> Netlist {
    let comp = Compression::standard();
    let mut builder = Builder::new();
    for s in 1..=64 {
        round_hint_gates(&mut builder, s, &comp);
    }
    for k in 16..64 {
        schedule_hint_gates(&mut builder, k, &comp);
    }
    feedforward_gates(&mut builder, &comp);
    crate::builder::finish(HINT_BOUNDARY_WORDS, builder)
}

/// The hint word forms of round `s`, one-based: `t1`, `t2`, `t3`, `t4`, `Ch`,
/// `Maj` and `p1`, seven words at `HINTS + (s - 1) * 7`.
fn round_hint_words(s: usize) -> [WordForms; ROUND_HINTS] {
    std::array::from_fn(|j| word_form(HINTS + (s - 1) * ROUND_HINTS + j))
}

/// The hint word forms of schedule word `k`: `q1` and `q2`, at
/// `HINTS + 448 + (k - 16) * 2`.
fn schedule_hint_words(k: usize) -> [WordForms; 2] {
    std::array::from_fn(|j| word_form(HINTS + ROUNDS_HINTS + (k - 16) * 2 + j))
}

/// The carry-hint gates of round `s`, one-based: every partial sum is a
/// boundary word checked by a two-addend relation, and the `Ch` and `Maj`
/// hint words carry their own depth-1 AND checks.
fn round_hint_gates(builder: &mut Builder, s: usize, comp: &Compression) {
    let round = i32::try_from(s).unwrap_or(1);
    let e_now = comp.e_form(round - 1);
    let e_prev = comp.e_form(round - 2);
    let e_prev2 = comp.e_form(round - 3);
    let e_prev3 = comp.e_form(round - 4);
    let a_now = comp.a_form(round - 1);
    let a_prev = comp.a_form(round - 2);
    let a_prev2 = comp.a_form(round - 3);
    let a_prev3 = comp.a_form(round - 4);
    let k_word = constant_word(K[s - 1]);
    let w_now = comp.w_form(s - 1);
    let [t1, t2, t3, t4, ch, maj, p1] = round_hint_words(s);

    // Ch(e, f, g) = e·(f ⊕ g) ⊕ g: the hint word carries the AND check.
    builder.add_and_check(&ch, &e_now, &xor_words(&e_prev, &e_prev2), &e_prev2);
    // Maj(a, b, c) = (a ⊕ c)(b ⊕ c) ⊕ c: the same shape.
    builder.add_and_check(
        &maj,
        &xor_words(&a_now, &a_prev2),
        &xor_words(&a_prev, &a_prev2),
        &a_prev2,
    );

    // The T reduction as four two-addend partial sums.
    let sigma1 = big_sigma1_form(&e_now);
    builder.add_check(&t1, &e_prev3, &sigma1);
    builder.add_check(&t2, &t1, &ch);
    builder.add_check(&t3, &t2, &k_word);
    builder.add_check(&t4, &t3, &w_now);

    // The register updates: e_s = a_{s-3} + t4 and a_s = p1 + Maj under
    // p1 = t4 + Σ0(a).
    let e_result = word_form(comp.e + s - 1);
    builder.add_check(&e_result, &a_prev3, &t4);
    let sigma0 = big_sigma0_form(&a_now);
    builder.add_check(&p1, &t4, &sigma0);
    let a_result = word_form(comp.a + s - 1);
    builder.add_check(&a_result, &p1, &maj);
}

/// The carry-hint gates of schedule word `k`: two partial sums and the
/// committed word's own two-addend check.
fn schedule_hint_gates(builder: &mut Builder, k: usize, comp: &Compression) {
    let sigma1 = sigma1_form(&comp.w_form(k - 2));
    let w7 = comp.w_form(k - 7);
    let sigma0 = sigma0_form(&comp.w_form(k - 15));
    let w16 = comp.w_form(k - 16);
    let [q1, q2] = schedule_hint_words(k);
    builder.add_check(&q1, &sigma1, &w7);
    builder.add_check(&q2, &q1, &sigma0);
    let result = comp.w_form(k);
    builder.add_check(&result, &q2, &w16);
}
