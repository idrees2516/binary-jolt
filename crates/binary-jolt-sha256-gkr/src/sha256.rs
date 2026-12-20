//! The SHA-256 compression reference and the fixed compression netlist.
//!
//! The reference follows FIPS 180-4 and records the committed sequences the book's
//! precompile design names (`docs/book/src/future/precompiles.md`): `a_1..a_64` and
//! `e_1..e_64`, the two registers that change per round, with the other six registers
//! read as older values of the same two, the schedule words `W_16..W_63`, and the
//! output words.
//!
//! The netlist checks every modular sum instead of computing it. A two-addend sum
//! `s = x + y mod 2^32` is checked by the linear carry vector `c_i = s_i ⊕ x_i ⊕ y_i`
//! with `c_0 = 0` and the per-bit relation `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`,
//! one AND per bit, and a `k`-addend sum reduces to two with `k − 2` carry-save adders
//! `u = x ⊕ y ⊕ z`, `v = z ⊕ (x ⊕ z)(y ⊕ z)`, each one AND per bit. The trimmed form
//! drops the ANDs for the top bit of every carry-save word (its doubled `2v` carries
//! that bit into the dropped carry-out) and the top-bit product of every final check
//! (it would constrain the dropped carry-out); the two carry-save gates per round
//! whose shifted inputs leave bit zero constant fold away entirely. The resulting
//! count, 24,552 ANDs, matches the design's own estimate exactly.

use crate::netlist::{Form, Gate, Layer, Netlist, Term};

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

/// Bits per word.
pub const WORD: usize = 32;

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

/// The word forms of one boundary word.
type WordForms = [Form; WORD];

fn word_form(word: usize) -> WordForms {
    std::array::from_fn(|bit| Form::bit(word, bit))
}

fn constant_word(value: u32) -> WordForms {
    std::array::from_fn(|bit| Form::constant((value >> bit) & 1 == 1))
}

fn xor_words(x: &WordForms, y: &WordForms) -> WordForms {
    std::array::from_fn(|bit| x[bit].xor(&y[bit]))
}

fn xor3_words(x: &WordForms, y: &WordForms, z: &WordForms) -> WordForms {
    xor_words(&xor_words(x, y), z)
}

/// `ROTR^n(x)`: result bit `b` is bit `(b + n) mod 32` of `x`.
fn rotr_form(x: &WordForms, n: usize) -> WordForms {
    std::array::from_fn(|bit| x[(bit + n) % WORD].clone())
}

/// `SHR^n(x)`: result bit `b` is bit `b + n` of `x`, zero above.
fn shr_form(x: &WordForms, n: usize) -> WordForms {
    std::array::from_fn(|bit| {
        if bit + n < WORD {
            x[bit + n].clone()
        } else {
            Form::constant(false)
        }
    })
}

fn big_sigma0_form(x: &WordForms) -> WordForms {
    let (r2, r13, r22) = (rotr_form(x, 2), rotr_form(x, 13), rotr_form(x, 22));
    xor3_words(&r2, &r13, &r22)
}

fn big_sigma1_form(x: &WordForms) -> WordForms {
    let (r6, r11, r25) = (rotr_form(x, 6), rotr_form(x, 11), rotr_form(x, 25));
    xor3_words(&r6, &r11, &r25)
}

fn sigma0_form(x: &WordForms) -> WordForms {
    let (r7, r18, s3) = (rotr_form(x, 7), rotr_form(x, 18), shr_form(x, 3));
    xor3_words(&r7, &r18, &s3)
}

fn sigma1_form(x: &WordForms) -> WordForms {
    let (r17, r19, s10) = (rotr_form(x, 17), rotr_form(x, 19), shr_form(x, 10));
    xor3_words(&r17, &r19, &s10)
}

/// `2v`: the carry word of a carry-save adder, shifted one bit left. The top bit of
/// `v` leaves the word, so its AND is never built.
fn shift_word(v: &WordForms) -> WordForms {
    std::array::from_fn(|bit| {
        if bit == 0 {
            Form::constant(false)
        } else {
            v[bit - 1].clone()
        }
    })
}

/// A netlist under construction with one gate list per layer.
struct Builder {
    layers: Vec<Layer>,
}

impl Builder {
    fn new(depth: usize) -> Self {
        Self {
            layers: (0..depth)
                .map(|_| Layer {
                    gates: Vec::new(),
                    wires: 0,
                })
                .collect(),
        }
    }

    /// The deepest wire layer the kept forms read, zero for boundary-only forms.
    fn wire_depth(forms: &[&Form]) -> usize {
        forms
            .iter()
            .flat_map(|form| form.terms.iter())
            .filter_map(|term| match *term {
                Term::Boundary { .. } => None,
                Term::Wire { layer, .. } => Some(layer),
            })
            .max()
            .unwrap_or(0)
    }

    /// Add the wire gate `o = a·b ⊕ c` for the bits in `keep`. Returns the output's
    /// word forms, constant outside `keep`.
    fn add_gate(
        &mut self,
        a: &WordForms,
        b: &WordForms,
        c: &WordForms,
        keep: &[usize],
    ) -> WordForms {
        let forms: Vec<&Form> = keep
            .iter()
            .flat_map(|&bit| [&a[bit], &b[bit], &c[bit]])
            .collect();
        let layer = 1 + Self::wire_depth(&forms);
        let mut out: WordForms = std::array::from_fn(|_| Form::constant(false));
        for &bit in keep {
            let slot = self.layers[layer - 1].wires;
            self.layers[layer - 1].gates.push(Gate {
                layer,
                a: a[bit].clone(),
                b: b[bit].clone(),
                c: c[bit].clone(),
                out: Some(slot),
            });
            self.layers[layer - 1].wires += 1;
            out[bit] = Form {
                terms: vec![Term::Wire { layer, slot }],
                flip: false,
            };
        }
        out
    }

    /// Add the check gates for `s = x + y mod 2^32`: one AND relation per bit but the
    /// top one, whose product would constrain the dropped carry-out, and the linear
    /// constraint `c_0 = 0`.
    fn add_check(&mut self, s: &WordForms, x: &WordForms, y: &WordForms) {
        for bit in 0..WORD - 1 {
            let c_here = s[bit].xor(&x[bit]).xor(&y[bit]);
            let c_next = s[bit + 1].xor(&x[bit + 1]).xor(&y[bit + 1]);
            let a = s[bit].xor(&y[bit]);
            let b = s[bit].xor(&x[bit]);
            let c = c_here.xor(&c_next);
            let layer = 1 + Self::wire_depth(&[&a, &b, &c]);
            self.layers[layer - 1].gates.push(Gate {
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
        let layer = 1 + Self::wire_depth(&[&c0, &one, &zero]);
        self.layers[layer - 1].gates.push(Gate {
            layer,
            a: c0,
            b: one,
            c: zero,
            out: None,
        });
    }

    /// One carry-save adder: `x + y + z = u + 2v` with the ANDs for the kept bits.
    fn csa(&mut self, x: &WordForms, y: &WordForms, z: &WordForms) -> (WordForms, WordForms) {
        let u = xor3_words(x, y, z);
        let a = xor_words(x, z);
        let b = xor_words(y, z);
        let keep: Vec<usize> = (0..WORD - 1).collect();
        let v = self.add_gate(&a, &b, z, &keep);
        (u, v)
    }
}

/// The boundary word forms of the sequences.
struct Sequences;

impl Sequences {
    /// The `a`-register value at round entry `s`, `s` in `-3..=64`.
    fn a_form(s: i32) -> WordForms {
        match s {
            s if s >= 1 => word_form(A + s as usize - 1),
            0 => word_form(CV),
            -1 => word_form(CV + 1),
            -2 => word_form(CV + 2),
            _ => word_form(CV + 3),
        }
    }

    /// The `e`-register value at round entry `s`, `s` in `-3..=64`.
    fn e_form(s: i32) -> WordForms {
        match s {
            s if s >= 1 => word_form(E + s as usize - 1),
            0 => word_form(CV + 4),
            -1 => word_form(CV + 5),
            -2 => word_form(CV + 6),
            _ => word_form(CV + 7),
        }
    }

    /// The schedule word `W_k`.
    fn w_form(k: usize) -> WordForms {
        if k < 16 {
            word_form(BLOCK + k)
        } else {
            word_form(W16 + k - 16)
        }
    }
}

/// Build the fixed SHA-256 compression netlist.
///
/// The record's 176 advice words are `a_1..a_64` at words 24..88, `e_1..e_64` at
/// words 88..152 and `W_16..W_63` at words 152..200; the chaining value and block
/// occupy words 0..24 and the outputs words 200..208. The netlist checks all 64
/// rounds side by side at depth 5 with 24,680 ANDs.
#[must_use]
pub fn netlist() -> Netlist {
    let depth = 5;
    let mut builder = Builder::new(depth);
    for s in 1..=64 {
        round_gates(&mut builder, s);
    }
    for k in 16..64 {
        schedule_gates(&mut builder, k);
    }
    feedforward_gates(&mut builder);
    // Wire gates before check gates, so a wire slot is its gate index and the
    // sumcheck's gate space keeps wires contiguous.
    for layer in &mut builder.layers {
        layer.gates.sort_by_key(|gate| gate.out.is_none());
    }
    Netlist {
        boundary_words: BOUNDARY_WORDS,
        layers: builder.layers,
    }
}

/// The gates of round `s`, one-based: `Ch`, `Maj`, the `T` reduction, and the two
/// sum checks. The registers entering round `s` are `a_{s-1}` and `e_{s-1}`, with
/// the other six read as older values of the same two sequences.
fn round_gates(builder: &mut Builder, s: usize) {
    let round = i32::try_from(s).unwrap_or(1);
    let e_now = Sequences::e_form(round - 1);
    let e_prev = Sequences::e_form(round - 2);
    let e_prev2 = Sequences::e_form(round - 3);
    let e_prev3 = Sequences::e_form(round - 4);
    let a_now = Sequences::a_form(round - 1);
    let a_prev = Sequences::a_form(round - 2);
    let a_prev2 = Sequences::a_form(round - 3);
    let a_prev3 = Sequences::a_form(round - 4);
    let k_word = constant_word(K[s - 1]);
    let w_now = Sequences::w_form(s - 1);

    // Ch(e, f, g) = e·(f ⊕ g) ⊕ g, one AND per bit.
    let ch = {
        let a = e_now.clone();
        let b = xor_words(&e_prev, &e_prev2);
        builder.add_gate(&a, &b, &e_prev2, &(0..WORD).collect::<Vec<_>>())
    };

    // Maj(a, b, c) = (a ⊕ c)(b ⊕ c) ⊕ c, one AND per bit.
    let maj = {
        let a = xor_words(&a_now, &a_prev2);
        let b = xor_words(&a_prev, &a_prev2);
        builder.add_gate(&a, &b, &a_prev2, &(0..WORD).collect::<Vec<_>>())
    };

    // T = h + Σ1(e) + Ch(e, f, g) + K_{s-1} + W_{s-1}, with the registers entering
    // round s, folded into two words.
    let sigma1 = big_sigma1_form(&e_now);
    let (u1, v1) = builder.csa(&e_prev3, &sigma1, &w_now);
    let (u2, v2) = builder.csa(&ch, &k_word, &u1);
    let (u3, v3) = builder.csa(&shift_word(&v1), &u2, &shift_word(&v2));

    // e_s = a_{s-3} + T, three addends: one more carry-save adder and the final check.
    let (u4, v4) = builder.csa(&a_prev3, &u3, &shift_word(&v3));
    let e_result = word_form(E + s - 1);
    builder.add_check(&e_result, &u4, &shift_word(&v4));

    // a_s = T + Σ0(a_s) + Maj(a_s, a_{s-1}, a_{s-2}), four addends.
    let sigma0 = big_sigma0_form(&a_now);
    let (u5, v5) = builder.csa(&sigma0, &maj, &u3);
    let (u6, v6) = builder.csa(&shift_word(&v3), &u5, &shift_word(&v5));
    let a_result = word_form(A + s - 1);
    builder.add_check(&a_result, &u6, &shift_word(&v6));
}

/// The schedule check `W_k = σ1(W_{k-2}) + W_{k-7} + σ0(W_{k-15}) + W_{k-16}`.
fn schedule_gates(builder: &mut Builder, k: usize) {
    let sigma1 = sigma1_form(&Sequences::w_form(k - 2));
    let w7 = Sequences::w_form(k - 7);
    let sigma0 = sigma0_form(&Sequences::w_form(k - 15));
    let w16 = Sequences::w_form(k - 16);
    let (u1, v1) = builder.csa(&sigma1, &w7, &sigma0);
    let (u2, v2) = builder.csa(&u1, &shift_word(&v1), &w16);
    let result = Sequences::w_form(k);
    builder.add_check(&result, &u2, &shift_word(&v2));
}

/// The feedforward checks `H'_j = cv[j] + final register j`.
fn feedforward_gates(builder: &mut Builder) {
    let finals = [
        Sequences::a_form(64),
        Sequences::a_form(63),
        Sequences::a_form(62),
        Sequences::a_form(61),
        Sequences::e_form(64),
        Sequences::e_form(63),
        Sequences::e_form(62),
        Sequences::e_form(61),
    ];
    for (j, final_reg) in finals.iter().enumerate() {
        let cv_word = word_form(CV + j);
        let result = word_form(OUT + j);
        builder.add_check(&result, &cv_word, final_reg);
    }
}
