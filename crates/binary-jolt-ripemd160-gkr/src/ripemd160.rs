//! The RIPEMD-160 compression reference and the fixed compression netlist.
//!
//! The reference follows the RIPEMD-160 standard: two parallel lines of eighty
//! steps over the five-word state, the left line's rounds running `f1..f5` in order
//! and the right line's in reverse, each step computing
//! `T = ROTL^s(A + f(B, C, D) + X[r] + K) mod 2^32` and shifting the registers,
//! `C` taking `ROTL^10(B)`. The finalization adds the chaining value, the left
//! line's registers and the right line's reversed.
//!
//! The record commits the step sums `T` of both lines — 160 words, 5,120 bits —
//! with the chaining value, the block and the outputs. Every register at every step
//! entry is a composition of `ROTL^10`s of older sums and the chaining value, so
//! every sum reads only committed words and constants through affine forms and the
//! netlist checks all 160 steps side by side, at depth 3. The step functions cost
//! one AND per bit (`f1` and the XOR-linear parts are free in the circuit) and each
//! four-addend step sum two carry-save adders and a final two-addend check, the
//! same checked-sum machinery the SHA-256 netlist uses. The finalization is a
//! three-addend sum per output word, one carry-save adder and one check.

use binary_jolt_precompile_gkr::netlist::{Form, Gate, Layer, Netlist, Term};

/// Bits per word.
pub const WORD: usize = 32;

/// The initial chaining value of RIPEMD-160.
#[rustfmt::skip]
pub const IV: [u32; 5] = [
    0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0,
];

/// The line constants, one per round group of sixteen steps.
#[rustfmt::skip]
pub const K_LEFT: [u32; 5] = [
    0x0000_0000, 0x5a82_7999, 0x6ed9_eba1, 0x8f1b_bcdc, 0xa953_fd4e,
];

/// The right line's constants, the left's in reverse order with different values.
#[rustfmt::skip]
pub const K_RIGHT: [u32; 5] = [
    0x50a2_8be6, 0x5c4d_d124, 0x6d70_3ef3, 0x7a6d_76e9, 0x0000_0000,
];

/// The left line's message word selection per step.
#[rustfmt::skip]
pub const RHO_LEFT: [usize; 80] = [
     0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15,
     7,  4, 13,  1, 10,  6, 15,  3, 12,  0,  9,  5,  2, 14, 11,  8,
     3, 10, 14,  4,  9, 15,  8,  1,  2,  7,  0,  6, 13, 11,  5, 12,
     1,  9, 11, 10,  0,  8, 12,  4, 13,  3,  7, 15, 14,  5,  6,  2,
     4,  0,  5,  9,  7, 12,  2, 10, 14,  1,  3,  8, 11,  6, 15, 13,
];

/// The right line's message word selection per step.
#[rustfmt::skip]
pub const RHO_RIGHT: [usize; 80] = [
     5, 14,  7,  0,  9,  2, 11,  4, 13,  6, 15,  8,  1, 10,  3, 12,
     6, 11,  3,  7,  0, 13,  5, 10, 14, 15,  8, 12,  4,  9,  1,  2,
    15,  5,  1,  3,  7, 14,  6,  9, 11,  8, 12,  2, 10,  0,  4, 13,
     8,  6,  4,  1,  3, 11, 15,  0,  5, 12,  2, 13,  9,  7, 10, 14,
    12, 15, 10,  4,  1,  5,  8,  7,  6,  2, 13, 14,  0,  3,  9, 11,
];

/// The left line's rotation per step.
#[rustfmt::skip]
pub const S_LEFT: [u32; 80] = [
    11, 14, 15, 12,  5,  8,  7,  9, 11, 13, 14, 15,  6,  7,  9,  8,
     7,  6,  8, 13, 11,  9,  7, 15,  7, 12, 15,  9, 11,  7, 13, 12,
    11, 13,  6,  7, 14,  9, 13, 15, 14,  8, 13,  6,  5, 12,  7,  5,
    11, 12, 14, 15, 14, 15,  9,  8,  9, 14,  5,  6,  8,  6,  5, 12,
     9, 15,  5, 11,  6,  8, 13, 12,  5, 12, 13, 14, 11,  8,  5,  6,
];

/// The right line's rotation per step.
#[rustfmt::skip]
pub const S_RIGHT: [u32; 80] = [
     8,  9,  9, 11, 13, 15, 15,  5,  7,  7,  8, 11, 14, 14, 12,  6,
     9, 13, 15,  7, 12,  8,  9, 11,  7,  7, 12,  7,  6, 15, 13, 11,
     9,  7, 15, 11,  8,  6,  6, 14, 12, 13,  5, 14, 13, 13,  7,  5,
    15,  5,  8, 11, 14, 14,  6, 14,  6,  9, 12,  9, 12,  5, 15,  8,
     8,  5, 12,  9, 12,  5, 14,  6,  8, 13,  6,  5, 15, 13, 11, 11,
];

/// The committed and read words of one compression, 346 in all: 5 chaining words,
/// 16 block words, the two lines' 160 pre-rotation sums, the two lines' 160 step
/// results, 5 output words.
pub const BOUNDARY_WORDS: usize = 346;

/// Boundary word index of `h0`.
pub const CV: usize = 0;
/// Boundary word index of `X0`.
pub const BLOCK: usize = 5;
/// Boundary word index of the left line's first pre-rotation sum.
pub const W_LEFT: usize = 21;
/// Boundary word index of the right line's first pre-rotation sum.
pub const W_RIGHT: usize = 101;
/// Boundary word index of the left line's first step result.
pub const T_LEFT: usize = 181;
/// Boundary word index of the right line's first step result.
pub const T_RIGHT: usize = 261;
/// Boundary word index of the first output word.
pub const OUT: usize = 341;

/// The honest step sums and outputs of one compression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// The left line's pre-rotation sums `W_0..W_79`.
    pub w_left: [u32; 80],
    /// The right line's pre-rotation sums.
    pub w_right: [u32; 80],
    /// The left line's step results `T_0..T_79`.
    pub t_left: [u32; 80],
    /// The right line's step results.
    pub t_right: [u32; 80],
    /// The output words `h'_0..h'_4`.
    pub out: [u32; 5],
}

/// The step function of step `j` on one line, over the five registers:
/// `T = ROTL^s(A + f(B,C,D) + X + K) + E`, then the registers shift,
/// `(A,B,C,D,E) := (E, T, B, ROTL^10(C), D)`.
#[inline]
fn step(
    x: [u32; 5],
    j: usize,
    left: bool,
    rho: &[usize; 80],
    s: &[u32; 80],
    k: &[u32; 5],
    block: &[u32; 16],
) -> (u32, [u32; 5]) {
    // The left line runs f1..f5 over its round groups, the right line reversed:
    // right step `j` uses the function of left step `79 - j`.
    let f = f_j(x[1], x[2], x[3], if left { j } else { 79 - j });
    let w = x[0]
        .wrapping_add(f)
        .wrapping_add(block[rho[j]])
        .wrapping_add(k[j / 16]);
    let t = w.rotate_left(s[j]).wrapping_add(x[4]);
    (w, [x[4], t, x[1], x[2].rotate_left(10), x[3]])
}

/// The step function of one line over one round group's index.
#[inline]
fn f_j(x: u32, y: u32, z: u32, j: usize) -> u32 {
    match j / 16 {
        0 => x ^ y ^ z,
        1 => (x & y) | (!x & z),
        2 => (x | !y) ^ z,
        3 => (x & z) | (y & !z),
        _ => x ^ (y | !z),
    }
}

/// Compress one block under a chaining value, recording the committed sums.
#[must_use]
pub fn compress(cv: &[u32; 5], block: &[u32; 16]) -> Trace {
    let mut left = *cv;
    let mut right = *cv;
    let mut w_left = [0u32; 80];
    let mut w_right = [0u32; 80];
    let mut t_left = [0u32; 80];
    let mut t_right = [0u32; 80];
    for j in 0..80 {
        let (wl, next_left) = step(left, j, true, &RHO_LEFT, &S_LEFT, &K_LEFT, block);
        w_left[j] = wl;
        t_left[j] = next_left[1];
        left = next_left;
        let (wr, next_right) = step(right, j, false, &RHO_RIGHT, &S_RIGHT, &K_RIGHT, block);
        w_right[j] = wr;
        t_right[j] = next_right[1];
        right = next_right;
    }
    // The finalization: each output word adds the next chaining word, the left
    // line's register two ahead and the right line's three ahead (all mod 5).
    let out = [
        cv[1].wrapping_add(left[2]).wrapping_add(right[3]),
        cv[2].wrapping_add(left[3]).wrapping_add(right[4]),
        cv[3].wrapping_add(left[4]).wrapping_add(right[0]),
        cv[4].wrapping_add(left[0]).wrapping_add(right[1]),
        cv[0].wrapping_add(left[1]).wrapping_add(right[2]),
    ];
    Trace {
        w_left,
        w_right,
        t_left,
        t_right,
        out,
    }
}

/// The RIPEMD-160 digest of a message, as five little-endian words.
#[must_use]
pub fn digest(message: &[u8]) -> [u32; 5] {
    let mut padded: Vec<u8> = message.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    let bits = u64::try_from(message.len()).unwrap_or(0) * 8;
    padded.extend_from_slice(&bits.to_le_bytes());
    let mut cv = IV;
    for chunk in padded.as_chunks::<64>().0 {
        let mut block = [0u32; 16];
        for (j, word) in block.iter_mut().enumerate() {
            let mut bytes = [0u8; 4];
            bytes.copy_from_slice(&chunk[4 * j..4 * j + 4]);
            *word = u32::from_le_bytes(bytes);
        }
        cv = compress(&cv, &block).out;
    }
    cv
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

fn not_words(x: &WordForms) -> WordForms {
    std::array::from_fn(|bit| x[bit].xor(&Form::constant(true)))
}

/// `ROTL^n(x)`: result bit `b` is bit `(b + 32 - n) mod 32` of `x`.
fn rotl_form(x: &WordForms, n: usize) -> WordForms {
    std::array::from_fn(|bit| x[(bit + WORD - n % WORD) % WORD].clone())
}

/// The shifted carry word of a carry-save adder: `2v`, the top bit leaving.
fn shift_word(v: &WordForms) -> WordForms {
    std::array::from_fn(|bit| {
        if bit == 0 {
            Form::constant(false)
        } else {
            v[bit - 1].clone()
        }
    })
}

/// The circuit form of one step's `f(B, C, D)`.
///
/// The left line runs `f1..f5` over its round groups and the right line runs them
/// reversed. `f1` is XOR-linear and free in the circuit; each of the others is one
/// AND per bit:
/// `f2 = B·(C⊕D) ⊕ D`, `f3 = (¬B∧C) ⊕ 1 ⊕ D`, `f4 = (¬D)(B⊕C) ⊕ B`,
/// `f5 = (¬C∧D) ⊕ 1 ⊕ B`.
fn f_form(
    builder: &mut Builder,
    left: bool,
    j: usize,
    b: &WordForms,
    c: &WordForms,
    d: &WordForms,
) -> WordForms {
    let group = j / 16;
    let which = if left { group } else { 4 - group };
    let keep: Vec<usize> = (0..WORD).collect();
    match which {
        0 => xor_words(&xor_words(b, c), d),
        1 => builder.add_gate(b, &xor_words(c, d), d, &keep),
        2 => {
            let not_b = not_words(b);
            let flipped = xor_words(d, &one_word());
            builder.add_gate(&not_b, c, &flipped, &keep)
        }
        3 => builder.add_gate(&not_words(d), &xor_words(b, c), b, &keep),
        _ => {
            let not_c = not_words(c);
            let flipped = xor_words(b, &one_word());
            builder.add_gate(&not_c, d, &flipped, &keep)
        }
    }
}

fn one_word() -> WordForms {
    std::array::from_fn(|_| Form::constant(true))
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

    /// Add the wire gate `o = a·b ⊕ c` for the bits in `keep`.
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

    /// Add the check gates for `s = x + y mod 2^32`: one AND relation per bit but
    /// the top one, and the linear constraint `c_0 = 0`.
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
        let u = xor3(x, y, z);
        let a = xor_words(x, z);
        let b = xor_words(y, z);
        let keep: Vec<usize> = (0..WORD - 1).collect();
        let v = self.add_gate(&a, &b, z, &keep);
        (u, v)
    }
}

fn xor3(x: &WordForms, y: &WordForms, z: &WordForms) -> WordForms {
    std::array::from_fn(|bit| x[bit].xor(&y[bit]).xor(&z[bit]))
}

/// Build the fixed RIPEMD-160 compression netlist.
///
/// The record's 160 advice words are the left line's sums at words 21..101 and the
/// right line's at words 101..181; the chaining value and block occupy words 0..21
/// and the outputs words 181..186. The netlist checks both lines' eighty steps and
/// the five finalization sums at depth 3.
#[must_use]
pub fn netlist() -> Netlist {
    let depth = 4;
    let mut builder = Builder::new(depth);
    line_gates(&mut builder, true);
    line_gates(&mut builder, false);
    final_gates(&mut builder);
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

/// The gates of one line's eighty steps: the `f` gates and the four-addend sum
/// checks. `left` selects the line.
fn line_gates(builder: &mut Builder, left: bool) {
    // The five registers' forms at each step entry; the W and T sums are the
    // committed words, and every register is a composition of `ROTL^10`s of older
    // step results and the chaining value.
    let (w_base, t_base, rho, k, s) = if left {
        (W_LEFT, T_LEFT, &RHO_LEFT, &K_LEFT, &S_LEFT)
    } else {
        (W_RIGHT, T_RIGHT, &RHO_RIGHT, &K_RIGHT, &S_RIGHT)
    };
    let mut regs: [WordForms; 5] = std::array::from_fn(|i| word_form(CV + i));
    for j in 0..80 {
        let [a, b, c, d, e]: [WordForms; 5] = regs.clone();
        let f = f_form(builder, left, j, &b, &c, &d);
        let x = word_form(BLOCK + rho[j]);
        let k_word = constant_word(k[j / 16]);
        // W = A + f + X + K: two carry-save adders and the final two-addend check.
        let (u1, v1) = builder.csa(&a, &f, &x);
        let (u2, v2) = builder.csa(&u1, &shift_word(&v1), &k_word);
        let w = word_form(w_base + j);
        builder.add_check(&w, &u2, &shift_word(&v2));
        // T = ROTL^s(W) + E: the two-addend check over the rotated W form.
        let t = word_form(t_base + j);
        let w_rot = rotl_form(&w, s[j] as usize);
        builder.add_check(&t, &w_rot, &e);
        // The register shift: A := E, B := T, C := B, D := ROTL10(C), E := D.
        let old: [WordForms; 5] = regs.clone();
        regs[0] = old[4].clone();
        regs[1] = t;
        regs[2] = old[1].clone();
        regs[3] = rotl_form(&old[2], 10);
        regs[4] = old[3].clone();
    }
}

/// The finalization checks: `OUT_i = CV_{(i+1) mod 5} + left_{(i+2) mod 5} +
/// right_{(i+3) mod 5}`, the two lines' final registers at staggered offsets.
fn final_gates(builder: &mut Builder) {
    // The left line's final registers are the state after its eightieth step;
    // rebuild them from the same shift the line builder tracks.
    let left_final = final_registers(T_LEFT);
    let right_final = final_registers(T_RIGHT);
    for i in 0..5 {
        let cv_word = word_form(CV + (i + 1) % 5);
        let result = word_form(OUT + i);
        let (u, v) = builder.csa(&cv_word, &left_final[(i + 2) % 5], &right_final[(i + 3) % 5]);
        builder.add_check(&result, &u, &shift_word(&v));
    }
}

/// The five registers' forms after eighty steps of one line, given its step
/// results' base.
fn final_registers(t_base: usize) -> [WordForms; 5] {
    let mut regs: [WordForms; 5] = std::array::from_fn(|i| word_form(CV + i));
    for j in 0..80usize {
        let old: [WordForms; 5] = regs.clone();
        regs[0] = old[4].clone();
        regs[1] = word_form(t_base + j);
        regs[2] = old[1].clone();
        regs[3] = rotl_form(&old[2], 10);
        regs[4] = old[3].clone();
    }
    regs
}
