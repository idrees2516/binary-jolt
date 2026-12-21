//! The parameterized carry-hint compression netlist builder for the BLAKE
//! family.
//!
//! One builder serves every member. The boundary row commits the chaining
//! value and block (or the round state entering and leaving, for the BLAKE2F
//! round row), the four sums of every G call as advice — the record's words —
//! and the output words. Every sum is checked, never computed: a two-addend
//! sum `s = x + y` by the linear carry vector `c_i = s_i ⊕ x_i ⊕ y_i` with
//! `c_0 = 0` and one AND per bit below the top; a three-addend sum by one
//! carry-save adder `u = x ⊕ y ⊕ z`, `v = z ⊕ (x ⊕ z)(y ⊕ z)` (one AND per
//! bit below the top, a layer-one wire) and the two-addend check
//! `s = u + 2v`. The XORs and rotations the G function interleaves with its
//! sums never become gates: they are affine forms over the committed bits,
//! folded into the lincheck.
//!
//! The result is depth two for every member — the carry-save wires are layer
//! one, the three-addend final checks layer two, every two-addend check layer
//! one — the shape the book's `More precompiles` chapter records: BLAKE2s
//! 320 advice words, 14,880 ANDs; BLAKE3 224 advice words, 10,416 ANDs; a
//! BLAKE2F round row 32 advice words, 3,024 ANDs.

use crate::params::{blake2f_round_params, blake2s_params, blake3_params, FamilyParams, IV32};
use binary_jolt_word_gkr::netlist::{Form, Gate, Layer, Netlist, Term};

/// One word's forms: one form per bit, least significant first.
type WordForms = Vec<Form>;

/// The word forms of one boundary word.
fn word_form(word: usize, word_bits: usize) -> WordForms {
    (0..word_bits).map(|bit| Form::bit(word, bit)).collect()
}

/// The constant forms of one word value.
fn constant_word(value: u32, word_bits: usize) -> WordForms {
    (0..word_bits)
        .map(|bit| Form::constant((value >> bit) & 1 == 1))
        .collect()
}

/// The XOR of two words' forms.
fn xor_words(x: &WordForms, y: &WordForms) -> WordForms {
    x.iter().zip(y.iter()).map(|(a, b)| a.xor(b)).collect()
}

/// The XOR of three words' forms.
fn xor3_words(x: &WordForms, y: &WordForms, z: &WordForms) -> WordForms {
    x.iter()
        .zip(y.iter())
        .zip(z.iter())
        .map(|((a, b), c)| a.xor(b).xor(c))
        .collect()
}

/// `ROTR^n(x)`: result bit `b` is bit `(b + n) mod w` of `x`.
fn rotr_form(x: &WordForms, n: usize, word_bits: usize) -> WordForms {
    (0..word_bits)
        .map(|bit| x[(bit + n) % word_bits].clone())
        .collect()
}

/// `2v`: the carry word of a carry-save adder, shifted one bit left. The top
/// bit of `v` leaves the word, so the AND that would constrain it is never
/// built.
fn shift_word(v: &WordForms, word_bits: usize) -> WordForms {
    (0..word_bits)
        .map(|bit| {
            if bit == 0 {
                Form::constant(false)
            } else {
                v[bit - 1].clone()
            }
        })
        .collect()
}

/// A netlist under construction with one gate list per layer.
struct Builder {
    layers: Vec<Layer>,
    word_bits: usize,
}

impl Builder {
    fn new(depth: usize, word_bits: usize) -> Self {
        Self {
            layers: (0..depth)
                .map(|_| Layer {
                    gates: Vec::new(),
                    wires: 0,
                })
                .collect(),
            word_bits,
        }
    }

    /// The deepest wire layer the forms read, zero for boundary-only forms.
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

    /// Add the wire gate `o = a·b ⊕ c` for the bits in `keep`. Returns the
    /// output's word forms, constant outside `keep`.
    fn add_gate(
        &mut self,
        a: &WordForms,
        b: &WordForms,
        c: &WordForms,
        keep: &[usize],
    ) -> WordForms {
        let word_bits = self.word_bits;
        let forms: Vec<&Form> = keep
            .iter()
            .flat_map(|&bit| [&a[bit], &b[bit], &c[bit]])
            .collect();
        let layer = 1 + Self::wire_depth(&forms);
        let mut out: WordForms = (0..word_bits).map(|_| Form::constant(false)).collect();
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

    /// Add the check gates for `s = x + y mod 2^w`: one AND relation per bit
    /// but the top one, whose product would constrain the dropped carry-out,
    /// and the linear constraint `c_0 = 0`.
    fn add_check(&mut self, s: &WordForms, x: &WordForms, y: &WordForms) {
        for bit in 0..self.word_bits - 1 {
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

    /// One carry-save adder: `x + y + z = u + 2v` with the ANDs for the kept
    /// bits.
    fn csa(&mut self, x: &WordForms, y: &WordForms, z: &WordForms) -> (WordForms, WordForms) {
        let u = xor3_words(x, y, z);
        let a = xor_words(x, z);
        let b = xor_words(y, z);
        let keep: Vec<usize> = (0..self.word_bits - 1).collect();
        let v = self.add_gate(&a, &b, z, &keep);
        (u, v)
    }
}

/// The G call's checks over the working state's forms: the four sums checked
/// against their addends, the rotations folded into the forms, and the four
/// slots' updates the sums and forms fix.
///
/// `g` is the G call's index over the whole compression, fixing the advice
/// words `advice + 4g + 0..4` the four sums commit at.
#[expect(
    clippy::too_many_arguments,
    reason = "the G call's indices and addends"
)]
fn g_call_checks(
    builder: &mut Builder,
    params: &FamilyParams,
    state: &mut [WordForms],
    g: usize,
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    x: &WordForms,
    y: &WordForms,
    advice: usize,
) {
    let [ra, rb, rc, rd] = params.rotations;
    let w = params.word_bits;
    let s1 = word_form(advice + 4 * g, w);
    let s2 = word_form(advice + 4 * g + 1, w);
    let s3 = word_form(advice + 4 * g + 2, w);
    let s4 = word_form(advice + 4 * g + 3, w);

    // s1 = v[a] + v[b] + x: one carry-save adder and the two-addend check.
    let va = state[a].clone();
    let vb = state[b].clone();
    let (u1, v1) = builder.csa(&va, &vb, x);
    builder.add_check(&s1, &u1, &shift_word(&v1, w));

    // d1 = (v[d] ⊕ s1) >>> ra.
    let vd = state[d].clone();
    let d1 = rotr_form(&xor_words(&vd, &s1), ra, w);

    // s2 = v[c] + d1: the two-addend check.
    let vc = state[c].clone();
    builder.add_check(&s2, &vc, &d1);

    // b1 = (v[b] ⊕ s2) >>> rb.
    let b1 = rotr_form(&xor_words(&vb, &s2), rb, w);

    // s3 = s1 + b1 + y: one carry-save adder and the two-addend check.
    let (u2, v2) = builder.csa(&s1, &b1, y);
    builder.add_check(&s3, &u2, &shift_word(&v2, w));

    // d2 = (d1 ⊕ s3) >>> rc, b2 = (b1 ⊕ s4) >>> rd: the linear rotations.
    let d2 = rotr_form(&xor_words(&d1, &s3), rc, w);
    let b2 = rotr_form(&xor_words(&b1, &s4), rd, w);

    // s4 = s2 + d2: the two-addend check.
    builder.add_check(&s4, &s2, &d2);

    // The slots the G call writes: its two sums and two rotations.
    state[a] = s3;
    state[b] = b2;
    state[c] = s4;
    state[d] = d2;
}

/// The shape of one member's netlist: where its boundary words sit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Bits per word.
    pub word_bits: usize,
    /// Boundary word index of `cv[0]` (or `v_in[0]` for a round row).
    pub state: usize,
    /// Boundary word index of `m[0]`.
    pub block: usize,
    /// Boundary word index of the parameter words (compression families).
    pub params: usize,
    /// Boundary word index of `s1` of G call zero.
    pub advice: usize,
    /// Boundary word index of the first output word.
    pub out: usize,
    /// Boundary word count.
    pub boundary_words: usize,
}

/// The compression netlist of BLAKE2s: ten rounds, the RFC 7693 schedule,
/// the state initialisation from the chaining value, counter and final-block
/// flag, and the XOR feedforward.
///
/// Boundary words: `cv[0..8]` at 0, `m[0..16]` at 8, `t_lo`, `t_hi`, `last`
/// and a zero word at 24, the 320 G sums at 28, the eight outputs at 348.
#[must_use]
pub fn blake2s_netlist() -> (Netlist, Layout) {
    let params = blake2s_params();
    let layout = Layout {
        word_bits: 32,
        state: 0,
        block: 8,
        params: 24,
        advice: 28,
        out: 28 + 4 * 8 * params.rounds,
        boundary_words: 28 + 4 * 8 * params.rounds + 8,
    };
    let init = |slot: usize| -> WordForms { blake2s_init_form(slot, &layout) };
    (build_compression(&params, &layout, init), layout)
}

/// BLAKE2s's state initialisation as boundary forms: the chaining value below
/// eight, the IV above, the counter's halves folded into slots twelve and
/// thirteen, and the final-block flag complementing slot fourteen.
fn blake2s_init_form(slot: usize, layout: &Layout) -> WordForms {
    match slot {
        slot if slot < 8 => word_form(layout.state + slot, 32),
        8..=11 => constant_word(IV32[slot - 8], 32),
        12 => xor_words(&constant_word(IV32[4], 32), &word_form(layout.params, 32)),
        13 => xor_words(
            &constant_word(IV32[5], 32),
            &word_form(layout.params + 1, 32),
        ),
        14 => (0..32)
            .map(|bit| {
                Form::constant((IV32[6] >> bit) & 1 == 1).xor(&Form::bit(layout.params + 2, 0))
            })
            .collect(),
        _ => constant_word(IV32[7], 32),
    }
}

/// The compression netlist of BLAKE3: seven rounds, the composed message
/// permutation, the state initialisation from the chaining value, block
/// length, counter and flags, and the XOR feedforward.
///
/// Boundary words: `cv[0..8]` at 0, `m[0..16]` at 8, `block_len`,
/// `counter_lo`, `counter_hi`, `flags` at 24, the 224 G sums at 28, the
/// eight chaining-value outputs at 252. The second eight output words of the
/// root output are linear in the committed words and stay in the lincheck.
#[must_use]
pub fn blake3_netlist() -> (Netlist, Layout) {
    let params = blake3_params();
    let layout = Layout {
        word_bits: 32,
        state: 0,
        block: 8,
        params: 24,
        advice: 28,
        out: 28 + 4 * 8 * params.rounds,
        boundary_words: 28 + 4 * 8 * params.rounds + 8,
    };
    let init = |slot: usize| -> WordForms { blake3_init_form(slot, &layout) };
    (build_compression(&params, &layout, init), layout)
}

/// BLAKE3's state initialisation as boundary forms: the chaining value below
/// eight, the IV's first four words, the counter's halves in slots twelve and
/// thirteen, the block length in fourteen, the flags in fifteen.
fn blake3_init_form(slot: usize, layout: &Layout) -> WordForms {
    match slot {
        slot if slot < 8 => word_form(layout.state + slot, 32),
        8..=11 => constant_word(IV32[slot - 8], 32),
        12 => word_form(layout.params + 1, 32),
        13 => word_form(layout.params + 2, 32),
        14 => word_form(layout.params, 32),
        _ => word_form(layout.params + 3, 32),
    }
}

/// The single-round netlist of a BLAKE2F row, parameterized by the round's
/// `σ` row: one round of eight G calls, the state entering and leaving as the
/// row's input and output.
///
/// Boundary words: `v_in[0..16]` at 0, `m[0..16]` at 16, the 32 G sums at
/// 32, `v_out[0..16]` at 64. The EIP-152 initialisation and feedforward are
/// linear and stay in the lincheck; [`crate::blake2b::f`] is the host
/// composition that chains the rows.
#[must_use]
pub fn blake2f_round_netlist(round: usize) -> (Netlist, Layout) {
    let params = blake2f_round_params(round);
    let layout = Layout {
        word_bits: 64,
        state: 0,
        block: 16,
        params: 0,
        advice: 32,
        out: 64,
        boundary_words: 80,
    };
    (build_round_row(&params, &layout), layout)
}

/// Build one compression netlist: the initialisation, the rounds of eight G
/// calls under the schedule, and the XOR feedforward.
fn build_compression(
    params: &FamilyParams,
    layout: &Layout,
    init: impl Fn(usize) -> WordForms,
) -> Netlist {
    let mut builder = Builder::new(2, params.word_bits);
    let mut state: Vec<WordForms> = (0..16).map(init).collect();
    let mut g_index = 0usize;
    for sigma in &params.sigma {
        for (j, &[a, b, c, d]) in crate::params::G_INDICES.iter().enumerate() {
            let x = word_form(layout.block + sigma[2 * j], params.word_bits);
            let y = word_form(layout.block + sigma[2 * j + 1], params.word_bits);
            g_call_checks(
                &mut builder,
                params,
                &mut state,
                g_index,
                a,
                b,
                c,
                d,
                &x,
                &y,
                layout.advice,
            );
            g_index += 1;
        }
    }
    // The feedforward checks fix the output words: the BLAKE2s chaining value
    // `out[i] = cv[i] ⊕ v[i] ⊕ v[i+8]`, the BLAKE3 chaining value
    // `out[i] = v[i] ⊕ v[i+8]` — the root output's second eight words
    // `v[i+8] ⊕ cv[i]` are linear and stay in the lincheck.
    for i in 0..8 {
        let out_word = word_form(layout.out + i, params.word_bits);
        let value = if params.chaining_xor {
            let cv_word = word_form(layout.state + i, params.word_bits);
            xor_words(&xor_words(&cv_word, &state[i]), &state[i + 8])
        } else {
            xor_words(&state[i], &state[i + 8])
        };
        linear_checks(&mut builder, params, &out_word, &value);
    }
    finish(builder, layout)
}

/// Build one BLAKE2F round-row netlist: the eight G calls and the state
/// equality checks on the leaving words.
fn build_round_row(params: &FamilyParams, layout: &Layout) -> Netlist {
    let mut builder = Builder::new(2, params.word_bits);
    let mut state: Vec<WordForms> = (0..16)
        .map(|slot| word_form(layout.state + slot, params.word_bits))
        .collect();
    let sigma = params.sigma[0];
    for (j, &[a, b, c, d]) in crate::params::G_INDICES.iter().enumerate() {
        let x = word_form(layout.block + sigma[2 * j], params.word_bits);
        let y = word_form(layout.block + sigma[2 * j + 1], params.word_bits);
        g_call_checks(
            &mut builder,
            params,
            &mut state,
            j,
            a,
            b,
            c,
            d,
            &x,
            &y,
            layout.advice,
        );
    }
    // The row's output words equal the leaving state's forms.
    for (slot, state_word) in state.iter().enumerate() {
        let out_word = word_form(layout.out + slot, params.word_bits);
        linear_checks(&mut builder, params, &out_word, state_word);
    }
    finish(builder, layout)
}

/// The linear equality of two words: one check gate per bit, no ANDs.
fn linear_checks(
    builder: &mut Builder,
    params: &FamilyParams,
    left: &WordForms,
    right: &WordForms,
) {
    for bit in 0..params.word_bits {
        let diff = left[bit].xor(&right[bit]);
        let one = Form::constant(true);
        let zero = Form::constant(false);
        let layer = 1 + Builder::wire_depth(&[&diff, &one, &zero]);
        builder.layers[layer - 1].gates.push(Gate {
            layer,
            a: diff,
            b: one,
            c: zero,
            out: None,
        });
    }
}

/// Order the layers' gates — wire gates before check gates, so a wire slot
/// is its gate index — and return the netlist.
fn finish(mut builder: Builder, layout: &Layout) -> Netlist {
    for layer in &mut builder.layers {
        layer.gates.sort_by_key(|gate| gate.out.is_none());
    }
    Netlist {
        word_bits: layout.word_bits,
        boundary_words: layout.boundary_words,
        layers: builder.layers,
    }
}
