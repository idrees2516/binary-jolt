//! The word-level gate builder: carry-checked sums between GF(2)-affine word forms.
//!
//! The netlist families build their circuits through this module: SHA-256's
//! `sha256.rs` and BLAKE2s' `blake2s.rs` alike. A word is thirty-two affine
//! forms, one per bit ([`WordForms`]); the free functions assemble boundary
//! words, constants, XORs and the rotations and shifts of one word. The
//! [`Builder`] places the gates: [`add_gate`] for a wire word, [`add_check`]
//! and [`add_check3`] for the carry-checked sums, [`add_and_check`] for a
//! committed hint word's AND relation, [`add_zero_check`] for a linear zero
//! constraint, and [`finish`] closes the netlist.
//!
//! Every modular sum is checked by carry relations instead of computed. A
//! two-addend sum `s = x + y mod 2^32` is checked by the linear carry vector
//! `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0` and the per-bit relation
//! `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`, one AND per bit; a three-addend
//! sum is one carry-save adder `x + y + z = u + 2v` ([`csa`]) and one
//! two-addend check, sixty-two ANDs in all. The trim drops the ANDs whose
//! product constrains a carry-out the word drops: the top bit of every
//! carry-save word (its doubled `2v` carries that bit out of the word) and the
//! top-bit product of every final check. The two gates of a carry-save adder
//! whose shifted inputs leave bit zero constant — the SHA-256 schedule and
//! round shapes — fold away entirely, through the same `keep` mechanism.

use crate::netlist::{Form, Gate, Layer, Netlist, Term};

/// Bits per word.
pub const WORD: usize = 32;

/// The word forms of one thirty-two-bit word: bit `b`'s affine form.
pub type WordForms = [Form; WORD];

/// The forms of one boundary word: bit `b` reads boundary bit `32 * word + b`.
#[must_use]
pub fn word_form(word: usize) -> WordForms {
    std::array::from_fn(|bit| Form::bit(word, bit))
}

/// The forms of one constant word, least significant bit first.
#[must_use]
pub fn constant_word(value: u32) -> WordForms {
    std::array::from_fn(|bit| Form::constant((value >> bit) & 1 == 1))
}

/// The XOR of two words, bit by bit.
#[must_use]
pub fn xor_words(x: &WordForms, y: &WordForms) -> WordForms {
    std::array::from_fn(|bit| x[bit].xor(&y[bit]))
}

/// The XOR of three words, bit by bit.
#[must_use]
pub fn xor3_words(x: &WordForms, y: &WordForms, z: &WordForms) -> WordForms {
    xor_words(&xor_words(x, y), z)
}

/// `ROTR^n(x)`: result bit `b` is bit `(b + n) mod 32` of `x`.
#[must_use]
pub fn rotr_form(x: &WordForms, n: usize) -> WordForms {
    std::array::from_fn(|bit| x[(bit + n) % WORD].clone())
}

/// `SHR^n(x)`: result bit `b` is bit `b + n` of `x`, zero above.
#[must_use]
pub fn shr_form(x: &WordForms, n: usize) -> WordForms {
    std::array::from_fn(|bit| {
        if bit + n < WORD {
            x[bit + n].clone()
        } else {
            Form::constant(false)
        }
    })
}

/// `2v`: the carry word of a carry-save adder, shifted one bit left. The top
/// bit of `v` leaves the word, so its AND is never built.
#[must_use]
pub fn shift_word(v: &WordForms) -> WordForms {
    std::array::from_fn(|bit| {
        if bit == 0 {
            Form::constant(false)
        } else {
            v[bit - 1].clone()
        }
    })
}

/// A netlist under construction with one gate list per layer.
#[derive(Default)]
pub struct Builder {
    layers: Vec<Layer>,
}

impl Builder {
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
                Term::Boundary { .. } => None,
                Term::Wire { layer, .. } => Some(layer),
            })
            .max()
            .unwrap_or(0)
    }

    /// Add the wire gate word `o = a·b ⊕ c` for the bits in `keep`, each bit's
    /// output in its own layer as its forms demand. Returns the output's word
    /// forms, constant outside `keep`.
    #[must_use]
    pub fn add_gate(
        &mut self,
        a: &WordForms,
        b: &WordForms,
        c: &WordForms,
        keep: &[usize],
    ) -> WordForms {
        let mut out: WordForms = std::array::from_fn(|_| Form::constant(false));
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
                terms: vec![Term::Wire { layer, slot }],
                flip: false,
            };
        }
        out
    }

    /// One carry-save adder: `x + y + z = u + 2v`, `u` linear and `v` the AND
    /// word `v = z ⊕ (x ⊕ z)(y ⊕ z)` with the ANDs for the kept bits below
    /// the top.
    #[must_use]
    pub fn csa(&mut self, x: &WordForms, y: &WordForms, z: &WordForms) -> (WordForms, WordForms) {
        let u = xor3_words(x, y, z);
        let a = xor_words(x, z);
        let b = xor_words(y, z);
        let keep: Vec<usize> = (0..WORD - 1).collect();
        let v = self.add_gate(&a, &b, z, &keep);
        (u, v)
    }

    /// The check gates for `s = x + y mod 2^32`: one AND relation per bit but
    /// the top one, whose product would constrain the dropped carry-out, and
    /// the linear constraint `c_0 = 0`.
    pub fn add_check(&mut self, s: &WordForms, x: &WordForms, y: &WordForms) {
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

    /// The check gates for the three-addend sum `s = x + y + z mod 2^32`: one
    /// carry-save adder and one two-addend check, sixty-two ANDs in all.
    pub fn add_check3(&mut self, s: &WordForms, x: &WordForms, y: &WordForms, z: &WordForms) {
        let (u, v) = self.csa(x, y, z);
        self.add_check(s, &u, &shift_word(&v));
    }

    /// The check gates for a committed hint word `o = a·b ⊕ c`, one AND per
    /// bit, all thirty-two: a hint word is data, not a carry, so no bit is
    /// dropped. The check reads `o ⊕ c` as its affine part, so every input is
    /// boundary-linear when the forms are — the shape the depth-1 carry-hint
    /// netlists give their `Ch` and `Maj` words.
    pub fn add_and_check(&mut self, o: &WordForms, a: &WordForms, b: &WordForms, c: &WordForms) {
        for bit in 0..WORD {
            let affine = o[bit].xor(&c[bit]);
            let forms = [&a[bit], &b[bit], &affine];
            let layer = 1 + Self::wire_depth(&forms);
            let layers = self.layers_for(layer);
            layers[layer - 1].gates.push(Gate {
                layer,
                a: a[bit].clone(),
                b: b[bit].clone(),
                c: affine,
                out: None,
            });
        }
    }

    /// The zero-check gates for a linear word: each bit's form is constrained
    /// to zero, one gate per bit, no ANDs.
    pub fn add_zero_check(&mut self, sum: &WordForms) {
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

/// Close a builder into a netlist of `boundary_words` boundary words: wire
/// gates before check gates in every layer, so a wire slot is its gate index
/// and the sumcheck's gate space keeps wires contiguous; trailing layers
/// without gates fold away.
#[must_use]
pub fn finish(boundary_words: usize, mut builder: Builder) -> Netlist {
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
        boundary_words,
        layers: builder.layers,
    }
}
