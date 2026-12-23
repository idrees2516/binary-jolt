//! The big-multiplication netlist: the checked modular-multiplication step the
//! ModExp (EIP-198) and KZG (EIP-4844 polynomial side) circuits share.
//!
//! One instance is one modular multiplication `R = A·B mod M` over `limbs` 32-bit
//! limbs, with the product `P = A·B` and the quotient `Q = P div M` committed with
//! the operands and remainder: `7·limbs` words, no other advice. The netlist checks
//! the two integer identities
//!
//! ```text
//! P = A·B        and        P = Q·M + R,
//! ```
//!
//! each product by the bit-level schoolbook: every bit pair `a_p·b_q` is one AND
//! gate, the thirty-two single-bit rows of one limb pair reduce through the
//! carry-save adders the SHA-256 family uses — the full-adder identity
//! `x + y + z = u + 2v` holds by the gates' construction, so the intermediate
//! words never leave the circuit — and the limb pairs' trees collapse into the
//! product's width, where one checked carry chain fixes each committed word.
//!
//! The multiplication is the family's depth-heavy circuit: the bit rows sit at
//! layer one, the limb pairs' carry-save trees above them, the product-wide tree
//! above those, and the final carry checks on top; the builder computes the exact
//! depth. The modulus is a boundary operand, so the same netlist serves any
//! modulus of the width — the KZG circuit's BLS12-381 base field among them.

use crate::netlist::{Form, Gate, Layer, Netlist, Term};

/// The limb pair word width: two 32-bit limbs' product bits.
const W: usize = 64;

/// The layout of one modular-multiplication instance's boundary words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModMulLayout {
    /// The limb count of every operand.
    pub limbs: usize,
    /// The boundary word index of `A`'s first limb.
    pub a: usize,
    /// The boundary word index of `B`'s first limb.
    pub b: usize,
    /// The boundary word index of `M`'s first limb.
    pub m: usize,
    /// The boundary word index of `P`'s first word (two limbs wide).
    pub p: usize,
    /// The boundary word index of `Q`'s first limb.
    pub q: usize,
    /// The boundary word index of `R`'s first limb.
    pub r: usize,
}

impl ModMulLayout {
    /// The layout of a `limbs`-wide step.
    #[must_use]
    pub const fn new(limbs: usize) -> Self {
        Self {
            limbs,
            a: 0,
            b: limbs,
            m: 2 * limbs,
            p: 3 * limbs,
            q: 5 * limbs,
            r: 6 * limbs,
        }
    }

    /// The boundary word count of one instance.
    #[must_use]
    pub const fn words(&self) -> usize {
        7 * self.limbs
    }

    /// The product's bit width.
    #[must_use]
    pub const fn product_bits(&self) -> usize {
        64 * self.limbs
    }
}

/// The boundary word forms of one operand limb.
fn limb_form(word: usize) -> Vec<Form> {
    (0..32).map(|bit| Form::bit(word, bit)).collect()
}

/// The constant false form.
fn false_form() -> Form {
    Form::constant(false)
}

/// One wide word's forms.
type Word = Vec<Form>;

/// Build the fixed modular-multiplication netlist over `limbs` 32-bit limbs.
///
/// The depth is the builder's own: the bit rows at layer one, the carry-save
/// trees above, and the final carry checks on top; the returned netlist carries
/// no empty layer.
#[must_use]
pub fn mod_mul_netlist(limbs: usize) -> Netlist {
    let layout = ModMulLayout::new(limbs);
    let mut builder = WBuilder::new();
    // P = A·B.
    let (x, y) = multiply(&mut builder, &layout, layout.a, layout.b);
    let product_bits = layout.product_bits();
    let p_form = wide_form(layout.p, product_bits);
    builder.add_check(&p_form, &x, &y);
    // P = Q·M + R.
    let (x2, y2) = multiply(&mut builder, &layout, layout.q, layout.m);
    let r_bits = wide_form(layout.r, layout.limbs * 32);
    let r_form = place(&r_bits, 0, product_bits);
    let (u, v) = builder.csa(&x2, &y2, &r_form);
    builder.add_check(&p_form, &u, &shift(&v));
    // Wire gates before check gates, so a wire slot is its gate index.
    for layer in &mut builder.layers {
        layer.gates.sort_by_key(|gate| gate.out.is_none());
    }
    let depth = builder
        .layers
        .iter()
        .position(|layer| layer.gates.is_empty())
        .unwrap_or(builder.layers.len());
    Netlist {
        boundary_words: layout.words(),
        layers: builder.layers.into_iter().take(depth).collect(),
    }
}

/// One checked multiplication: the form words of the product's value, as the
/// two summands of the final carry check.
fn multiply(builder: &mut WBuilder, layout: &ModMulLayout, x_base: usize, y_base: usize) -> (Word, Word) {
    let product_bits = layout.product_bits();
    // Every limb pair's two-word tree terminal, placed at the pair's column.
    let mut summands: Vec<Word> = Vec::with_capacity(2 * layout.limbs * layout.limbs);
    for i in 0..layout.limbs {
        for j in 0..layout.limbs {
            let (x, y) = limb_product(builder, x_base + i, y_base + j);
            let offset = 32 * (i + j);
            summands.push(place(&x, offset, product_bits));
            summands.push(place(&y, offset, product_bits));
        }
    }
    // The product-wide carry-save tree over the placed terminals.
    while summands.len() > 2 {
        let mut next = Vec::with_capacity(summands.len());
        for chunk in summands.chunks(3) {
            if chunk.len() == 3 {
                let (u, v) = builder.csa(&chunk[0], &chunk[1], &chunk[2]);
                next.push(u);
                next.push(shift(&v));
            } else {
                next.extend(chunk.iter().cloned());
            }
        }
        summands = next;
    }
    (summands[0].clone(), summands[1].clone())
}

/// One limb pair's product as two summand words: the thirty-two single-bit rows
/// of the schoolbook, reduced through the carry-save tree. The terminal pair's
/// values sum to the 64-bit product.
fn limb_product(builder: &mut WBuilder, x_word: usize, y_word: usize) -> (Word, Word) {
    let x = limb_form(x_word);
    let y = limb_form(y_word);
    // The rows: row `j` is the selected word `a·b_j`, bit `p` the AND of the two
    // operand bits, sitting at `p` and shifted up by `j`.
    let mut summands: Vec<Word> = Vec::with_capacity(32);
    for j in 0..32 {
        let mut row = vec![false_form(); W];
        for p in 0..32 {
            let product_bit = builder.and_gate(x[p].clone(), y[j].clone(), false_form());
            row[p + j] = product_bit;
        }
        summands.push(row);
    }
    // The carry-save tree over the rows.
    while summands.len() > 2 {
        let mut next = Vec::with_capacity(summands.len());
        for chunk in summands.chunks(3) {
            if chunk.len() == 3 {
                let (u, v) = builder.csa(&chunk[0], &chunk[1], &chunk[2]);
                next.push(u);
                next.push(shift(&v));
            } else {
                next.extend(chunk.iter().cloned());
            }
        }
        summands = next;
    }
    (summands[0].clone(), summands[1].clone())
}

/// A netlist under construction with one gate list per layer.
struct WBuilder {
    layers: Vec<Layer>,
}

impl WBuilder {
    fn new() -> Self {
        Self {
            layers: vec![Layer {
                gates: Vec::new(),
                wires: 0,
            }],
        }
    }

    /// Grow the layer list to hold layer `depth`.
    fn ensure(&mut self, depth: usize) {
        while self.layers.len() < depth {
            self.layers.push(Layer {
                gates: Vec::new(),
                wires: 0,
            });
        }
    }

    /// One AND gate `o = a·b ⊕ c`; returns the output's wire form.
    fn and_gate(&mut self, a: Form, b: Form, c: Form) -> Form {
        let layer = 1 + wire_depth(&[&a, &b, &c]);
        self.ensure(layer);
        let slot = self.layers[layer - 1].wires;
        self.layers[layer - 1].gates.push(Gate {
            layer,
            a,
            b,
            c,
            out: Some(slot),
        });
        self.layers[layer - 1].wires += 1;
        Form {
            terms: vec![Term::Wire { layer, slot }],
            flip: false,
        }
    }

    /// One carry-save adder: `x + y + z = u + 2v`, the ANDs for all but the top
    /// bit of `v` (the shift drops it).
    fn csa(&mut self, x: &[Form], y: &[Form], z: &[Form]) -> (Word, Word) {
        let w = x.len();
        let mut u = Vec::with_capacity(w);
        for bit in 0..w {
            u.push(x[bit].xor(&y[bit]).xor(&z[bit]));
        }
        let mut v = vec![false_form(); w];
        for bit in 0..w - 1 {
            let a = x[bit].xor(&z[bit]);
            let b = y[bit].xor(&z[bit]);
            let c = z[bit].clone();
            v[bit] = self.and_gate(a, b, c);
        }
        (u, v)
    }

    /// The check gates for `s = x + y` over the words' width: one AND relation
    /// per bit but the top one, and the linear constraint `c_0 = 0`.
    fn add_check(&mut self, s: &[Form], x: &[Form], y: &[Form]) {
        let w = s.len();
        for bit in 0..w - 1 {
            let c_here = s[bit].xor(&x[bit]).xor(&y[bit]);
            let c_next = s[bit + 1].xor(&x[bit + 1]).xor(&y[bit + 1]);
            let a = s[bit].xor(&y[bit]);
            let b = s[bit].xor(&x[bit]);
            let c = c_here.xor(&c_next);
            let layer = 1 + wire_depth(&[&a, &b, &c]);
            self.ensure(layer);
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
        let layer = 1 + wire_depth(&[&c0, &one, &zero]);
        self.ensure(layer);
        self.layers[layer - 1].gates.push(Gate {
            layer,
            a: c0,
            b: one,
            c: zero,
            out: None,
        });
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

/// The boundary forms of `count` words, little-endian bits.
fn wide_form(word: usize, count: usize) -> Word {
    (0..count)
        .map(|bit| Form::bit(word + bit / 32, bit % 32))
        .collect()
}

/// A word placed at `offset`: the source's bit `k` at `offset + k`, zero outside.
fn place(word: &[Form], offset: usize, width: usize) -> Word {
    let mut out = vec![false_form(); width];
    for (k, form) in word.iter().enumerate() {
        if offset + k < width {
            out[offset + k] = form.clone();
        }
    }
    out
}

/// The doubled word `2v`: one bit left, the top bit leaving.
fn shift(word: &[Form]) -> Word {
    let w = word.len();
    let mut out = vec![false_form(); w];
    out[1..].clone_from_slice(&word[..w - 1]);
    out
}
