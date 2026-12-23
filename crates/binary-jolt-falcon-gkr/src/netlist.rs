//! The Falcon verification netlist: the fixed circuit the layered GKR
//! reduction proves, built through the family-generic word-level builder.
//!
//! One instance's row carries the statement's committed sequences in the
//! layout's order ([`Layout`](crate::falcon::Layout)); the netlist checks
//! every one with the builder's primitives, no more than AND gates and
//! carry-checked sums:
//!
//! * the leaves and every transform layer are range-checked below `q` —
//!   the representatives stay canonical, so the word arithmetic never
//!   overflows its thirty-two bits and the mod-`q` identities are exact
//!   integer ones;
//! * every product — the twists and the butterflies' odd sides by the
//!   twiddle constants, the pointwise products, the norm squares, and
//!   each quotient side `q k + r` — folds its partials through
//!   carry-checked sums with committed running sums ([`fold_checked`]):
//!   a constant-twiddle partial is the operand shifted by the constant's
//!   set bit, a linear form; a data partial is the AND of the operand's
//!   bit-mask with the other operand shifted, one AND word per bit; the
//!   fold's final sum lands on the product's own committed word;
//! * the butterflies' even sides check `a + b = t_e + eps q` with the
//!   correction bit `eps` — with `t_e < q` and `a, b < q` the bit is
//!   forced to the true carry, so `t_e` is the reduced sum;
//! * the pointwise identity checks
//!   `P + N(s1)_i = N(t)_i + kappa q`, the quotient side's fold carrying
//!   `N(t)_i` and the kappa partials;
//! * the norm chain accumulates the squares with carry-checked sums whose
//!   intermediates are top-bit-checked — no thirty-two-bit wraparound —
//!   and closes with `sum + d = S`, `d`'s high bits checked zero, which
//!   forces `sum <= S` exactly.
//!
//! The netlist is generic over the ring's log degree: [`netlist`] fixes
//! the Falcon-512 shape, [`netlist_for`] any smaller power-of-two ring
//! the tests and the benchmarks take.

use crate::falcon::{Layout, Q_CHAIN, XY_CHAIN, X_CHAIN};
use crate::params::{layer_twiddle, norm_bound, twist_twiddle, Q};
use binary_jolt_sha256_gkr::builder::{constant_word, finish, word_form, Builder, WordForms};
use binary_jolt_sha256_gkr::netlist::{Form, Netlist};

/// The boundary word count of a ring of `2^log_ring` coefficients.
#[must_use]
pub fn boundary_words(log_ring: usize) -> usize {
    Layout::new(log_ring).boundary_words()
}

/// The fixed netlist of the default ring, Falcon-512's `N = 512`.
#[must_use]
pub fn netlist() -> Netlist {
    netlist_for(crate::params::LOG_RING)
}

/// The fixed netlist of a ring of `2^log_ring` coefficients.
#[must_use]
pub fn netlist_for(log_ring: usize) -> Netlist {
    let layout = Layout::new(log_ring);
    let n = layout.n;
    let b_count = layout.butterflies;
    let stride = X_CHAIN + Q_CHAIN;
    let xy_stride = XY_CHAIN + Q_CHAIN;
    let mut b = Builder::new();
    let zero = constant_word(0);
    let q_const = constant_word(Q);

    // The leaves, their range checks and their twists: the twist of
    // coefficient `j` of transform `k` is `x_j * zeta^j mod q`, one
    // constant-twiddle product with its quotient side.
    for k in 0..4 {
        for j in 0..n {
            let leaf = word_form(leaf_word(&layout, k) + j);
            range_check(&mut b, &leaf, 14);
            let product = word_form(layout.twist_products() + k * n + j);
            let quotient = word_form(layout.twist_quotients() + k * n + j);
            let remainder = word_form(layout.twist(k) + j);
            let base = layout.chain_twist() + (k * n + j) * stride;
            let x_chain: Vec<WordForms> = (0..X_CHAIN).map(|slot| word_form(base + slot)).collect();
            let q_chain: Vec<WordForms> = (0..Q_CHAIN)
                .map(|slot| word_form(base + X_CHAIN + slot))
                .collect();
            // The x-side: the leaf shifted by the twiddle's set bits.
            let tw = twist_twiddle(log_ring, j);
            let x_terms: Vec<WordForms> = (0..15)
                .filter(|jj| (tw >> jj) & 1 == 1)
                .map(|jj| shl_forms(&leaf, jj))
                .collect();
            fold_checked(&mut b, &x_terms, &x_chain, &product);
            // The q-side: every quotient bit's partial and the remainder.
            let q_terms = quotient_terms(&mut b, &quotient, &remainder);
            fold_checked(&mut b, &q_terms, &q_chain, &product);
            range_check(&mut b, &remainder, 14);
        }
    }

    // The Cooley-Tukey layers, with the butterfly bookkeeping.
    let mut butterfly = 0usize;
    for ell in 1..=log_ring {
        let len = n >> ell;
        for k in 0..4 {
            let layer_in = if ell == 1 {
                layout.twist(k)
            } else {
                layout.layer(ell - 1, k)
            };
            let layer_out = layout.layer(ell, k);
            let mut block = 0;
            while block < n {
                for j in 0..len {
                    let i = block + j;
                    let a = word_form(layer_in + i);
                    let c = word_form(layer_in + i + len);
                    // The even side: a + c = t_e + eps q.
                    let (hint_word, hint_bit) = layout.hint_at(butterfly);
                    let eps = Form::bit(hint_word, hint_bit);
                    let sum_ab = word_form(layout.bfly_sums() + butterfly);
                    let t_e = word_form(layer_out + i);
                    b.add_check3(&sum_ab, &a, &c, &zero);
                    let eps_q = b.add_gate(
                        &mask_of(&eps),
                        &q_const,
                        &zero,
                        &(0..16).collect::<Vec<_>>(),
                    );
                    b.add_check3(&sum_ab, &t_e, &eps_q, &zero);
                    // The odd side: w = a + q - c, then o = w * tw mod q.
                    let sum_aq = word_form(layout.bfly_odd_sums() + butterfly);
                    let w = word_form(layout.bfly_w() + butterfly);
                    b.add_check3(&sum_aq, &a, &q_const, &zero);
                    b.add_check3(&sum_aq, &w, &c, &zero);
                    let tw = layer_twiddle(log_ring, ell, j);
                    let product = word_form(layout.bfly_products() + butterfly);
                    let quotient = word_form(layout.bfly_quotients() + butterfly);
                    let output = word_form(layer_out + i + len);
                    let base = layout.chain_bfly() + butterfly * stride;
                    let x_chain: Vec<WordForms> =
                        (0..X_CHAIN).map(|slot| word_form(base + slot)).collect();
                    let q_chain: Vec<WordForms> = (0..Q_CHAIN)
                        .map(|slot| word_form(base + X_CHAIN + slot))
                        .collect();
                    let x_terms: Vec<WordForms> = (0..15)
                        .filter(|jj| (tw >> jj) & 1 == 1)
                        .map(|jj| shl_forms(&w, jj))
                        .collect();
                    fold_checked(&mut b, &x_terms, &x_chain, &product);
                    let q_terms = quotient_terms(&mut b, &quotient, &output);
                    fold_checked(&mut b, &q_terms, &q_chain, &product);
                    range_check(&mut b, &output, 14);
                    butterfly += 1;
                }
                block += 2 * len;
            }
            // The layer's words are range-checked below q.
            for i in 0..n {
                range_check(&mut b, &word_form(layer_out + i), 14);
            }
        }
    }
    let _ = b_count;

    // The pointwise identity on the final layers.
    for i in 0..n {
        let nh = word_form(layout.layer(log_ring, 0) + i);
        let nt = word_form(layout.layer(log_ring, 1) + i);
        let ns1 = word_form(layout.layer(log_ring, 2) + i);
        let ns2 = word_form(layout.layer(log_ring, 3) + i);
        let product = word_form(layout.products() + i);
        let identity = word_form(layout.identity() + i);
        let kappa = word_form(layout.kappas() + i);
        let base = layout.chain_pointwise() + i * xy_stride;
        let xy_chain: Vec<WordForms> = (0..XY_CHAIN).map(|slot| word_form(base + slot)).collect();
        let kq_chain: Vec<WordForms> = (0..Q_CHAIN)
            .map(|slot| word_form(base + XY_CHAIN + slot))
            .collect();
        // P = N(h)_i * N(s2)_i: the data-times-data partials.
        let xy_terms: Vec<WordForms> = (0..14)
            .map(|jj| {
                b.add_gate(
                    &mask_of(&ns2[jj]),
                    &shl_forms(&nh, jj),
                    &zero,
                    &(jj..jj + 16).collect::<Vec<_>>(),
                )
            })
            .collect();
        fold_checked(&mut b, &xy_terms, &xy_chain, &product);
        // P + N(s1)_i = N(t)_i + kappa q: the fold carries N(t)_i and the
        // kappa partials.
        let mut kq_terms = vec![nt.clone()];
        for jj in 0..16 {
            let partial = b.add_gate(
                &mask_of(&kappa[jj]),
                &constant_word(Q << jj),
                &zero,
                &(jj..jj + 16).collect::<Vec<_>>(),
            );
            kq_terms.push(partial);
        }
        fold_checked(&mut b, &kq_terms, &kq_chain, &identity);
        // The identity's own form: P + N(s1)_i equals the folded side.
        b.add_check3(&identity, &product, &ns1, &zero);
    }

    // The norm chain: the squares of the leaves, accumulated.
    let leaves: Vec<usize> = (0..n)
        .map(|i| leaf_word(&layout, 2) + i)
        .chain((0..n).map(|i| leaf_word(&layout, 3) + i))
        .collect();
    let mut acc = zero.clone();
    for (idx, v) in leaves.iter().enumerate() {
        let x = word_form(*v);
        let square = word_form(layout.squares() + idx);
        let sq_chain: Vec<WordForms> = (0..XY_CHAIN)
            .map(|slot| word_form(layout.chain_squares() + idx * XY_CHAIN + slot))
            .collect();
        let terms: Vec<WordForms> = (0..14)
            .map(|jj| {
                b.add_gate(
                    &mask_of(&x[jj]),
                    &shl_forms(&x, jj),
                    &zero,
                    &(jj..jj + 16).collect::<Vec<_>>(),
                )
            })
            .collect();
        fold_checked(&mut b, &terms, &sq_chain, &square);
        // acc + square = acc_next, the intermediate top-bit-checked.
        let acc_next = word_form(layout.norm_chain() + idx);
        b.add_check3(&acc_next, &acc, &square, &zero);
        range_check(&mut b, &acc_next, 31);
        acc = acc_next;
    }
    // The norm compare: acc + d = S, with d below 2^26.
    let d = word_form(layout.difference());
    b.add_check(&constant_word(norm_bound(log_ring) as u32), &acc, &d);
    range_check(&mut b, &d, 26);

    finish(layout.boundary_words(), b)
}

/// The word index of transform `k`'s coefficients (`0..4`: `h, t, s1, s2`).
fn leaf_word(layout: &Layout, k: usize) -> usize {
    match k {
        0 => layout.h(),
        1 => layout.t(),
        2 => layout.s1(),
        3 => layout.s2(),
        _ => unreachable!("four transforms"),
    }
}

/// The quotient side's terms: `q << j` masked by the committed quotient's
/// bit `j`, one AND word per bit, then the committed remainder.
fn quotient_terms(b: &mut Builder, quotient: &WordForms, remainder: &WordForms) -> Vec<WordForms> {
    let zero = constant_word(0);
    let mut terms = Vec::with_capacity(17);
    for jj in 0..16 {
        terms.push(b.add_gate(
            &mask_of(&quotient[jj]),
            &constant_word(Q << jj),
            &zero,
            &(jj..jj + 16).collect::<Vec<_>>(),
        ));
    }
    terms.push(remainder.clone());
    terms
}

/// The fold of a product's terms into its own word: the running sums land
/// on the chain's committed words, the final sum on `out`.
///
/// With `T` terms there are `T - 2` running sums — `T = 1` checks `out`
/// against the single term directly, `T = 2` against their sum.
fn fold_checked(b: &mut Builder, terms: &[WordForms], chain: &[WordForms], out: &WordForms) {
    let zero = constant_word(0);
    let t = terms.len();
    debug_assert!(chain.len() >= t.saturating_sub(2));
    match t {
        0 => b.add_zero_check(out),
        1 => b.add_check(out, &terms[0], &zero),
        2 => b.add_check(out, &terms[0], &terms[1]),
        _ => {
            b.add_check(&chain[0], &terms[0], &terms[1]);
            for k in 2..t - 1 {
                b.add_check3(&chain[k - 1], &chain[k - 2], &terms[k], &zero);
            }
            b.add_check3(out, &chain[t - 3], &terms[t - 1], &zero);
        }
    }
}

/// The shifted copy of a word's forms: bit `b` reads `b - j`, zero below.
fn shl_forms(x: &WordForms, j: usize) -> WordForms {
    std::array::from_fn(|bit| {
        if bit >= j {
            x[bit - j].clone()
        } else {
            Form::constant(false)
        }
    })
}

/// The word whose every bit is one form, the schoolbook partial's mask.
fn mask_of(form: &Form) -> WordForms {
    std::array::from_fn(|_| form.clone())
}

/// Zero-check the bits of `x` from `from` upward: a range check that
/// keeps the word below `2^from`.
fn range_check(b: &mut Builder, x: &WordForms, from: usize) {
    let masked: WordForms = std::array::from_fn(|bit| {
        if bit >= from {
            x[bit].clone()
        } else {
            Form::constant(false)
        }
    });
    b.add_zero_check(&masked);
}
