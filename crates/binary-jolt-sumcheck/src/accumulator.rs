//! The fused eq-times-table fold: the runner's Phase-0 kernel.
//!
//! [`EqMulMember`] is the concrete member behind the classic sum-check
//! shapes this protocol stack runs: a summand `g(x) = eq(τ, x) · ∏_j
//! T_j(x)` over the Boolean cube. One table is the Spartan-style witness
//! read; two tables give the GKR gate product `wire_a · wire_b`; the eq
//! factor is the reduction's random point. Every round the kernel scans
//! the live halves once and emits the round polynomial from per-pair
//! univariate expansions, then folds the challenge into all tables with
//! one pass. The pairing rule is the only layout-dependent part: MSB
//! pairs `(i, i + half)`, LSB pairs `(2i, 2i + 1)`.
//!
//! Phase-1 optimization (not Phase-0 scope): members of one batched run
//! see identical challenges, so the folded table state can be shared and
//! the per-member scans fused into a single pass per round. The member API
//! is the seam that swap happens behind.

use crate::layout::Layout;
use crate::member::SumcheckMember;
use jolt_field::{One, Zero, F128};

/// A table of field elements over the remaining cube, with the two
/// layout-parameterized folds.
///
/// The invariant through a run: `values` has length `2^k` where `k` is the
/// number of unbound variables, and it equals the table's multilinear
/// extension evaluated at the bound prefix.
#[derive(Clone, Debug)]
pub struct MulTable {
    values: Vec<F128>,
}

impl MulTable {
    /// A table of the given cube values; the length must be a power of two.
    pub fn new(values: Vec<F128>) -> Self {
        assert!(values.len().is_power_of_two(), "table length must be 2^k");
        Self { values }
    }

    /// Number of live entries (the remaining cube).
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether the table has collapsed to the empty edge case.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The live values.
    pub fn values(&self) -> &[F128] {
        &self.values
    }

    /// Bind the MSB-order variable: pairs `(i, i + half)` combine as
    /// `(1 - c) · lo + c · hi`.
    pub fn fold_msb(&mut self, challenge: F128) {
        let half = self.values.len() / 2;
        let hi = self.values.split_off(half);
        for (lo, hi) in self.values.iter_mut().zip(hi) {
            *lo = (*lo * (F128::one() - challenge)) + (hi * challenge);
        }
    }

    /// Bind the LSB-order variable: adjacent pairs `(2i, 2i + 1)` combine
    /// as `(1 - c) · even + c · odd`.
    pub fn fold_lsb(&mut self, challenge: F128) {
        let mut folded = Vec::with_capacity(self.values.len() / 2);
        for pair in self.values.chunks(2) {
            folded.push((pair[0] * (F128::one() - challenge)) + (pair[1] * challenge));
        }
        self.values = folded;
    }

    /// Fold one round under the given layout.
    pub fn fold(&mut self, layout: Layout, challenge: F128) {
        match layout {
            Layout::Msb => self.fold_msb(challenge),
            Layout::Lsb => self.fold_lsb(challenge),
        }
    }
}

/// The eq table `eq(τ, x)` over the full `2^n` cube, little-endian in `x`.
pub fn eq_table(tau: &[F128]) -> Vec<F128> {
    let one = F128::one();
    let mut eq = vec![one];
    for tau_j in tau {
        let mut next = Vec::with_capacity(eq.len() * 2);
        for value in &eq {
            next.push(*value * (one - *tau_j));
        }
        for value in &eq {
            next.push(*value * *tau_j);
        }
        eq = next;
    }
    eq
}

/// `eq(τ, point) = Π_j eq(τ_j, point_j)`, the multilinear equality factor
/// evaluated directly.
pub fn eq_eval(tau: &[F128], point: &[F128]) -> F128 {
    let one = F128::one();
    tau.iter()
        .zip(point)
        .map(|(t, p)| *t * *p + (one - *t) * (one - *p))
        .fold(F128::one(), |acc, term| acc * term)
}

/// Small dense polynomial convolution for the per-pair round expansions.
fn conv(a: &[F128], b: &[F128]) -> Vec<F128> {
    let mut out = vec![F128::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        for (j, bj) in b.iter().enumerate() {
            out[i + j] = out[i + j] + (*ai * *bj);
        }
    }
    out
}

/// A summand `g(x) = eq(τ, x) · ∏_j T_j(x)` over the `2^n` Boolean cube.
///
/// `tables` must all have the same power-of-two length `2^n` as the number
/// of `τ` coordinates; the degree of the summand in each variable is
/// `tables.len() + 1`.
pub struct EqMulMember {
    layout: Layout,
    num_vars: usize,
    eq: MulTable,
    tables: Vec<MulTable>,
    claim: F128,
}

impl EqMulMember {
    /// Builds the member from the reduction point `τ` and the product's
    /// tables.
    pub fn new(layout: Layout, tau: &[F128], tables: Vec<Vec<F128>>) -> Self {
        let num_vars = tau.len();
        let eq = MulTable::new(eq_table(tau));
        let tables: Vec<MulTable> = tables
            .into_iter()
            .map(MulTable::new)
            .collect::<Vec<_>>();
        let claim = eq
            .values()
            .iter()
            .zip(multi_product(tables.iter().map(|table| table.values())))
            .fold(F128::zero(), |acc, (e, prod)| acc + (*e * prod));
        Self {
            layout,
            num_vars,
            eq,
            tables,
            claim,
        }
    }
}

/// Iterator over the pointwise product of several equal-length tables.
struct MultiProduct<'a> {
    tables: Vec<std::slice::Iter<'a, F128>>,
}

impl<'a> Iterator for MultiProduct<'a> {
    type Item = F128;

    fn next(&mut self) -> Option<Self::Item> {
        let mut product = F128::one();
        for table in &mut self.tables {
            let value = table.next()?;
            product = product * *value;
        }
        Some(product)
    }
}

/// Pointwise products across `tables`, one entry per cube index.
fn multi_product<'a>(tables: impl IntoIterator<Item = &'a [F128]>) -> MultiProduct<'a> {
    MultiProduct {
        tables: tables.into_iter().map(<[F128]>::iter).collect(),
    }
}

impl SumcheckMember for EqMulMember {
    fn layout(&self) -> Layout {
        self.layout
    }

    fn num_vars(&self) -> usize {
        self.num_vars
    }

    fn degree(&self) -> usize {
        self.tables.len() + 1
    }

    fn claim(&self) -> F128 {
        self.claim
    }

    fn round_message(&mut self) -> Vec<F128> {
        if self.eq.len() == 1 {
            return vec![self.finish()];
        }
        let half = self.eq.len() / 2;
        // Per-pair univariate in the round variable X: the pair's two
        // evaluations become (lo + delta * X); the round polynomial is the
        // convolution of the eq pair and every table pair, summed over
        // pairs.
        let mut coefficients = vec![F128::zero(); self.degree() + 1];
        for index in 0..half {
            let (eq_lo, eq_hi) = pair_at(self.eq.values(), self.layout, index);
            let eq_delta = eq_hi - eq_lo;
            let mut poly = vec![eq_lo, eq_delta];
            for table in &self.tables {
                let (lo, hi) = pair_at(table.values(), self.layout, index);
                poly = conv(&poly, &[lo, hi - lo]);
            }
            for (slot, value) in coefficients.iter_mut().zip(poly) {
                *slot = *slot + value;
            }
        }
        coefficients
    }

    fn bind(&mut self, challenge: F128) {
        self.eq.fold(self.layout, challenge);
        for table in &mut self.tables {
            table.fold(self.layout, challenge);
        }
    }

    fn finish(&self) -> F128 {
        let mut product = self.eq.values()[0];
        for table in &self.tables {
            product = product * table.values()[0];
        }
        product
    }
}

/// The two entries of the pair the layout selects for `index`, as
/// `(lo, hi)` in binding order.
fn pair_at(values: &[F128], layout: Layout, index: usize) -> (F128, F128) {
    match layout {
        Layout::Msb => (values[index], values[index + values.len() / 2]),
        Layout::Lsb => (values[2 * index], values[2 * index + 1]),
    }
}

#[cfg(test)]
mod tests {
    use super::{eq_table, EqMulMember};
    use crate::layout::Layout;
    use crate::member::SumcheckMember;
    use jolt_field::{Field, One, Zero, F128};
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    fn pow(value: F128, mut power: u64) -> F128 {
        let mut out = F128::one();
        let mut base = value;
        while power > 0 {
            if power & 1 == 1 {
                out = out * base;
            }
            base = base * base;
            power >>= 1;
        }
        out
    }

    /// White-box: both layouts satisfy every round identity on random data,
    /// and the final value is eq(tau, bound) * T(bound).
    #[test]
    fn round_identities_hold_on_random_data() {
        for layout in [Layout::Msb, Layout::Lsb] {
            let n = 3;
            let mut rng = ChaCha8Rng::seed_from_u64(0x0AC0);
            let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
            let table: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
            let mut member = EqMulMember::new(layout, &tau, vec![table.clone()]);

            let mut claim = member.claim();
            let eq = eq_table(&tau);
            let expected: F128 = eq
                .iter()
                .zip(&table)
                .map(|(e, t)| *e * *t)
                .fold(F128::zero(), |a, b| a + b);
            assert_eq!(claim, expected);

            let mut bound: Vec<F128> = Vec::new();
            for round in 0..n {
                let message = member.round_message();
                let p_zero = message[0];
                let p_one = message.iter().fold(F128::zero(), |acc, v| acc + *v);
                assert_eq!(
                    p_zero + p_one,
                    claim,
                    "round {round} identity, layout {layout:?}"
                );
                let c = F128::random(&mut rng);
                let evaluated = message
                    .iter()
                    .enumerate()
                    .fold(F128::zero(), |acc, (power, value)| {
                        acc + (*value * pow(c, power as u64))
                    });
                member.bind(c);
                bound.push(c);
                claim = evaluated;
            }
            let finish = member.finish();
            assert_eq!(finish, claim, "finish, layout {layout:?}");
            // The bound point in natural variable order, per the layout.
            // finish = eq(tau, point) · T(point): the eq factor at the
            // reduction point times the table's MLE at the bound point.
            let point = layout.point(&bound);
            let table_at_point = eq_table(&point)
                .iter()
                .zip(&table)
                .map(|(e, t)| *e * *t)
                .fold(F128::zero(), |a, b| a + b);
            let expected_finish = super::eq_eval(&tau, &point) * table_at_point;
            assert_eq!(
                finish,
                expected_finish,
                "finish equals eq(tau, point) times the table MLE, layout {layout:?}"
            );
        }
    }
}

#[cfg(test)]
mod message_probe {
    use super::{eq_table, EqMulMember};
    use crate::layout::Layout;
    use crate::member::SumcheckMember;
    use jolt_field::{Field, One, Zero, F128};
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    /// Hand-rolled round-0 message from the raw tables, MSB pairing:
    /// pairs (i, i + len/2), affine factors, explicit 3-term expansion.
    #[test]
    fn round0_message_matches_manual_computation() {
        let layout = Layout::Msb;
        let n = 3;
        let mut rng = ChaCha8Rng::seed_from_u64(0x0AC0);
        let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
        let table: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let mut member = EqMulMember::new(layout, &tau, vec![table.clone()]);

        let eq = eq_table(&tau);
        let len = eq.len();
        let half = len / 2;
        let mut a0 = F128::zero();
        let mut a1 = F128::zero();
        let mut a2 = F128::zero();
        for i in 0..half {
            let e_lo = eq[i];
            let e_hi = eq[i + half];
            let t_lo = table[i];
            let t_hi = table[i + half];
            a0 = a0 + e_lo * t_lo;
            a1 = a1 + e_lo * (t_hi + t_lo) + (e_hi + e_lo) * t_lo;
            a2 = a2 + (e_hi + e_lo) * (t_hi + t_lo);
        }
        let message = member.round_message();
        assert_eq!(message, vec![a0, a1, a2], "manual round-0 message");
    }
}

#[cfg(test)]
mod fold_probe {
    use super::{eq_table, EqMulMember, MulTable};
    use crate::layout::Layout;
    use crate::member::SumcheckMember;
    use jolt_field::{Field, One, Zero, F128};
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    /// One explicit round: bind with c, compare the folded tables against
    /// the manual fold, and check P_0(c) == the post-bind dot product.
    #[test]
    fn one_explicit_round() {
        let layout = Layout::Msb;
        let n = 2;
        let mut rng = ChaCha8Rng::seed_from_u64(0x0AC0);
        let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
        let table: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let mut member = EqMulMember::new(layout, &tau, vec![table.clone()]);
        let m0 = member.round_message();
        let c = F128::random(&mut rng);
        // Explicit P_0(c).
        let p_at_c = m0[0] + m0[1] * c + m0[2] * c * c;
        // Manual fold from the raw tables.
        let half = table.len() / 2;
        let manual_eq: Vec<F128> = (0..half)
            .map(|i| eq_table(&tau)[i] * (F128::one() - c) + eq_table(&tau)[i + half] * c)
            .collect();
        let manual_t: Vec<F128> = (0..half)
            .map(|i| table[i] * (F128::one() - c) + table[i + half] * c)
            .collect();
        member.bind(c);
        assert_eq!(member.eq.values(), &manual_eq[..], "folded eq matches manual");
        assert_eq!(member.tables[0].values(), &manual_t[..], "folded T matches manual");
        // Post-bind dot product vs P_0(c).
        let s_direct: F128 = manual_eq
            .iter()
            .zip(&manual_t)
            .map(|(e, t)| *e * *t)
            .fold(F128::zero(), |acc, v| acc + v);
        assert_eq!(p_at_c, s_direct, "P_0(c) equals the post-bind dot product");
    }
}

#[cfg(test)]
mod two_round_probe {
    use super::{eq_table, EqMulMember};
    use crate::layout::Layout;
    use crate::member::SumcheckMember;
    use jolt_field::{Field, One, Zero, F128};
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    /// n=3, two explicit rounds: every intermediate checked manually.
    #[test]
    fn two_explicit_rounds() {
        let layout = Layout::Msb;
        let n = 3;
        let mut rng = ChaCha8Rng::seed_from_u64(0x0AC0);
        let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
        let table: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let mut member = EqMulMember::new(layout, &tau, vec![table.clone()]);
        let m0 = member.round_message();
        let c0 = F128::random(&mut rng);
        let p0_at_c0 = m0[0] + m0[1] * c0 + m0[2] * c0 * c0;
        member.bind(c0);
        let s1: F128 = member
            .eq
            .values()
            .iter()
            .zip(member.tables[0].values())
            .map(|(e, t)| *e * *t)
            .fold(F128::zero(), |acc, v| acc + v);
        assert_eq!(p0_at_c0, s1, "P0(c0) == post-round-0 dot product");
        // Round 1: message, identity vs s1, bind, post-bind dot product.
        let m1 = member.round_message();
        let p1_zero_plus_one = m1[0] + m1.iter().fold(F128::zero(), |acc, v| acc + *v);
        assert_eq!(p1_zero_plus_one, s1, "round-1 identity vs P0(c0)");
        let c1 = F128::random(&mut rng);
        let p1_at_c1 = m1[0] + m1[1] * c1 + m1[2] * c1 * c1;
        member.bind(c1);
        let s2: F128 = member
            .eq
            .values()
            .iter()
            .zip(member.tables[0].values())
            .map(|(e, t)| *e * *t)
            .fold(F128::zero(), |acc, v| acc + v);
        assert_eq!(p1_at_c1, s2, "P1(c1) == post-round-1 dot product");
    }
}

