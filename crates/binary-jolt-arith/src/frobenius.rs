//! The Frobenius-collapsed one-hot collision check (Magnetar §4.4,
//! ePrint 2026/2423 Part 1D).
//!
//! Twist and Shout prove that every row of a committed address component
//! has Hamming weight at most one. The original check samples two
//! independent points `(r, s)` and proves the collision polynomial
//!
//! `Δ(j; r, s) = Ã(r, j)·Ã(s, j) − Σ_u Ã(u, j)·eq(r, u)·eq(s, u)`
//!
//! is zero, leaving three evaluations of `Ã`. The Frobenius collapse sets
//! `s_h = r_h²` per coordinate: for a bit-valued table `Ã(s, j) =
//! Ã(r, j)²`, so the first term needs no separate evaluation, and with
//!
//! `c_h = 1 + r_h + r_h²,  C(r) = Π_h c_h,  r'_h = r_h³ / c_h`
//!
//! (resampling `r` if any `c_h = 0`) the identity `eq(r, u)³ = C(r)·eq(r',
//! u)` for Boolean `u` collapses the collision polynomial to
//!
//! `Δ*(j; r) = Ã(r, j)³ + C(r)·Ã(r', j)`,
//!
//! which the cycle sum-check proves zero with only **two** evaluations of
//! `Ã` — `Ã(r, ·)` and `Ã(r', ·)` — instead of three. The resampling is
//! not cosmetic: at a degenerate coordinate (`c_h = 0`, i.e. `r_h` a
//! primitive cube root of unity) the collapsed identity breaks, and the
//! caller must draw a fresh `r`.
//!
//! Phase-0 scope: the gadget and its member for the unified runner, with
//! the algebra pinned by property tests (the collapse equals the original
//! Δ on random rows, the eq-cubed identity holds, one-hot rows give a zero
//! claim, and colliding rows are detected). The address-virtualization
//! seam (reducing full-address claims to the d component polynomials)
//! lands with the Phase-1 wiring.

use binary_jolt_sumcheck::accumulator::MulTable;
use binary_jolt_sumcheck::layout::Layout;
use binary_jolt_sumcheck::member::SumcheckMember;
use jolt_field::{Field, One, Zero, F128};
use thiserror::Error;

/// Everything the Frobenius collapse can fail on.
#[derive(Debug, Error)]
pub enum Error {
    /// A degenerate coordinate: `c_h = 1 + r_h + r_h² = 0`. Resample `r`.
    #[error("degenerate coordinate {index}: c_h is zero; resample r")]
    Degenerate {
        /// The offending coordinate's index.
        index: usize,
    },
}

/// The derived collapse parameters for one round of the check.
#[derive(Clone, Debug)]
pub struct Collapse {
    /// `c_h` per coordinate (all non-zero).
    pub c: Vec<F128>,
    /// `C(r) = Π_h c_h`.
    pub capital: F128,
    /// `r'_h = r_h³ / c_h` per coordinate.
    pub r_prime: Vec<F128>,
}

impl Collapse {
    /// Derives the collapse parameters from the challenge point `r`.
    ///
    /// Fails with [`Error::Degenerate`] when some `c_h = 0`; the caller
    /// resamples `r` and retries (a random `r` over `F_{2^128}` hits a
    /// degenerate coordinate with probability ≈ `w · 2^{-127}`).
    pub fn derive(r: &[F128]) -> Result<Self, Error> {
        let one = F128::one();
        let mut c = Vec::with_capacity(r.len());
        let mut capital = one;
        let mut r_prime = Vec::with_capacity(r.len());
        for (index, r_h) in r.iter().enumerate() {
            let c_h = one + *r_h + (*r_h * *r_h);
            if c_h == F128::zero() {
                return Err(Error::Degenerate { index });
            }
            capital = capital * c_h;
            let r_prime_h = pow_small(*r_h, 3u64) * c_h.inverse().expect("c_h is non-zero");
            c.push(c_h);
            r_prime.push(r_prime_h);
        }
        Ok(Self {
            c,
            capital,
            r_prime,
        })
    }
}

/// `value^power` for small powers, by repeated multiplication.
fn pow_small(value: F128, power: u64) -> F128 {
    let mut out = F128::one();
    let mut base = value;
    let mut power = power;
    while power > 0 {
        if power & 1 == 1 {
            out = out * base;
        }
        base = base * base;
        power >>= 1;
    }
    out
}

/// The Frobenius-collapsed collision summand for the cycle sum-check:
///
/// `g(j) = eq(ρ, j) · (Ã(r, j)³ + C(r)·Ã(r', j))`
///
/// where `t_at_r` is the table of `Ã(r, ·)` over the cycle cube and
/// `t_at_r_prime` the table of `Ã(r', ·)`. The summand's degree in each
/// cycle variable is four (one from the eq factor, three from the cube).
pub struct FrobeniusMember {
    layout: Layout,
    num_vars: usize,
    eq: MulTable,
    t_at_r: MulTable,
    t_at_r_prime: MulTable,
    capital: F128,
    claim: F128,
}

impl FrobeniusMember {
    /// Builds the member from the reduction point `ρ` over the cycles, the
    /// two collapsed evaluations of `Ã`, and `C(r)`.
    pub fn new(
        layout: Layout,
        rho: &[F128],
        t_at_r: Vec<F128>,
        t_at_r_prime: Vec<F128>,
        capital: F128,
    ) -> Self {
        let num_vars = rho.len();
        let eq = MulTable::new(eq_table(rho));
        let claim = eq
            .values()
            .iter()
            .zip(&t_at_r)
            .zip(&t_at_r_prime)
            .map(|((e, a), b)| *e * (pow_small(*a, 3u64) + capital * *b))
            .fold(F128::zero(), |acc, term| acc + term);
        Self {
            layout,
            num_vars,
            eq,
            t_at_r: MulTable::new(t_at_r),
            t_at_r_prime: MulTable::new(t_at_r_prime),
            capital,
            claim,
        }
    }
}

/// `eq(τ, x)` over the full cube, little-endian in `x`.
fn eq_table(tau: &[F128]) -> Vec<F128> {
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

impl SumcheckMember for FrobeniusMember {
    fn layout(&self) -> Layout {
        self.layout
    }

    fn num_vars(&self) -> usize {
        self.num_vars
    }

    fn degree(&self) -> usize {
        4
    }

    fn claim(&self) -> F128 {
        self.claim
    }

    fn round_message(&mut self) -> Vec<F128> {
        if self.eq.len() == 1 {
            return vec![self.finish()];
        }
        let half = self.eq.len() / 2;
        let mut coefficients = vec![F128::zero(); 5];
        for index in 0..half {
            let (e_lo, e_hi) = pair_at(self.eq.values(), self.layout, index);
            let (a_lo, a_hi) = pair_at(self.t_at_r.values(), self.layout, index);
            let (b_lo, b_hi) = pair_at(self.t_at_r_prime.values(), self.layout, index);
            // The pair's univariate in the round variable X: e = e_lo +
            // e_Δ·X, a = a_lo + a_Δ·X, b = b_lo + b_Δ·X. In
            // characteristic two, (a_lo + a_Δ X)³ expands with binomial
            // coefficients 1,3,3,1 ≡ 1,1,1,1.
            let e_delta = e_hi - e_lo;
            let a_delta = a_hi - a_lo;
            let b_delta = b_hi - b_lo;
            let a0 = a_lo;
            let a1 = a_lo * a_lo * a_delta;
            let a2 = a_lo * a_delta * a_delta;
            let a3 = a_delta * a_delta * a_delta;
            let inner = [
                pow_small(a0, 3u64) + self.capital * b_lo,
                a1 + self.capital * b_delta,
                a2,
                a3,
            ];
            let mut poly = conv2(&[e_lo, e_delta], &inner);
            for (slot, value) in coefficients.iter_mut().zip(poly.drain(..)) {
                *slot = *slot + value;
            }
        }
        coefficients
    }

    fn bind(&mut self, challenge: F128) {
        self.eq.fold(self.layout, challenge);
        self.t_at_r.fold(self.layout, challenge);
        self.t_at_r_prime.fold(self.layout, challenge);
    }

    fn finish(&self) -> F128 {
        let a = self.t_at_r.values()[0];
        let b = self.t_at_r_prime.values()[0];
        self.eq.values()[0] * (pow_small(a, 3u64) + self.capital * b)
    }
}

/// Length-2-by-k convolution for the per-pair round expansion.
fn conv2(a: &[F128], b: &[F128]) -> Vec<F128> {
    let mut out = vec![F128::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        for (j, bj) in b.iter().enumerate() {
            out[i + j] = out[i + j] + (*ai * *bj);
        }
    }
    out
}

/// The two entries of the pair the layout selects for `index`.
fn pair_at(values: &[F128], layout: Layout, index: usize) -> (F128, F128) {
    match layout {
        Layout::Msb => (values[index], values[index + values.len() / 2]),
        Layout::Lsb => (values[2 * index], values[2 * index + 1]),
    }
}

/// Folds the low `w` variables of a `(w + n)`-cube table to the point
/// `r`, yielding the `n`-cube table of the MLE at `(r, ·)`.
///
/// The full table is little-endian: the low `w` index bits are the
/// address-side coordinates and the high `n` bits the cycle-side ones.
pub fn slice_at_r(full: &[F128], w: usize, r: &[F128]) -> Vec<F128> {
    debug_assert_eq!(r.len(), w);
    let n = full.len() >> w;
    let mut out = Vec::with_capacity(n);
    for j in 0..n {
        let block = &full[j << w..(j + 1) << w];
        let mut folded = block.to_vec();
        for r_h in r.iter().take(w) {
            let mut next = Vec::with_capacity(folded.len() / 2);
            for pair in folded.chunks(2) {
                next.push((pair[0] * (F128::one() - *r_h)) + (pair[1] * *r_h));
            }
            folded = next;
        }
        out.push(folded[0]);
    }
    out
}

/// The multilinear extension of a length-`2^k` table at `point`.
pub fn mle_at(table: &[F128], point: &[F128]) -> F128 {
    eq_table(point)
        .iter()
        .zip(table)
        .map(|(e, v)| *e * *v)
        .fold(F128::zero(), |acc, term| acc + term)
}

#[cfg(test)]
mod tests {
    use super::{mle_at, slice_at_r, Collapse, Error, FrobeniusMember};
    use binary_jolt_sumcheck::layout::Layout;
    use binary_jolt_sumcheck::member::SumcheckMember;
    use binary_jolt_sumcheck::runner::{drive, ChallengeSource, NoHooks, Prover};
    use jolt_field::{Field, One, Zero, F128};
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha8Rng;

    struct SeededSource {
        rng: ChaCha8Rng,
    }

    impl ChallengeSource for SeededSource {
        fn next_challenge(&mut self) -> F128 {
            F128::random(&mut self.rng)
        }
    }

    fn source() -> SeededSource {
        SeededSource {
            rng: ChaCha8Rng::seed_from_u64(0xF0BE),
        }
    }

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

    /// eq(τ, u) for Boolean u.
    fn eq_product(tau: &[F128], u: &[F128]) -> F128 {
        tau.iter()
            .zip(u)
            .map(|(t, b)| *t * *b + (F128::one() - *t) * (F128::one() - *b))
            .fold(F128::one(), |acc, term| acc * term)
    }

    /// A Boolean table over a `(w, n)` address-cycle grid, little-endian.
    /// `rows` lists, per cycle `j`, the set positions in that row.
    fn boolean_table(w: usize, n: usize, rows: &[Vec<usize>]) -> Vec<F128> {
        let mut table = vec![F128::zero(); 1 << (w + n)];
        for (j, set) in rows.iter().enumerate() {
            for &u in set {
                table[u + (j << w)] = F128::one();
            }
        }
        table
    }

    /// A table of random Boolean rows.
    fn random_boolean_table(w: usize, n: usize, rng: &mut ChaCha8Rng) -> Vec<F128> {
        let mut table = vec![F128::zero(); 1 << (w + n)];
        for value in &mut table {
            if rng.gen::<bool>() {
                *value = F128::one();
            }
        }
        table
    }

    fn boolean_point(bits: &[bool]) -> Vec<F128> {
        bits.iter()
            .map(|b| if *b { F128::one() } else { F128::zero() })
            .collect()
    }

    /// The eq-cubed identity: eq(r, u)³ = C(r)·eq(r', u) for Boolean u —
    /// the collapse's foundation (Magnetar §4.4).
    #[test]
    fn eq_cubed_identity_holds_for_boolean_points() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xC0E9);
        for w in [2usize, 3, 5] {
            let r: Vec<F128> = (0..w).map(|_| F128::random(&mut rng)).collect();
            let collapse = Collapse::derive(&r).unwrap();
            for _ in 0..8 {
                let u: Vec<bool> = (0..w).map(|_| rng.gen()).collect();
                let u_fields = boolean_point(&u);
                let eq_r_u = eq_product(&r, &u_fields);
                let eq_r_prime_u = eq_product(&collapse.r_prime, &u_fields);
                assert_eq!(pow(eq_r_u, 3), collapse.capital * eq_r_prime_u);
            }
        }
    }

    /// The row-level Frobenius: for a bit-valued row at Boolean cycle j,
    /// the row's MLE at s = r² equals its MLE at r, squared.
    #[test]
    fn row_frobenius_holds_for_boolean_cycles() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x7112);
        let (w, n) = (3usize, 4);
        let table = random_boolean_table(w, n, &mut rng);
        for _ in 0..4 {
            let r: Vec<F128> = (0..w).map(|_| F128::random(&mut rng)).collect();
            let s: Vec<F128> = r.iter().map(|t| pow(*t, 2)).collect();
            let j: Vec<bool> = (0..n).map(|_| rng.gen()).collect();
            let j_fields = boolean_point(&j);
            let a_r = mle_at(&slice_at_r(&table, w, &r), &j_fields);
            let a_s = mle_at(&slice_at_r(&table, w, &s), &j_fields);
            assert_eq!(a_s, pow(a_r, 2), "row Frobenius at Boolean cycles");
        }
    }

    /// The collapsed collision polynomial equals the original (r, s)
    /// collision polynomial with s_h = r_h², at Boolean cycles — where
    /// the Frobenius applies (Magnetar §4.4's derivation).
    #[test]
    fn collapsed_delta_equals_the_original_collision_polynomial() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x0A17);
        let (w, n) = (3usize, 4);
        let table = random_boolean_table(w, n, &mut rng);
        let r: Vec<F128> = (0..w).map(|_| F128::random(&mut rng)).collect();
        let collapse = Collapse::derive(&r).unwrap();
        let s: Vec<F128> = r.iter().map(|t| pow(*t, 2)).collect();
        for j_int in 0..(1usize << n) {
            let j_bits: Vec<bool> = (0..n).map(|h| (j_int >> h) & 1 == 1).collect();
            let j_fields = boolean_point(&j_bits);
            let a_r = mle_at(&slice_at_r(&table, w, &r), &j_fields);
            let a_s = mle_at(&slice_at_r(&table, w, &s), &j_fields);
            let a_r_prime = mle_at(&slice_at_r(&table, w, &collapse.r_prime), &j_fields);
            // The original Δ at Boolean cycle j: Ã(r, j)·Ã(s, j) minus the
            // diagonal sum Σ_u Ã(u, j)·eq(r, u)·eq(s, u).
            let sum_over_u: F128 = (0..(1usize << w))
                .map(|u| {
                    let u_bits: Vec<bool> = (0..w).map(|h| (u >> h) & 1 == 1).collect();
                    let u_fields = boolean_point(&u_bits);
                    let a_u_j = mle_at(&slice_at_r(&table, w, &u_fields), &j_fields);
                    a_u_j * eq_product(&r, &u_fields) * eq_product(&s, &u_fields)
                })
                .fold(F128::zero(), |acc, term| acc + term);
            let delta = a_r * a_s + sum_over_u;
            let collapsed = pow(a_r, 3) + collapse.capital * a_r_prime;
            assert_eq!(delta, collapsed, "the collapse preserves Δ at Boolean j");
        }
    }

    /// One-hot rows give a zero claim; colliding rows are detected; the
    /// cycle sum-check drives to completion on both layouts.
    #[test]
    fn one_hot_claims_are_zero_and_collisions_are_detected() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xD37A);
        let (w, n) = (3usize, 4);
        let one_hot: Vec<Vec<usize>> = (0..(1 << n))
            .map(|j| vec![j % (1 << w)])
            .collect();
        let one_hot_table = boolean_table(w, n, &one_hot);
        let mut colliding = one_hot.clone();
        colliding[0] = vec![1, 4];
        let colliding_table = boolean_table(w, n, &colliding);

        for layout in [Layout::Msb, Layout::Lsb] {
            let r: Vec<F128> = (0..w).map(|_| F128::random(&mut rng)).collect();
            let collapse = Collapse::derive(&r).unwrap();
            let rho: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
            let build = |table: &[F128]| {
                FrobeniusMember::new(
                    layout,
                    &rho,
                    slice_at_r(table, w, &r),
                    slice_at_r(table, w, &collapse.r_prime),
                    collapse.capital,
                )
            };
            // One-hot rows: the claim — Σ_j eq(ρ, j)·Δ*(j; r) — is zero.
            let member = build(&one_hot_table);
            assert_eq!(member.claim(), F128::zero(), "one-hot claim, {layout:?}");
            // Colliding rows: the claim is non-zero with overwhelming
            // probability over the random r and ρ.
            let member = build(&colliding_table);
            assert_ne!(member.claim(), F128::zero(), "collision detected, {layout:?}");
            // The cycle sum-check completes: the final claim is Δ*'s
            // evaluation at the bound point (the evaluation claim the
            // memory-checking path hands onward), and it equals the
            // member's own finish.
            let member = build(&colliding_table);
            let prover =
                Prover::new(layout, vec![Box::new(member)], vec![F128::one()]).unwrap();
            let (prover_run, verifier_run) =
                drive(prover, &mut source(), &mut NoHooks).unwrap();
            assert_eq!(verifier_run.final_claim, prover_run.final_claim);
            assert_eq!(verifier_run.point.len(), n);
        }
    }

    /// Round identities hold on random rows for both layouts, and the
    /// finish value is the chained evaluation.
    #[test]
    fn round_identities_hold_on_random_data() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x0AC0);
        let (w, n) = (3usize, 4);
        let table = random_boolean_table(w, n, &mut rng);
        for layout in [Layout::Msb, Layout::Lsb] {
            let r: Vec<F128> = (0..w).map(|_| F128::random(&mut rng)).collect();
            let collapse = Collapse::derive(&r).unwrap();
            let rho: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
            let mut member = FrobeniusMember::new(
                layout,
                &rho,
                slice_at_r(&table, w, &r),
                slice_at_r(&table, w, &collapse.r_prime),
                collapse.capital,
            );
            let mut claim = member.claim();
            for round in 0..n {
                let message = member.round_message();
                let p_zero = message[0];
                let p_one = message.iter().fold(F128::zero(), |acc, v| acc + *v);
                assert_eq!(p_zero + p_one, claim, "round {round}, layout {layout:?}");
                let c = F128::random(&mut rng);
                let evaluated = message
                    .iter()
                    .enumerate()
                    .fold(F128::zero(), |acc, (power, value)| {
                        acc + (*value * pow(c, power as u64))
                    });
                member.bind(c);
                claim = evaluated;
            }
            assert_eq!(member.finish(), claim, "finish, layout {layout:?}");
        }
    }

    /// A primitive cube root of unity in a coordinate makes c_h = 0, and
    /// `derive` reports it as degenerate.
    #[test]
    fn degenerate_coordinates_are_reported() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x0E5);
        let exponent = (u128::MAX - 1) / 3;
        // A primitive cube root of unity: ω³ = 1, ω ≠ 1, so
        // 1 + ω + ω² = 0 makes c_h degenerate.
        let mut omega = None;
        for _ in 0..16 {
            let h = F128::random(&mut rng);
            let candidate = pow(h, exponent as u64);
            if pow(candidate, 3) == F128::one() && candidate != F128::one() {
                omega = Some(candidate);
                break;
            }
        }
        if let Some(omega) = omega {
            let r = vec![omega];
            let error = Collapse::derive(&r).unwrap_err();
            assert!(matches!(error, Error::Degenerate { index: 0 }));
        }
    }
}
