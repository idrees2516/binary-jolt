//! Falcon's small-prime ring arithmetic: the negacyclic NTT, the honest
//! reference, the statement's boundary layout and its instrumented trace.
//!
//! The reference works over `Z_q[x]/(x^N + 1)` with `q = 12289`, the
//! Falcon-512 modulus. The negacyclic NTT is the cyclic Cooley-Tukey
//! transform of the twisted polynomial `xhat_j = x_j * zeta^j`, with `zeta`
//! a primitive `2N`-th root of unity: evaluating the twist at the `N`-th
//! roots `omega^i` evaluates `x` at the odd powers `zeta^{2i+1}`, exactly
//! the roots of `x^N + 1`, so the pointwise product of two transforms is
//! the transform of the negacyclic convolution — the ring homomorphism the
//! verification identity rides.
//!
//! The statement is microlotus's: the public `h` and the hash-to-point
//! output `t`, the signature's committed half `s2`, the virtual half `s1`
//! with `s1 = t - h * s2` in the ring, and the norm bound
//! `||s||^2 = sum (s1_j^2 + s2_j^2) <= S`. The reference generates honest
//! statements with a seeded generator — the hash-to-point is a seeded
//! pseudo-random `t`, the Falcon sampler's place taken by the generator —
//! and [`verify`] checks a statement end to end in the clear.

use crate::params::{norm_bound, pow_mod, primitive_root, LOG_RING, Q};

/// The default ring's coefficient count, Falcon-512's `N`.
#[must_use]
pub fn ring_size() -> usize {
    1 << LOG_RING
}

/// The negacyclic NTT of `x` over `2^log_ring` coefficients: the twist
/// then the cyclic Cooley-Tukey transform, bit-reversed order — the order
/// every transform of the protocol shares, so the pointwise identities are
/// order-invariant.
#[must_use]
pub fn ntt(x: &[u32], log_ring: usize) -> Vec<u32> {
    let n = 1usize << log_ring;
    debug_assert_eq!(x.len(), n);
    let zeta = primitive_root(log_ring);
    let omega = (zeta * zeta) % Q;
    let mut z = 1u32;
    let mut a = Vec::with_capacity(n);
    for &v in x {
        a.push((v * z) % Q);
        z = (z * zeta) % Q;
    }
    let mut len = n / 2;
    while len >= 1 {
        let stride = n / (2 * len);
        let mut block = 0;
        while block < n {
            for j in 0..len {
                let i = block + j;
                let u = a[i];
                let v = a[i + len];
                a[i] = (u + v) % Q;
                let w = pow_mod(omega, ((j * stride) % n) as u32);
                a[i + len] = ((u + Q - v) % Q * w) % Q;
            }
            block += 2 * len;
        }
        len >>= 1;
    }
    a
}

/// The negacyclic convolution `x * y mod (x^N + 1, q)`, the reference the
/// NTT's homomorphism is tested against.
#[must_use]
pub fn negacyclic_convolution(x: &[u32], y: &[u32]) -> Vec<u32> {
    let n = x.len();
    let mut out = vec![0u32; n];
    for (i, &xi) in x.iter().enumerate() {
        for (j, &yj) in y.iter().enumerate() {
            let k = i + j;
            if k < n {
                out[k] = (out[k] + xi * yj) % Q;
            } else {
                let sub = (xi * yj) % Q;
                out[k - n] = (out[k - n] + Q - sub) % Q;
            }
        }
    }
    out
}

/// One Falcon verification statement: the public polynomials and the
/// signature's halves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalconStatement {
    /// The public key's polynomial `h`, `N` coefficients in `[0, q)`.
    pub h: Vec<u32>,
    /// The hash-to-point output `t`, the message digest's place.
    pub t: Vec<u32>,
    /// The signature's committed half `s2`.
    pub s2: Vec<u32>,
    /// The virtual half `s1 = t - h * s2`.
    pub s1: Vec<u32>,
}

impl FalconStatement {
    /// The ring's log degree.
    #[must_use]
    pub fn log_ring(&self) -> usize {
        self.h.len().trailing_zeros() as usize
    }
}

/// A seeded generator for honest statements, the sampler's place.
pub struct Generator(u64);

impl Generator {
    /// A generator with a seed.
    #[must_use]
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }

    /// An honest statement of a ring of `2^log_ring` coefficients: `s1` and
    /// `s2` from a small centered window so the norm bound holds, `h` and
    /// `t` uniform, `t = s1 + h * s2` recomputed through the negacyclic
    /// convolution.
    #[must_use]
    pub fn statement(&mut self, log_ring: usize) -> FalconStatement {
        let n = 1usize << log_ring;
        let h: Vec<u32> = (0..n).map(|_| (self.next() % Q as u64) as u32).collect();
        let s1: Vec<u32> = (0..n).map(|_| (self.next() & 0x7f) as u32).collect();
        let s2: Vec<u32> = (0..n).map(|_| (self.next() & 0x7f) as u32).collect();
        let conv = negacyclic_convolution(&h, &s2);
        let t: Vec<u32> = s1
            .iter()
            .zip(conv.iter())
            .map(|(a, b)| (a + b) % Q)
            .collect();
        FalconStatement { h, t, s2, s1 }
    }
}

/// Check a statement end to end in the clear: the ring identity in the NTT
/// domain and the norm bound.
#[must_use]
pub fn verify(statement: &FalconStatement) -> bool {
    let log_ring = statement.log_ring();
    let n = statement.h.len();
    let nh = ntt(&statement.h, log_ring);
    let ns1 = ntt(&statement.s1, log_ring);
    let ns2 = ntt(&statement.s2, log_ring);
    let nt = ntt(&statement.t, log_ring);
    for i in 0..n {
        let lhs = (u64::from(ns1[i]) + u64::from(nh[i]) * u64::from(ns2[i])) % Q as u64;
        if lhs != nt[i] as u64 {
            return false;
        }
    }
    let norm: u64 = statement
        .s1
        .iter()
        .chain(statement.s2.iter())
        .map(|&v| u64::from(v) * u64::from(v))
        .sum();
    norm <= norm_bound(log_ring)
}

/// The boundary layout of one statement's row: the word index of every
/// section, in the order the netlist and the witness agree on.
///
/// The sections, in order: the four coefficient vectors; the four twist
/// remainders; the Cooley-Tukey layers — `log_ring` layers of four
/// transforms; the twist products and quotients; the butterflies' even
/// sums, odd sums, pre-products, products and quotients; the pointwise
/// products, identity sums and corrections; the norm squares,
/// accumulators and difference; the running-sum chains of every product
/// — twelve slots per constant-twiddle fold, fifteen per quotient fold,
/// twelve per data-times-data fold; and the packed correction bits.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    /// The ring's log degree.
    pub log_ring: usize,
    /// The coefficient count `N`.
    pub n: usize,
    /// The butterfly count, `4 * (N/2) * log_ring`.
    pub butterflies: usize,
}

/// The slots of one fold of a product: the running sums before the
/// product's own word.
pub const X_CHAIN: usize = 12;
/// The slots of one fold of a quotient side.
pub const Q_CHAIN: usize = 15;
/// The slots of one fold of a data-times-data product.
pub const XY_CHAIN: usize = 12;

impl Layout {
    /// The layout of a ring of `2^log_ring` coefficients.
    #[must_use]
    pub fn new(log_ring: usize) -> Self {
        let n = 1 << log_ring;
        Self {
            log_ring,
            n,
            butterflies: 4 * (n / 2) * log_ring,
        }
    }

    /// The word index of `h`'s coefficients.
    #[must_use]
    pub fn h(&self) -> usize {
        0
    }

    /// The word index of `t`'s coefficients.
    #[must_use]
    pub fn t(&self) -> usize {
        self.n
    }

    /// The word index of `s1`'s coefficients.
    #[must_use]
    pub fn s1(&self) -> usize {
        2 * self.n
    }

    /// The word index of `s2`'s coefficients.
    #[must_use]
    pub fn s2(&self) -> usize {
        3 * self.n
    }

    /// The word index of the twist remainder of transform `k` (`0..4`:
    /// `h, t, s1, s2`).
    #[must_use]
    pub fn twist(&self, k: usize) -> usize {
        (4 + k) * self.n
    }

    /// The word index of Cooley-Tukey layer `ell` (`1..=log_ring`) of
    /// transform `k`.
    #[must_use]
    pub fn layer(&self, ell: usize, k: usize) -> usize {
        (8 + 4 * (ell - 1) + k) * self.n
    }

    /// The word index of the twist products `s`.
    #[must_use]
    pub fn twist_products(&self) -> usize {
        (8 + 4 * self.log_ring) * self.n
    }

    /// The word index of the twist quotients `k`.
    #[must_use]
    pub fn twist_quotients(&self) -> usize {
        self.twist_products() + 4 * self.n
    }

    /// The word index of the butterflies' even sums `a + b`.
    #[must_use]
    pub fn bfly_sums(&self) -> usize {
        self.twist_quotients() + 4 * self.n
    }

    /// The word index of the butterflies' odd sums `a + q`.
    #[must_use]
    pub fn bfly_odd_sums(&self) -> usize {
        self.bfly_sums() + self.butterflies
    }

    /// The word index of the butterflies' odd pre-products `w`.
    #[must_use]
    pub fn bfly_w(&self) -> usize {
        self.bfly_odd_sums() + self.butterflies
    }

    /// The word index of the butterflies' products.
    #[must_use]
    pub fn bfly_products(&self) -> usize {
        self.bfly_w() + self.butterflies
    }

    /// The word index of the butterflies' quotients.
    #[must_use]
    pub fn bfly_quotients(&self) -> usize {
        self.bfly_products() + self.butterflies
    }

    /// The word index of the pointwise products `P`.
    #[must_use]
    pub fn products(&self) -> usize {
        self.bfly_quotients() + self.butterflies
    }

    /// The word index of the pointwise identity sums.
    #[must_use]
    pub fn identity(&self) -> usize {
        self.products() + self.n
    }

    /// The word index of the pointwise corrections `kappa`.
    #[must_use]
    pub fn kappas(&self) -> usize {
        self.identity() + self.n
    }

    /// The word index of the norm squares.
    #[must_use]
    pub fn squares(&self) -> usize {
        self.kappas() + self.n
    }

    /// The word index of the norm accumulators.
    #[must_use]
    pub fn norm_chain(&self) -> usize {
        self.squares() + 2 * self.n
    }

    /// The word index of the norm compare's difference.
    #[must_use]
    pub fn difference(&self) -> usize {
        self.norm_chain() + 2 * self.n
    }

    /// The word index of the twist folds' running sums.
    #[must_use]
    pub fn chain_twist(&self) -> usize {
        self.difference() + 1
    }

    /// The word index of the butterfly folds' running sums.
    #[must_use]
    pub fn chain_bfly(&self) -> usize {
        self.chain_twist() + 4 * self.n * (X_CHAIN + Q_CHAIN)
    }

    /// The word index of the pointwise folds' running sums.
    #[must_use]
    pub fn chain_pointwise(&self) -> usize {
        self.chain_bfly() + self.butterflies * (X_CHAIN + Q_CHAIN)
    }

    /// The word index of the square folds' running sums.
    #[must_use]
    pub fn chain_squares(&self) -> usize {
        self.chain_pointwise() + self.n * (XY_CHAIN + Q_CHAIN)
    }

    /// The word index of the packed correction bits.
    #[must_use]
    pub fn hints(&self) -> usize {
        self.chain_squares() + 2 * self.n * XY_CHAIN
    }

    /// The boundary word count of one statement's row.
    #[must_use]
    pub fn boundary_words(&self) -> usize {
        self.hints() + self.butterflies.div_ceil(32)
    }

    /// The hint word and bit of butterfly `b`'s correction bit.
    #[must_use]
    pub fn hint_at(&self, b: usize) -> (usize, usize) {
        (self.hints() + b / 32, b % 32)
    }
}

/// The honest trace of one statement: every committed sequence the netlist
/// checks, in the layout's order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// The four coefficient vectors.
    pub coefficients: [Vec<u32>; 4],
    /// The four twist remainders `xhat_j`.
    pub twists: [Vec<u32>; 4],
    /// The twist products `s = x_j * zeta^j`.
    pub twist_products: [Vec<u32>; 4],
    /// The twist quotients `k = s / q`.
    pub twist_quotients: [Vec<u32>; 4],
    /// The twist folds' running sums, per coefficient: `[x-chain, q-chain]`.
    pub twist_chains: [[Vec<Vec<u32>>; 2]; 4],
    /// The Cooley-Tukey layers: `log_ring` layers, each four transforms of
    /// `N` words.
    pub layers: Vec<[Vec<u32>; 4]>,
    /// The butterflies' even sums `a + b`, in the netlist's order.
    pub bfly_sums: Vec<u32>,
    /// The butterflies' odd sums `a + q`, in the netlist's order.
    pub bfly_odd_sums: Vec<u32>,
    /// The butterflies' odd pre-products `w = a + q - b`.
    pub bfly_w: Vec<u32>,
    /// The butterflies' products.
    pub bfly_products: Vec<u32>,
    /// The butterflies' quotients.
    pub bfly_quotients: Vec<u32>,
    /// The butterflies' fold running sums: `[x-chain, q-chain]` each.
    pub bfly_chains: Vec<[Vec<u32>; 2]>,
    /// The butterflies' correction bits, packed 32 per word.
    pub hints: Vec<u32>,
    /// The pointwise products `P_i`.
    pub products: Vec<u32>,
    /// The pointwise identity sums `P_i + N(s1)_i`.
    pub identity_sums: Vec<u32>,
    /// The pointwise corrections `kappa_i`.
    pub kappas: Vec<u32>,
    /// The pointwise folds' running sums: `[xy-chain, kq-chain]` each.
    pub pointwise_chains: Vec<[Vec<u32>; 2]>,
    /// The norm squares.
    pub squares: Vec<u32>,
    /// The square folds' running sums, one vector per square.
    pub square_chains: Vec<Vec<u32>>,
    /// The norm accumulators, after each square is added.
    pub norm_chain: Vec<u32>,
    /// The norm compare's difference `d = S - sum`.
    pub difference: u32,
}

/// The running sums of a fold of `terms`: the prefix sums after each
/// addition but the last, which lands on the product's own word.
#[must_use]
pub fn fold_chain(terms: &[u64]) -> Vec<u32> {
    if terms.len() < 2 {
        return Vec::new();
    }
    let mut sums = Vec::with_capacity(terms.len() - 2);
    let mut acc = terms[0];
    for (k, term) in terms.iter().skip(1).enumerate() {
        acc += *term;
        // Keep r_k for k < T - 1: the final sum is the product's word.
        if k + 2 < terms.len() {
            sums.push(acc as u32);
        }
    }
    sums
}

/// The honest trace of one statement: run the protocol's arithmetic with
/// every intermediate recorded.
#[must_use]
pub fn trace(statement: &FalconStatement) -> Trace {
    let log_ring = statement.log_ring();
    let n = statement.h.len();
    let zeta = primitive_root(log_ring);
    let omega = (zeta * zeta) % Q;
    let inputs = [&statement.h, &statement.t, &statement.s1, &statement.s2];

    // The twists, their products, quotients and fold chains.
    let mut twists = Vec::new();
    let mut twist_products = Vec::new();
    let mut twist_quotients = Vec::new();
    let mut twist_chains = Vec::new();
    for input in inputs {
        let mut z = 1u32;
        let mut hat = Vec::with_capacity(n);
        let mut prods = Vec::with_capacity(n);
        let mut quots = Vec::with_capacity(n);
        let mut x_chains = Vec::new();
        let mut q_chains = Vec::new();
        for &v in input.iter() {
            // The x-side terms: the coefficient shifted by the constant's
            // set bits; the q-side terms: the quotient's partials and the
            // remainder.
            let mut x_terms = Vec::new();
            for j in 0..15 {
                if (z >> j) & 1 == 1 {
                    x_terms.push(u64::from(v) << j);
                }
            }
            let s = u64::from(v) * u64::from(z);
            let k = s / Q as u64;
            let r = s % Q as u64;
            let mut q_terms = Vec::new();
            for j in 0..16 {
                q_terms.push(if (k >> j) & 1 == 1 {
                    (Q as u64) << j
                } else {
                    0
                });
            }
            q_terms.push(r);
            x_chains.push(fold_chain(&x_terms));
            q_chains.push(fold_chain(&q_terms));
            prods.push(s as u32);
            quots.push(k as u32);
            hat.push(r as u32);
            z = (z * zeta) % Q;
        }
        twists.push(hat);
        twist_products.push(prods);
        twist_quotients.push(quots);
        twist_chains.push([x_chains, q_chains]);
    }

    // The Cooley-Tukey layers with the butterfly bookkeeping.
    let mut layers = Vec::new();
    let mut bfly_sums = Vec::new();
    let mut bfly_odd_sums = Vec::new();
    let mut bfly_w = Vec::new();
    let mut bfly_products = Vec::new();
    let mut bfly_quotients = Vec::new();
    let mut bfly_chains = Vec::new();
    let mut hint_bits = Vec::new();
    let mut currents: Vec<Vec<u32>> = twists.clone();
    let mut len = n / 2;
    while len >= 1 {
        let stride = n / (2 * len);
        for k in 0..4 {
            let mut a = std::mem::take(&mut currents[k]);
            let mut block = 0;
            while block < n {
                for j in 0..len {
                    let i = block + j;
                    let u = a[i];
                    let v = a[i + len];
                    // The even side: t_e = u + v - eps q.
                    let eps = u + v >= Q;
                    hint_bits.push(u32::from(eps));
                    bfly_sums.push(u + v);
                    a[i] = (u + v) % Q;
                    // The odd side: w = u + q - v, then o = w * tw mod q.
                    bfly_odd_sums.push(u + Q);
                    let w = u + Q - v;
                    bfly_w.push(w);
                    let tw = pow_mod(omega, ((j * stride) % n) as u32);
                    let s = u64::from(w) * u64::from(tw);
                    let kk = s / Q as u64;
                    let o = s % Q as u64;
                    let mut x_terms = Vec::new();
                    for jj in 0..15 {
                        if (tw >> jj) & 1 == 1 {
                            x_terms.push(u64::from(w) << jj);
                        }
                    }
                    let mut q_terms = Vec::new();
                    for jj in 0..16 {
                        q_terms.push(if (kk >> jj) & 1 == 1 {
                            (Q as u64) << jj
                        } else {
                            0
                        });
                    }
                    q_terms.push(o);
                    bfly_chains.push([fold_chain(&x_terms), fold_chain(&q_terms)]);
                    bfly_products.push(s as u32);
                    bfly_quotients.push(kk as u32);
                    a[i + len] = o as u32;
                }
                block += 2 * len;
            }
            currents[k] = a;
        }
        let mut per: [Vec<u32>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for (k, slot) in per.iter_mut().enumerate() {
            *slot = currents[k].clone();
        }
        layers.push(per);
        len >>= 1;
    }

    // The pointwise checks on the final layers.
    let finals: Vec<Vec<u32>> = layers.last().expect("at least one layer").to_vec();
    let mut products = Vec::with_capacity(n);
    let mut identity_sums = Vec::with_capacity(n);
    let mut kappas = Vec::with_capacity(n);
    let mut pointwise_chains = Vec::new();
    for i in 0..n {
        let p = u64::from(finals[0][i]) * u64::from(finals[3][i]);
        let sum = p + u64::from(finals[2][i]);
        let kappa = (sum - u64::from(finals[1][i])) / Q as u64;
        // The xy-chain terms: H shifted by every s2 bit, zero when unset.
        let mut xy_terms = Vec::new();
        for j in 0..14 {
            xy_terms.push(if (finals[3][i] >> j) & 1 == 1 {
                u64::from(finals[0][i]) << j
            } else {
                0
            });
        }
        // The kq-chain terms: N(t)_i, then every kappa bit's partial.
        let mut kq_terms = vec![u64::from(finals[1][i])];
        for j in 0..16 {
            kq_terms.push(if (kappa >> j) & 1 == 1 {
                (Q as u64) << j
            } else {
                0
            });
        }
        pointwise_chains.push([fold_chain(&xy_terms), fold_chain(&kq_terms)]);
        products.push(p as u32);
        identity_sums.push(sum as u32);
        kappas.push(kappa as u32);
    }

    // The norm chain: the squares of the leaves, accumulated.
    let mut squares = Vec::new();
    let mut square_chains = Vec::new();
    let mut norm_chain = Vec::with_capacity(2 * n);
    let mut acc = 0u64;
    for v in statement.s1.iter().chain(statement.s2.iter()) {
        let sq = u64::from(*v) * u64::from(*v);
        let mut terms = Vec::new();
        for j in 0..14 {
            terms.push(if (*v >> j) & 1 == 1 {
                u64::from(*v) << j
            } else {
                0
            });
        }
        square_chains.push(fold_chain(&terms));
        squares.push(sq as u32);
        acc += sq;
        norm_chain.push(acc as u32);
    }
    let difference = (norm_bound(log_ring) - acc) as u32;

    // The packed hints.
    let mut hints = vec![0u32; hint_bits.len().div_ceil(32)];
    for (k, bit) in hint_bits.iter().enumerate() {
        hints[k / 32] |= bit << (k % 32);
    }

    Trace {
        coefficients: [
            statement.h.clone(),
            statement.t.clone(),
            statement.s1.clone(),
            statement.s2.clone(),
        ],
        twists: twists.try_into().expect("four twists"),
        twist_products: twist_products.try_into().expect("four"),
        twist_quotients: twist_quotients.try_into().expect("four"),
        twist_chains: twist_chains.try_into().expect("four"),
        layers,
        bfly_sums,
        bfly_odd_sums,
        bfly_w,
        bfly_products,
        bfly_quotients,
        bfly_chains,
        hints,
        products,
        identity_sums,
        kappas,
        pointwise_chains,
        squares,
        square_chains,
        norm_chain,
        difference,
    }
}
