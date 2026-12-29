// Adapted from leanEthereum/leanVM at 5bd58de3; includes dd51f0f5, 3a311696, 28dcbbcb.
// SPDX-License-Identifier: MIT OR Apache-2.0
//! The field in the power basis of a challenge `s`: an element is its 128 coefficients on
//! `1, s, ..., s^127`, and a product is a carry-less one reduced modulo the minimal polynomial
//! of `s`.
//!
//! The rounds after the bit-level ones stay in this basis. Their tables come out of carry-less
//! sums already in it, and moving every entry to the standard basis would cost more than
//! reducing by a dense modulus does.
//!
//! A table row is laid out by word: word `k` of entry `j` at `k * width + j`.

use crate::keccak::BITS;
use crate::primitives::packed::gf2_64::mul_wide;
use crate::primitives::packed::FIELD_WORDS;
use crate::F128;
use jolt_field::{Field, One, Ring, Zero};
#[cfg(target_arch = "x86_64")]
use std::arch::is_x86_feature_detected as has;

use crate::basis::{PolyEval, PowerBasis};

pub type Element = [u64; FIELD_WORDS];

const KECCAK_ROWS: usize = 5;
const LANE_BITS: usize = 64;
const DICKSON_WIDTH: usize = KECCAK_ROWS * LANE_BITS;
const _: () = assert!(5 * DICKSON_WIDTH == BITS);

/// Use the SIMD kernel when a register divides the run or row exactly.
macro_rules! row_kernel {
    ($width:expr, $kernel:ident($($arg:expr),*), $portable:expr) => {
        cfg_select! {
            target_arch = "x86_64" => {
                if $width.is_multiple_of(8) && has!("avx512f") && has!("vpclmulqdq") {
                    // SAFETY: the caller bounds all rows. Each run contains full registers.
                    #[expect(unsafe_code, reason = "checked AVX-512F, VPCLMULQDQ and row bounds")]
                    unsafe { x86::avx512::$kernel($($arg),*) }
                } else if $width.is_multiple_of(4) && has!("avx2") && has!("pclmulqdq") {
                    // SAFETY: the caller bounds all rows. Each run contains full registers.
                    #[expect(unsafe_code, reason = "checked AVX2, PCLMULQDQ and row bounds")]
                    unsafe { x86::avx2::$kernel($($arg),*) }
                } else {
                    $portable
                }
            }
            all(target_arch = "aarch64", target_feature = "aes") => {
                if $width.is_multiple_of(2) {
                    // SAFETY: the feature is enabled at compile time, and the caller bounds every row.
                    #[expect(unsafe_code, reason = "compile-time SIMD selection and checked row bounds")]
                    unsafe { neon::$kernel($($arg),*) }
                } else {
                    $portable
                }
            }
            _ => $portable,
        }
    };
}

pub struct PowerField {
    pub basis: PowerBasis,
    /// `s^128`, the modulus without its leading term.
    modulus: Element,
    /// `floor(x^256 / modulus)` without its leading term, for Barrett's reduction.
    barrett: Element,
    eval: PolyEval,
}

/// Accumulate a carry-less polynomial product, with each word covering 64 coefficients.
#[inline(always)]
pub(super) fn add_mul<const A: usize, const B: usize, const N: usize>(
    acc: &mut [u64; N],
    a: &[u64; A],
    b: &[u64; B],
) {
    for (i, &x) in a.iter().enumerate() {
        for (k, &y) in b.iter().enumerate() {
            let product = mul_wide(x, y);
            acc[i + k] ^= product as u64;
            acc[i + k + 1] ^= (product >> 64) as u64;
        }
    }
}

impl PowerField {
    /// `None` when `s` lies in a proper subfield.
    pub fn new(s: F128) -> Option<Self> {
        let (basis, power) = PowerBasis::new(s)?;
        let modulus = basis.to_poly(power);
        // Long division of `x^256` by `x^128 + modulus`.
        let mut dividend = [0u64; 5];
        dividend[4] = 1;
        let mut barrett = [0u64; 2];
        for bit in (128..=256).rev() {
            if dividend[bit / 64] >> (bit % 64) & 1 == 1 {
                let shift = bit - 128;
                if shift < 128 {
                    barrett[shift / 64] |= 1 << (shift % 64);
                }
                dividend[bit / 64] ^= 1 << (bit % 64);
                let (words, bits) = (shift / 64, shift % 64);
                for (i, &m) in modulus.iter().enumerate() {
                    dividend[words + i] ^= m << bits;
                    if bits > 0 {
                        dividend[words + i + 1] ^= m >> (64 - bits);
                    }
                }
            }
        }
        Some(Self {
            basis,
            modulus,
            barrett,
            eval: PolyEval::new(s, 16),
        })
    }

    pub fn encode(&self, a: F128) -> Element {
        self.basis.to_poly(a)
    }

    pub fn to_field(&self, a: &Element) -> F128 {
        self.eval.eval(a)
    }

    /// Reduce three words. The quotient fits in one word.
    #[inline(always)]
    fn reduce3(&self, p: &[u64; 3]) -> Element {
        let q = p[2] ^ (mul_wide(p[2], self.barrett[1]) >> 64) as u64;
        let mut r = [0u64; 3];
        add_mul(&mut r, &[q], &self.modulus);
        [p[0] ^ r[0], p[1] ^ r[1]]
    }

    /// Return `c` and `c * x^64 mod modulus`. Multiplying each limb of a row entry by its
    /// corresponding constant leaves a three-word polynomial for one reduction.
    pub fn split(&self, c: &Element) -> [Element; 2] {
        [*c, self.reduce3(&[0, c[0], c[1]])]
    }

    /// The split constants of a row's entries, a row each.
    pub fn split_row(&self, row: &[u64], width: usize) -> Vec<u64> {
        assert!(width <= row.len() / FIELD_WORDS);
        let row = &row[..FIELD_WORDS * width];
        let mut out = vec![0u64; 4 * width];
        out[..row.len()].copy_from_slice(row);
        for j in 0..width {
            let [_, shifted] = self.split(&get(row, width, j));
            set(&mut out[2 * width..], width, j, &shifted);
        }
        out
    }

    /// `a` times the element whose split constants are `split`.
    #[inline(always)]
    pub(super) fn mul_split(&self, a: &Element, split: &[Element; 2]) -> Element {
        let mut product = [0u64; 3];
        add_split(&mut product, a, split);
        self.reduce3(&product)
    }

    /// Unreduced sums for two successive rounds. For a row `t`, set
    /// `F(t) = sum_j (weights[j] * t[s1 + o] + constant[j]) * t[s2 + o]`.
    /// Here `(s1, s2) = sources[j / run]` and `o = j % run`. Dropping the constant gives `Q`.
    /// The eight outputs are `F(t0)`, `Q(t0+t1)`, `F(t2)`, `Q(t2+t3)`, `F(t1)`,
    /// `Q(t0+t2)`, `Q(t1+t3)` and `Q(t0+t1+t2+t3)`. Supply weights from [`Self::split_row`].
    pub fn quad_sums(
        &self,
        weights: &[u64],
        constant: &[u64],
        rows: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 4]; 8] {
        assert!(
            width <= weights.len() / 4
                && rows
                    .iter()
                    .chain([&constant])
                    .all(|row| width <= row.len() / FIELD_WORDS)
        );
        assert!(run > 0 && width.is_multiple_of(run));
        assert!(
            sources.len() == width / run
                && sources.iter().all(|&(s1, s2)| s1.max(s2) <= width - run)
        );
        row_kernel!(
            run,
            quad_sums(self, weights, constant, rows, width, run, sources),
            self.quad_sums_portable(weights, constant, rows, width, run, sources)
        )
    }

    /// F(t) for the direct value at one when either incoming coordinate is zero.
    pub fn row_sum(
        &self,
        weights: &[u64],
        constant: &[u64],
        row: &[u64],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [u64; 4] {
        let mut sum = [0u64; 4];
        for (base, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
            for offset in 0..run {
                let split = [0, 1].map(|k| get(&weights[2 * k * width..], width, base + offset));
                let b = self.mul_split(&get(row, width, s1 + offset), &split);
                add_mul(
                    &mut sum,
                    &add(&b, &get(constant, width, base + offset)),
                    &get(row, width, s2 + offset),
                );
            }
        }
        sum
    }

    fn quad_sums_portable(
        &self,
        weights: &[u64],
        constant: &[u64],
        rows: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 4]; 8] {
        let mut sums = [[0u64; 4]; 8];
        for (base, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
            for offset in 0..run {
                let split = [0, 1].map(|k| get(&weights[2 * k * width..], width, base + offset));
                let b = rows.map(|row| self.mul_split(&get(row, width, s1 + offset), &split));
                let y = rows.map(|row| get(row, width, s2 + offset));
                let terms = quad_terms(b, y, get(constant, width, base + offset), |x, y| {
                    add(&x, &y)
                });
                for (sum, (b, y)) in sums.iter_mut().zip(terms) {
                    add_mul(sum, &b, &y);
                }
            }
        }
        sums
    }

    /// Keccak-row [`Self::quad_sums`] via Dickson's 2-product + linear-square factorization.
    ///
    /// For each of the 5 Keccak rows (5 lanes of 64 bits), rewrites the 5-term cyclic quadratic
    /// form plus linear terms as:
    /// `F(t) = (U0 + a0)(V0 + b0) + (U1 + a1)(V1 + b1) + (sigma * t4)^2 + l4 * t4 + delta`
    /// where `U0 = k0*t0 + t2`, `V0 = k1*t1 + p4`, `U1 = t2 + k3*t4`, `V1 = k2*t3 + p4`,
    /// `p4 = k4*t4`. Cuts `quad_terms` from 5 pairs to 2.
    pub fn quad_sums_dickson(
        &self,
        dickson: &DicksonWeights,
        eval: &PolyEval,
        rows: [&[u64]; 4],
    ) -> [[u64; 4]; 8] {
        assert!(rows.iter().all(|row| BITS <= row.len() / FIELD_WORDS));
        let (acc, sq_acc) = row_kernel!(
            LANE_BITS,
            quad_sums_dickson(self, dickson, rows),
            self.quad_sums_dickson_portable(dickson, rows)
        );
        self.finish_dickson(dickson, eval, acc, sq_acc)
    }

    /// Add the squares `(sigma * t4)^2` and the constant `delta` to a kernel's product sums.
    fn finish_dickson(
        &self,
        dickson: &DicksonWeights,
        eval: &PolyEval,
        mut acc: [[u64; 4]; 8],
        sq_acc: [[u64; 4]; 4],
    ) -> [[u64; 4]; 8] {
        let sq: [Element; 4] = sq_acc.map(|s| self.encode(eval.eval(&s).square()));
        let sq_terms = [
            sq[0],
            add(&sq[0], &sq[1]),
            sq[2],
            add(&sq[2], &sq[3]),
            sq[1],
            add(&sq[0], &sq[2]),
            add(&sq[1], &sq[3]),
            add(&add(&sq[0], &sq[1]), &add(&sq[2], &sq[3])),
        ];
        for (out, s) in acc.iter_mut().zip(sq_terms) {
            out[0] ^= s[0];
            out[1] ^= s[1];
        }
        for idx in [0, 2, 4] {
            acc[idx][0] ^= dickson.delta[0];
            acc[idx][1] ^= dickson.delta[1];
        }
        acc
    }

    fn quad_sums_dickson_portable(
        &self,
        dickson: &DicksonWeights,
        rows: [&[u64]; 4],
    ) -> ([[u64; 4]; 8], [[u64; 4]; 4]) {
        let mut sums = [[0u64; 4]; 8];
        let mut sq_sums = [[0u64; 4]; 4];
        for r in 0..KECCAK_ROWS {
            let row_base = 5 * r * LANE_BITS;
            let d_base = r * LANE_BITS;
            for z in 0..LANE_BITS {
                let d_idx = d_base + z;
                let ks: [[Element; 2]; 5] = std::array::from_fn(|idx| {
                    [0, 1].map(|k| {
                        get(
                            &dickson.k[idx][2 * k * DICKSON_WIDTH..],
                            DICKSON_WIDTH,
                            d_idx,
                        )
                    })
                });
                let sigma = get(&dickson.sigma, DICKSON_WIDTH, d_idx);
                let l4 = get(&dickson.l4, DICKSON_WIDTH, d_idx);
                let alpha = [0, 1].map(|p| get(&dickson.alpha[p], DICKSON_WIDTH, d_idx));
                let beta = [0, 1].map(|p| get(&dickson.beta[p], DICKSON_WIDTH, d_idx));

                let t: [[Element; 4]; 5] = std::array::from_fn(|x| {
                    rows.map(|row| get(row, BITS, row_base + x * LANE_BITS + z))
                });
                for i in 0..4 {
                    add_mul(&mut sq_sums[i], &sigma, &t[4][i]);
                }
                add_mul(&mut sums[0], &l4, &t[4][0]);
                add_mul(&mut sums[2], &l4, &t[4][2]);
                add_mul(&mut sums[4], &l4, &t[4][1]);

                let m0 = t[0].map(|x| self.mul_split(&x, &ks[0]));
                let m1 = t[1].map(|x| self.mul_split(&x, &ks[1]));
                let m2 = t[3].map(|x| self.mul_split(&x, &ks[2]));
                let m3 = t[4].map(|x| self.mul_split(&x, &ks[3]));
                let m4 = t[4].map(|x| self.mul_split(&x, &ks[4]));

                let u0 = std::array::from_fn(|i| add(&m0[i], &t[2][i]));
                let v0 = std::array::from_fn(|i| add(&m1[i], &m4[i]));
                let u1 = std::array::from_fn(|i| add(&t[2][i], &m3[i]));
                let v1 = std::array::from_fn(|i| add(&m2[i], &m4[i]));

                for (sum, (u, v)) in
                    sums.iter_mut()
                        .zip(quad_terms_affine(u0, v0, alpha[0], beta[0], |x, y| {
                            add(&x, &y)
                        }))
                {
                    add_mul(sum, &u, &v);
                }
                for (sum, (u, v)) in
                    sums.iter_mut()
                        .zip(quad_terms_affine(u1, v1, alpha[1], beta[1], |x, y| {
                            add(&x, &y)
                        }))
                {
                    add_mul(sum, &u, &v);
                }
            }
        }
        (sums, sq_sums)
    }

    /// Fold two or four rows whose weights sum to one. The weight of `lo` is implicit.
    /// Each entry needs one reduction after accumulating `weight * (row[j] + lo[j])`.
    pub fn fold_row<const N: usize>(
        &self,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        assert!(width <= dst.len() / FIELD_WORDS && width <= lo.len() / FIELD_WORDS);
        assert!(others
            .iter()
            .all(|(row, _)| width <= row.len() / FIELD_WORDS));
        row_kernel!(
            width,
            fold_row(self, dst, lo, others, width),
            self.fold_row_portable(dst, lo, others, width)
        );
    }

    /// `dst[j] = wide[j]` reduced, for a row of three-word polynomials laid out by word.
    #[inline(always)]
    pub fn reduce_row(&self, dst: &mut [u64], wide: &[u64], width: usize) {
        assert!(width <= dst.len() / FIELD_WORDS && width <= wide.len() / (FIELD_WORDS + 1));
        row_kernel!(
            width,
            reduce_row(self, dst, wide, width),
            self.reduce_row_portable(dst, wide, width)
        );
    }

    fn reduce_row_portable(&self, dst: &mut [u64], wide: &[u64], width: usize) {
        for j in 0..width {
            let p = [wide[j], wide[width + j], wide[2 * width + j]];
            set(dst, width, j, &self.reduce3(&p));
        }
    }

    fn fold_row_portable<const N: usize>(
        &self,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        let others = others.map(|(row, weight)| (row, self.split(weight)));
        for j in 0..width {
            let l = get(lo, width, j);
            let mut product = [0u64; 3];
            for (row, split) in &others {
                add_split(&mut product, &add(&l, &get(row, width, j)), split);
            }
            set(dst, width, j, &add(&l, &self.reduce3(&product)));
        }
    }
}

#[inline(always)]
fn add(a: &Element, b: &Element) -> Element {
    [a[0] ^ b[0], a[1] ^ b[1]]
}

/// `product += a * c`, unreduced, for `c` given by its split constants.
#[inline(always)]
fn add_split(product: &mut [u64; 3], a: &Element, split: &[Element; 2]) {
    for (&a, c) in a.iter().zip(split) {
        add_mul(product, &[a], c);
    }
}

/// `x^{2^{127}}` (the unique square root in `GF(2^128)`), computed via a one-time 16x256 byte LUT
/// since squaring (and thus square root) is `GF(2)`-linear.
fn sqrt_f128(x: F128) -> F128 {
    use std::sync::OnceLock;
    static LUT: OnceLock<[[F128; 256]; 16]> = OnceLock::new();
    let lut = LUT.get_or_init(|| {
        std::array::from_fn(|byte_idx| {
            let mut basis = [F128::zero(); 8];
            for (bit, slot) in basis.iter_mut().enumerate() {
                let mut v = F128::from_raw(1u128 << (8 * byte_idx + bit));
                for _ in 0..127 {
                    v = v.square();
                }
                *slot = v;
            }
            let mut table = [F128::zero(); 256];
            for mask in 1..256usize {
                let low = mask.trailing_zeros() as usize;
                table[mask] = table[mask & (mask - 1)] + basis[low];
            }
            table
        })
    });
    let bytes = x.to_raw().to_le_bytes();
    let mut acc = F128::zero();
    for (&b, table) in bytes.iter().zip(lut) {
        acc += table[usize::from(b)];
    }
    acc
}

/// Precomputed Dickson 2-product + linear-square coefficients for the 5 Keccak rows (320 positions).
pub struct DicksonWeights {
    k: [Vec<u64>; 5],
    alpha: [Vec<u64>; 2],
    beta: [Vec<u64>; 2],
    sigma: Vec<u64>,
    l4: Vec<u64>,
    delta: Element,
}

impl DicksonWeights {
    /// Precompute Dickson coefficients for the 5 Keccak rows, or `None` if any `w0`, `w1`, or `w4`
    /// lane weight is zero.
    pub fn try_new(field: &PowerField, weights: &[F128], constant: &[F128]) -> Option<Self> {
        assert!(weights.len() >= BITS && constant.len() >= BITS);
        let mut denoms = vec![F128::zero(); 3 * DICKSON_WIDTH];
        for r in 0..KECCAK_ROWS {
            let row_base = 5 * r * LANE_BITS;
            for z in 0..LANE_BITS {
                let w0 = weights[row_base + z];
                let w1 = weights[row_base + LANE_BITS + z];
                let w4 = weights[row_base + 4 * LANE_BITS + z];
                if w0 == F128::zero() || w1 == F128::zero() || w4 == F128::zero() {
                    return None;
                }
                let idx = r * LANE_BITS + z;
                denoms[3 * idx] = w0;
                denoms[3 * idx + 1] = w1;
                denoms[3 * idx + 2] = w4;
            }
        }
        // Montgomery batch inversion: 1 field inversion for all 960 denominators.
        let mut prefix = vec![F128::one(); 3 * DICKSON_WIDTH];
        let mut prod = F128::one();
        for (p, &d) in prefix.iter_mut().zip(&denoms) {
            *p = prod;
            prod *= d;
        }
        let mut inv_prod = prod.inverse()?;
        let mut invs = vec![F128::zero(); 3 * DICKSON_WIDTH];
        for i in (0..3 * DICKSON_WIDTH).rev() {
            invs[i] = inv_prod * prefix[i];
            inv_prod *= denoms[i];
        }

        let mut k_raw: [Vec<u64>; 5] = std::array::from_fn(|_| vec![0u64; 2 * DICKSON_WIDTH]);
        let mut alpha: [Vec<u64>; 2] = std::array::from_fn(|_| vec![0u64; 2 * DICKSON_WIDTH]);
        let mut beta: [Vec<u64>; 2] = std::array::from_fn(|_| vec![0u64; 2 * DICKSON_WIDTH]);
        let mut sigma = vec![0u64; 2 * DICKSON_WIDTH];
        let mut l4 = vec![0u64; 2 * DICKSON_WIDTH];
        let mut delta_sum = F128::zero();

        for r in 0..KECCAK_ROWS {
            let row_base = 5 * r * LANE_BITS;
            for z in 0..LANE_BITS {
                let idx = r * LANE_BITS + z;
                let w: [F128; 5] = std::array::from_fn(|x| weights[row_base + x * LANE_BITS + z]);
                let c: [F128; 5] = std::array::from_fn(|x| constant[row_base + x * LANE_BITS + z]);
                let lam: [F128; 5] = std::array::from_fn(|x| c[(x + 3) % 5]);

                let inv_w0 = invs[3 * idx];
                let inv_w1 = invs[3 * idx + 1];
                let inv_w4 = invs[3 * idx + 2];

                let k0 = w[4] * inv_w0;
                let k1 = w[0];
                let k2 = w[1];
                let k3 = w[2] * inv_w1;
                let k4 = w[0] * w[3] * inv_w4;
                let sqrt_gamma = sqrt_f128(k3 * k4);

                let b0 = lam[0] * w[0] * inv_w4;
                let a0 = lam[1] * inv_w0;
                let b1 = lam[2] + b0;
                let a1 = lam[3] * inv_w1;
                let lin4 = lam[4] + (a0 + a1) * k4 + b1 * k3;
                delta_sum += a0 * b0 + a1 * b1;

                let ks = [k0, k1, k2, k3, k4];
                for (dst, val) in k_raw.iter_mut().zip(ks) {
                    set(dst, DICKSON_WIDTH, idx, &field.encode(val));
                }
                set(&mut alpha[0], DICKSON_WIDTH, idx, &field.encode(a0));
                set(&mut alpha[1], DICKSON_WIDTH, idx, &field.encode(a1));
                set(&mut beta[0], DICKSON_WIDTH, idx, &field.encode(b0));
                set(&mut beta[1], DICKSON_WIDTH, idx, &field.encode(b1));
                set(&mut sigma, DICKSON_WIDTH, idx, &field.encode(sqrt_gamma));
                set(&mut l4, DICKSON_WIDTH, idx, &field.encode(lin4));
            }
        }
        let k = k_raw.map(|row| field.split_row(&row, DICKSON_WIDTH));
        Some(Self {
            k,
            alpha,
            beta,
            sigma,
            l4,
            delta: field.encode(delta_sum),
        })
    }
}

/// The factors whose products [`PowerField::quad_sums`] sums, in its order, from the four rows' `b = a * T1` and
/// `y = T2` at an entry: `c` is in every row's `B`, so not in a sum of two.
#[inline(always)]
fn quad_terms<T: Copy>(b: [T; 4], y: [T; 4], c: T, add: impl Fn(T, T) -> T) -> [(T, T); 8] {
    let (b02, b13, y02, y13) = (
        add(b[0], b[2]),
        add(b[1], b[3]),
        add(y[0], y[2]),
        add(y[1], y[3]),
    );
    [
        (add(b[0], c), y[0]),
        (add(b[0], b[1]), add(y[0], y[1])),
        (add(b[2], c), y[2]),
        (add(b[2], b[3]), add(y[2], y[3])),
        (add(b[1], c), y[1]),
        (b02, y02),
        (b13, y13),
        (add(b02, b13), add(y02, y13)),
    ]
}

/// Affine-shifted [`quad_terms`] for Dickson's `(u + alpha) * (v + beta)` pairs.
#[inline(always)]
fn quad_terms_affine<T: Copy>(
    u: [T; 4],
    v: [T; 4],
    alpha: T,
    beta: T,
    add: impl Fn(T, T) -> T,
) -> [(T, T); 8] {
    let (u02, u13, v02, v13) = (
        add(u[0], u[2]),
        add(u[1], u[3]),
        add(v[0], v[2]),
        add(v[1], v[3]),
    );
    [
        (add(u[0], alpha), add(v[0], beta)),
        (add(u[0], u[1]), add(v[0], v[1])),
        (add(u[2], alpha), add(v[2], beta)),
        (add(u[2], u[3]), add(v[2], v[3])),
        (add(u[1], alpha), add(v[1], beta)),
        (u02, v02),
        (u13, v13),
        (add(u02, u13), add(v02, v13)),
    ]
}

/// Entry `j` of a row.
#[inline(always)]
pub fn get(row: &[u64], width: usize, j: usize) -> Element {
    [row[j], row[width + j]]
}

#[inline(always)]
pub fn set(row: &mut [u64], width: usize, j: usize, value: &Element) {
    for k in 0..2 {
        row[k * width + j] = value[k];
    }
}

/// Each 128-bit lane holds two consecutive row entries.
#[cfg(target_arch = "x86_64")]
#[expect(
    unsafe_code,
    reason = "row_kernel checks the target features and row bounds"
)]
mod x86 {
    use super::{
        quad_terms, quad_terms_affine, DicksonWeights, Element, PowerField, BITS, DICKSON_WIDTH,
        KECCAK_ROWS, LANE_BITS,
    };

    trait Lane: Copy {
        const STEP: usize = size_of::<Self>() / size_of::<u64>();
        unsafe fn load(p: *const u64) -> Self;
        unsafe fn store(p: *mut u64, value: Self);
        fn zero() -> Self;
        fn splat(x: u64) -> Self;
        fn xor(self, other: Self) -> Self;
        fn clmul<const IMM: i32>(self, other: Self) -> Self;
        fn high(self) -> Self;
        fn unpacklo(self, other: Self) -> Self;
        fn sum(self) -> u128;
    }

    macro_rules! kernel {
        ($features:literal, $name:ident $(<$n:ident>)? ($($arg:ident: $ty:ty),*) $(-> $ret:ty)?) => {
            #[target_feature(enable = $features)]
            pub(in super::super) unsafe fn $name $(<const $n: usize>)? ($($arg: $ty),*) $(-> $ret)? {
                // SAFETY: row_kernel checks every row length, source interval and stride.
                unsafe { super::$name::<Register $(, $n)?>($($arg),*) }
            }
        };
    }

    macro_rules! row_ops {
        ($features:literal) => {
            use super::{DicksonWeights, Element, Lane, PowerField};
            impl Lane for Register {
                #[inline(always)]
                unsafe fn load(p: *const u64) -> Self {
                    // SAFETY: the caller provides a full register of readable words.
                    unsafe { load(p.cast()) }
                }
                #[inline(always)]
                unsafe fn store(p: *mut u64, value: Self) {
                    // SAFETY: the caller provides a full register of writable words.
                    unsafe { store(p.cast(), value) }
                }
                #[inline(always)]
                fn zero() -> Self {
                    // SAFETY: row_kernel checks this register's features before entry.
                    unsafe { zero() }
                }
                #[inline(always)]
                fn splat(x: u64) -> Self {
                    // SAFETY: row_kernel checks this register's features before entry.
                    unsafe { splat(x.cast_signed()) }
                }
                #[inline(always)]
                fn xor(self, other: Self) -> Self {
                    // SAFETY: row_kernel checks this register's features before entry.
                    unsafe { xor(self, other) }
                }
                #[inline(always)]
                fn clmul<const IMM: i32>(self, other: Self) -> Self {
                    // SAFETY: row_kernel checks for PCLMULQDQ or VPCLMULQDQ.
                    unsafe { clmul::<IMM>(self, other) }
                }
                #[inline(always)]
                fn high(self) -> Self {
                    // SAFETY: row_kernel checks this register's features before entry.
                    unsafe { unpackhi(self, zero()) }
                }
                #[inline(always)]
                fn unpacklo(self, other: Self) -> Self {
                    // SAFETY: row_kernel checks this register's features before entry.
                    unsafe { unpacklo(self, other) }
                }
                #[inline(always)]
                fn sum(self) -> u128 {
                    // SAFETY: each lane is 128 bits and every bit pattern is valid.
                    let lanes: [u128; Self::STEP / 2] = unsafe { core::mem::transmute(self) };
                    lanes.into_iter().fold(0, |sum, lane| sum ^ lane)
                }
            }

            kernel!($features, quad_sums(field: &PowerField, weights: &[u64], constant: &[u64],
                rows: [&[u64]; 4], width: usize, run: usize, sources: &[(usize, usize)]) -> [[u64; 4]; 8]);
            kernel!($features, quad_sums_dickson(field: &PowerField, dickson: &DicksonWeights,
                rows: [&[u64]; 4]) -> ([[u64; 4]; 8], [[u64; 4]; 4]));
            kernel!($features, reduce_row(field: &PowerField, dst: &mut [u64],
                wide: &[u64], width: usize));
            kernel!($features, fold_row<N>(field: &PowerField, dst: &mut [u64], lo: &[u64],
                others: [(&[u64], &Element); N], width: usize));
        };
    }

    pub(super) mod avx512 {
        use core::arch::x86_64::{
            __m512i as Register, _mm512_clmulepi64_epi128 as clmul, _mm512_loadu_si512 as load,
            _mm512_set1_epi64 as splat, _mm512_setzero_si512 as zero, _mm512_storeu_si512 as store,
            _mm512_unpackhi_epi64 as unpackhi, _mm512_unpacklo_epi64 as unpacklo,
            _mm512_xor_si512 as xor,
        };
        row_ops!("avx512f,vpclmulqdq");
    }

    pub(super) mod avx2 {
        #[cfg(target_feature = "vpclmulqdq")]
        use core::arch::x86_64::_mm256_clmulepi64_epi128 as clmul;
        use core::arch::x86_64::{
            __m256i as Register, _mm256_loadu_si256 as load, _mm256_set1_epi64x as splat,
            _mm256_setzero_si256 as zero, _mm256_storeu_si256 as store,
            _mm256_unpackhi_epi64 as unpackhi, _mm256_unpacklo_epi64 as unpacklo,
            _mm256_xor_si256 as xor,
        };

        #[cfg(not(target_feature = "vpclmulqdq"))]
        #[inline(always)]
        unsafe fn clmul<const IMM: i32>(a: Register, b: Register) -> Register {
            use core::arch::x86_64::{
                _mm256_castsi256_si128 as lo, _mm256_extracti128_si256 as extract,
                _mm256_set_m128i, _mm_clmulepi64_si128 as mul,
            };
            // SAFETY: row_kernel checks AVX2 and PCLMULQDQ for the two 128-bit products.
            unsafe {
                _mm256_set_m128i(
                    mul::<IMM>(extract::<1>(a), extract::<1>(b)),
                    mul::<IMM>(lo(a), lo(b)),
                )
            }
        }

        row_ops!("avx2,pclmulqdq");
    }

    #[inline(always)]
    unsafe fn load2<V: Lane>(row: &[u64], width: usize, j: usize) -> [V; 2] {
        // SAFETY: j + STEP <= width and the row contains both width-word planes.
        unsafe {
            let p = row.as_ptr().add(j);
            [V::load(p), V::load(p.add(width))]
        }
    }

    /// # Safety
    /// As [`load2`], for every row.
    #[inline(always)]
    unsafe fn load_rows<V: Lane>(rows: [&[u64]; 4], width: usize, j: usize) -> [[V; 2]; 4] {
        // SAFETY: the caller bounds the loads from every row.
        unsafe {
            [
                load2(rows[0], width, j),
                load2(rows[1], width, j),
                load2(rows[2], width, j),
                load2(rows[3], width, j),
            ]
        }
    }

    #[inline(always)]
    unsafe fn store2<V: Lane>(row: &mut [u64], width: usize, j: usize, value: [V; 2]) {
        for (k, v) in value.into_iter().enumerate() {
            // SAFETY: j + STEP <= width and the row contains both width-word planes.
            unsafe { V::store(row.as_mut_ptr().add(k * width + j), v) };
        }
    }

    #[inline(always)]
    fn xor2<V: Lane>(a: &[V; 2], b: &[V; 2]) -> [V; 2] {
        [a[0].xor(b[0]), a[1].xor(b[1])]
    }

    /// Leave Karatsuba's middle product intact until all entries have been summed.
    #[inline(always)]
    fn partial<V: Lane>(a: &[V; 2], b: &[V; 2]) -> [[V; 3]; 2] {
        let product = |x: V, y: V| [x.clmul::<0x00>(y), x.clmul::<0x11>(y)];
        let (p0, p1, m) = (
            product(a[0], b[0]),
            product(a[1], b[1]),
            product(a[0].xor(a[1]), b[0].xor(b[1])),
        );
        std::array::from_fn(|h| [p0[h], m[h], p1[h]])
    }

    /// Word `w` of a product from its partial sums by offset, in the low word of each lane.
    #[inline(always)]
    fn word<V: Lane>(sums: &[V; 3], w: usize) -> V {
        let low = if w < 3 { sums[w] } else { V::zero() };
        let high = if w > 0 { sums[w - 1].high() } else { V::zero() };
        low.xor(high)
    }

    /// [`PowerField::reduce3`] of the polynomials given by their words in the low word of each lane.
    #[inline(always)]
    fn reduce3<V: Lane>(field: &PowerField, p: &[V; 3]) -> [V; 2] {
        let q = p[2].xor(p[2].clmul::<0x00>(V::splat(field.barrett[1])).high());
        let r = [
            q.clmul::<0x00>(V::splat(field.modulus[0])),
            q.clmul::<0x00>(V::splat(field.modulus[1])),
            V::zero(),
        ];
        [word(&r, 0).xor(p[0]), word(&r, 1).xor(p[1])]
    }

    /// Keep the even and odd entries of each product separate until reduction.
    #[inline(always)]
    fn add_split<V: Lane>(sums: &mut [[V; 3]; 2], a: &[V; 2], split: &[[V; 2]; 2]) {
        for (a, c) in a.iter().zip(split) {
            for (m, &c) in c.iter().enumerate() {
                sums[0][m] = sums[0][m].xor(a.clmul::<0x00>(c));
                sums[1][m] = sums[1][m].xor(a.clmul::<0x11>(c));
            }
        }
    }

    /// The even and the odd entries' reductions, interleaved back.
    #[inline(always)]
    fn reduce_pair<V: Lane>(field: &PowerField, sums: &[[V; 3]; 2]) -> [V; 2] {
        // No closures here: one that LLVM keeps out of line lacks the caller's target features, so
        // each intrinsic in it becomes a call.
        let [even, odd] = sums;
        let even = reduce3(field, &[word(even, 0), word(even, 1), word(even, 2)]);
        let odd = reduce3(field, &[word(odd, 0), word(odd, 1), word(odd, 2)]);
        [even[0].unpacklo(odd[0]), even[1].unpacklo(odd[1])]
    }

    #[inline(always)]
    fn mul_split<V: Lane>(field: &PowerField, a: &[V; 2], split: &[[V; 2]; 2]) -> [V; 2] {
        let mut sums = [[V::zero(); 3]; 2];
        add_split(&mut sums, a, split);
        reduce_pair(field, &sums)
    }

    #[inline(always)]
    unsafe fn quad_sums<V: Lane>(
        field: &PowerField,
        weights: &[u64],
        constant: &[u64],
        rows: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 4]; 8] {
        let mut acc = [[V::zero(); 3]; 8];
        for (base, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
            for offset in (0..run).step_by(V::STEP) {
                // SAFETY: the caller bounds each source interval and both rows of split
                // weights. STEP divides run, so the last load fits in its interval.
                let (split, affine_constant, x, y) = unsafe {
                    (
                        [0, 1].map(|k| load2(&weights[2 * k * width..], width, base + offset)),
                        load2::<V>(constant, width, base + offset),
                        load_rows(rows, width, s1 + offset),
                        load_rows(rows, width, s2 + offset),
                    )
                };
                let mut b = x;
                for b in &mut b {
                    *b = mul_split(field, b, &split);
                }
                for (acc, (b, y)) in
                    acc.iter_mut()
                        .zip(quad_terms(b, y, affine_constant, |x, y| xor2(&x, &y)))
                {
                    let p = partial(&b, &y);
                    for s in 0..3 {
                        acc[s] = acc[s].xor(p[0][s].xor(p[1][s]));
                    }
                }
            }
        }
        let finish = |[lo, mid, hi]: [V; 3]| {
            let acc = [lo, mid.xor(lo).xor(hi), hi];
            let mut out = [0u64; 4];
            for (s, sum) in acc.iter().enumerate() {
                let sum = sum.sum();
                out[s] ^= sum as u64;
                out[s + 1] ^= (sum >> 64) as u64;
            }
            out
        };
        acc.map(finish)
    }

    #[inline(always)]
    fn add_partial<V: Lane>(acc: &mut [V; 3], a: &[V; 2], b: &[V; 2]) {
        let p = partial(a, b);
        for s in 0..3 {
            acc[s] = acc[s].xor(p[0][s].xor(p[1][s]));
        }
    }

    const DICKSON_TILE: usize = 8;

    /// # Safety
    /// `j + V::STEP` must be at most `DICKSON_WIDTH`.
    #[inline(always)]
    unsafe fn load_split<V: Lane>(dickson: &DicksonWeights, idx: usize, j: usize) -> [[V; 2]; 2] {
        let (low, high) = dickson.k[idx].split_at(2 * DICKSON_WIDTH);
        // SAFETY: both halves hold two planes of `DICKSON_WIDTH` words.
        unsafe { [load2(low, DICKSON_WIDTH, j), load2(high, DICKSON_WIDTH, j)] }
    }

    #[inline(always)]
    unsafe fn dickson_tile<V: Lane>(
        field: &PowerField,
        dickson: &DicksonWeights,
        rows: [&[u64]; 4],
        row_base: usize,
        d_base: usize,
        tile: usize,
        pairs: &mut [[[[u64; 2 * DICKSON_TILE]; 4]; 2]; 2],
    ) {
        for local in (0..DICKSON_TILE).step_by(V::STEP) {
            let offset = tile + local;
            let d_idx = d_base + offset;
            // SAFETY: `offset + V::STEP <= LANE_BITS`, `dickson` rows have `DICKSON_WIDTH`
            // entries, tile buffers have `2 * DICKSON_TILE` words, and table rows have `BITS`.
            unsafe {
                let t4 = load_rows::<V>(rows, BITS, row_base + 4 * LANE_BITS + offset);
                let k4 = load_split(dickson, 4, d_idx);
                let mut m4 = t4;
                for m in &mut m4 {
                    *m = mul_split(field, m, &k4);
                }

                let k3 = load_split(dickson, 3, d_idx);
                for i in 0..4 {
                    let t2 = load2::<V>(rows[i], BITS, row_base + 2 * LANE_BITS + offset);
                    store2(
                        &mut pairs[1][0][i],
                        DICKSON_TILE,
                        local,
                        xor2(&t2, &mul_split(field, &t4[i], &k3)),
                    );
                }

                let k2 = load_split(dickson, 2, d_idx);
                for i in 0..4 {
                    let t3 = load2::<V>(rows[i], BITS, row_base + 3 * LANE_BITS + offset);
                    store2(
                        &mut pairs[1][1][i],
                        DICKSON_TILE,
                        local,
                        xor2(&mul_split(field, &t3, &k2), &m4[i]),
                    );
                }

                let k1 = load_split(dickson, 1, d_idx);
                for i in 0..4 {
                    let t1 = load2::<V>(rows[i], BITS, row_base + LANE_BITS + offset);
                    store2(
                        &mut pairs[0][1][i],
                        DICKSON_TILE,
                        local,
                        xor2(&mul_split(field, &t1, &k1), &m4[i]),
                    );
                }

                let k0 = load_split(dickson, 0, d_idx);
                for i in 0..4 {
                    let t0 = load2::<V>(rows[i], BITS, row_base + offset);
                    let t2 = load2::<V>(rows[i], BITS, row_base + 2 * LANE_BITS + offset);
                    store2(
                        &mut pairs[0][0][i],
                        DICKSON_TILE,
                        local,
                        xor2(&mul_split(field, &t0, &k0), &t2),
                    );
                }
            }
        }
    }

    #[inline(always)]
    unsafe fn quad_sums_dickson<V: Lane>(
        field: &PowerField,
        dickson: &DicksonWeights,
        rows: [&[u64]; 4],
    ) -> ([[u64; 4]; 8], [[u64; 4]; 4]) {
        // Stage 1: accumulate `sigma * t4` (4 rows) and `l4 * t4` (rows 0, 2, 1) separately from
        // the 8-way `quad_terms` accumulators, so each loop keeps fewer accumulators live.
        let mut sq_acc = [[V::zero(); 3]; 4];
        let mut lin_acc = [[V::zero(); 3]; 3];
        for r in 0..KECCAK_ROWS {
            let row_base = 5 * r * LANE_BITS;
            let d_base = r * LANE_BITS;
            for offset in (0..LANE_BITS).step_by(V::STEP) {
                let d_idx = d_base + offset;
                // SAFETY: `offset + V::STEP <= LANE_BITS`, `dickson` rows have `DICKSON_WIDTH`
                // entries and each table row has `BITS` entries.
                unsafe {
                    let t4 = load_rows::<V>(rows, BITS, row_base + 4 * LANE_BITS + offset);
                    let sigma = load2::<V>(&dickson.sigma, DICKSON_WIDTH, d_idx);
                    for i in 0..4 {
                        add_partial(&mut sq_acc[i], &sigma, &t4[i]);
                    }
                    let l4 = load2::<V>(&dickson.l4, DICKSON_WIDTH, d_idx);
                    add_partial(&mut lin_acc[0], &l4, &t4[0]);
                    add_partial(&mut lin_acc[1], &l4, &t4[2]);
                    add_partial(&mut lin_acc[2], &l4, &t4[1]);
                }
            }
        }

        // Stage 2: per Keccak row, materialize `(u0, v0)` and `(u1, v1)` in 8-entry L1 tiles
        // (`2 * 2 * 4 * 2 * 8 = 2 KiB`), then run the tight 8-term `quad_terms` pass only 2 times.
        let mut acc = [[V::zero(); 3]; 8];
        acc[0] = lin_acc[0];
        acc[2] = lin_acc[1];
        acc[4] = lin_acc[2];

        let mut pairs = [[[[0u64; 2 * DICKSON_TILE]; 4]; 2]; 2];
        for r in 0..KECCAK_ROWS {
            let row_base = 5 * r * LANE_BITS;
            let d_base = r * LANE_BITS;
            for tile in (0..LANE_BITS).step_by(DICKSON_TILE) {
                // SAFETY: `tile + DICKSON_TILE <= LANE_BITS` and `rows` have `BITS` entries.
                unsafe {
                    dickson_tile::<V>(field, dickson, rows, row_base, d_base, tile, &mut pairs);
                }
                for (pair_idx, [u_buf, v_buf]) in pairs.iter().enumerate() {
                    for local in (0..DICKSON_TILE).step_by(V::STEP) {
                        let d_idx = d_base + tile + local;
                        // SAFETY: `local + V::STEP <= DICKSON_TILE` and buffers hold `2 * DICKSON_TILE` words.
                        unsafe {
                            let u =
                                std::array::from_fn(|i| load2::<V>(&u_buf[i], DICKSON_TILE, local));
                            let v =
                                std::array::from_fn(|i| load2::<V>(&v_buf[i], DICKSON_TILE, local));
                            let alpha = load2::<V>(&dickson.alpha[pair_idx], DICKSON_WIDTH, d_idx);
                            let beta = load2::<V>(&dickson.beta[pair_idx], DICKSON_WIDTH, d_idx);
                            for (slot, (u, v)) in
                                acc.iter_mut()
                                    .zip(quad_terms_affine(u, v, alpha, beta, |x, y| xor2(&x, &y)))
                            {
                                add_partial(slot, &u, &v);
                            }
                        }
                    }
                }
            }
        }
        let finish = |[lo, mid, hi]: [V; 3]| {
            let acc = [lo, mid.xor(lo).xor(hi), hi];
            let mut out = [0u64; 4];
            for (s, sum) in acc.iter().enumerate() {
                let sum = sum.sum();
                out[s] ^= sum as u64;
                out[s + 1] ^= (sum >> 64) as u64;
            }
            out
        };
        (acc.map(finish), sq_acc.map(finish))
    }

    #[inline(always)]
    unsafe fn reduce_row<V: Lane>(field: &PowerField, dst: &mut [u64], wide: &[u64], width: usize) {
        // SAFETY: the caller checked both row lengths and that STEP divides width.
        unsafe {
            for j in (0..width).step_by(V::STEP) {
                let p = wide.as_ptr().add(j);
                let w = [V::load(p), V::load(p.add(width)), V::load(p.add(2 * width))];
                let even = reduce3(field, &w);
                let odd = reduce3(field, &[w[0].high(), w[1].high(), w[2].high()]);
                let reduced = [even[0].unpacklo(odd[0]), even[1].unpacklo(odd[1])];
                store2(dst, width, j, reduced);
            }
        }
    }

    #[inline(always)]
    unsafe fn fold_row<V: Lane, const N: usize>(
        field: &PowerField,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        let others =
            others.map(|(row, weight)| (row, field.split(weight).map(|c| c.map(V::splat))));
        // SAFETY: the caller checked all row lengths and that STEP divides width.
        unsafe {
            for j in (0..width).step_by(V::STEP) {
                let l = load2::<V>(lo, width, j);
                let mut sums = [[V::zero(); 3]; 2];
                for (row, split) in &others {
                    add_split(&mut sums, &xor2(&l, &load2(row, width, j)), split);
                }
                store2(dst, width, j, xor2(&l, &reduce_pair(field, &sums)));
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[expect(unsafe_code, reason = "compile-time selected NEON/PMULL row kernels")]
mod neon {
    use core::arch::aarch64::{
        uint64x2_t, vdupq_n_u64, veorq_u64, vgetq_lane_u64, vld1q_u64, vst1q_u64, vzip1q_u64,
        vzip2q_u64,
    };

    use crate::kernels::neon::{mul_hi, mul_lo};

    use super::{
        quad_terms, quad_terms_affine, DicksonWeights, Element, PowerField, BITS, DICKSON_WIDTH,
        KECCAK_ROWS, LANE_BITS,
    };

    /// Entries `j` and `j + 1` of a row, a lane each, by word.
    #[inline(always)]
    unsafe fn load2(row: &[u64], width: usize, j: usize) -> [uint64x2_t; 2] {
        // SAFETY: callers ensure j + 2 <= width and row.len() >= 2 * width.
        // NEON loads accept the slice's u64 alignment.
        unsafe { std::array::from_fn(|k| vld1q_u64(row.as_ptr().add(k * width + j))) }
    }

    #[inline(always)]
    unsafe fn xor2(a: &[uint64x2_t; 2], b: &[uint64x2_t; 2]) -> [uint64x2_t; 2] {
        // SAFETY: NEON is enabled; all inputs are vector values.
        unsafe { std::array::from_fn(|k| veorq_u64(a[k], b[k])) }
    }

    /// Leave Karatsuba's middle product intact until all entries have been summed.
    #[inline(always)]
    unsafe fn karatsuba(a: &[uint64x2_t; 2], b: &[uint64x2_t; 2]) -> [[uint64x2_t; 3]; 2] {
        // SAFETY: this module requires NEON/PMULL; all operands are vector values.
        unsafe {
            let sa = veorq_u64(a[0], a[1]);
            let sb = veorq_u64(b[0], b[1]);
            let lo = [mul_lo(a[0], b[0]), mul_hi(a[0], b[0])];
            let hi = [mul_lo(a[1], b[1]), mul_hi(a[1], b[1])];
            let cross = [mul_lo(sa, sb), mul_hi(sa, sb)];
            std::array::from_fn(|h| [lo[h], cross[h], hi[h]])
        }
    }

    /// Word `w` of each lane's product: the low half of its sum `w` and the high half of its
    /// sum `w - 1`.
    #[inline(always)]
    unsafe fn word(sums: &[[uint64x2_t; 3]; 2], w: usize) -> uint64x2_t {
        // SAFETY: NEON is enabled; callers request product words 0 through 3.
        unsafe {
            let low = if w < 3 {
                vzip1q_u64(sums[0][w], sums[1][w])
            } else {
                vdupq_n_u64(0)
            };
            let high = if w > 0 {
                vzip2q_u64(sums[0][w - 1], sums[1][w - 1])
            } else {
                vdupq_n_u64(0)
            };
            veorq_u64(low, high)
        }
    }

    #[derive(Clone, Copy)]
    struct ReduceConsts {
        barrett: uint64x2_t,
        modulus: [uint64x2_t; 2],
    }

    impl ReduceConsts {
        #[inline(always)]
        unsafe fn new(field: &PowerField) -> Self {
            // SAFETY: NEON is enabled; constants come from valid `PowerField` limbs.
            unsafe {
                Self {
                    barrett: vdupq_n_u64(field.barrett[1]),
                    modulus: [vdupq_n_u64(field.modulus[0]), vdupq_n_u64(field.modulus[1])],
                }
            }
        }
    }

    /// A three-word product has one high word, so its quotient has only one word.
    #[inline(always)]
    unsafe fn reduce3(rc: ReduceConsts, p: &[uint64x2_t; 3]) -> [uint64x2_t; 2] {
        // SAFETY: NEON/PMULL is enabled and all operands are initialized vector values.
        unsafe {
            let t = vzip2q_u64(mul_lo(p[2], rc.barrett), mul_hi(p[2], rc.barrett));
            let q = veorq_u64(p[2], t);
            let lo = [mul_lo(q, rc.modulus[0]), mul_hi(q, rc.modulus[0])];
            let hi = [mul_lo(q, rc.modulus[1]), mul_hi(q, rc.modulus[1])];
            [
                veorq_u64(p[0], vzip1q_u64(lo[0], lo[1])),
                veorq_u64(
                    p[1],
                    veorq_u64(vzip2q_u64(lo[0], lo[1]), vzip1q_u64(hi[0], hi[1])),
                ),
            ]
        }
    }

    #[inline(always)]
    unsafe fn store2(row: &mut [u64], width: usize, j: usize, value: &[uint64x2_t; 2]) {
        // SAFETY: callers ensure j + 2 <= width and row.len() >= 2 * width; stores accept u64 alignment.
        unsafe {
            for (k, &v) in value.iter().enumerate() {
                vst1q_u64(row.as_mut_ptr().add(k * width + j), v);
            }
        }
    }

    /// `sums += a * c`, for two entries of `a`, a lane each, and the elements `c` whose split constants are
    /// `split` ([`PowerField::split`]): word `k` of an entry times constant `k`, summed by word offset.
    #[inline(always)]
    unsafe fn add_split(
        sums: &mut [[uint64x2_t; 3]; 2],
        a: &[uint64x2_t; 2],
        split: &[[uint64x2_t; 2]; 2],
    ) {
        // SAFETY: NEON/PMULL is enabled; every input is an initialized vector.
        unsafe {
            for (&a, c) in a.iter().zip(split) {
                for (m, &c) in c.iter().enumerate() {
                    sums[0][m] = veorq_u64(sums[0][m], mul_lo(a, c));
                    sums[1][m] = veorq_u64(sums[1][m], mul_hi(a, c));
                }
            }
        }
    }

    #[inline(always)]
    unsafe fn mul_split(
        rc: ReduceConsts,
        a: &[uint64x2_t; 2],
        split: &[[uint64x2_t; 2]; 2],
    ) -> [uint64x2_t; 2] {
        // SAFETY: NEON/PMULL is enabled; every input is an initialized vector.
        unsafe {
            let mut sums = [[vdupq_n_u64(0); 3]; 2];
            add_split(&mut sums, a, split);
            reduce3(rc, &std::array::from_fn(|w| word(&sums, w)))
        }
    }

    pub(super) unsafe fn quad_sums(
        field: &PowerField,
        weights: &[u64],
        constant: &[u64],
        rows: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 4]; 8] {
        // SAFETY: the caller checked the row lengths and source ranges; run is even.
        unsafe {
            let rc = ReduceConsts::new(field);
            let mut acc = [[vdupq_n_u64(0); 3]; 8];
            for (base, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
                for offset in (0..run).step_by(2) {
                    let split =
                        [0, 1].map(|k| load2(&weights[2 * k * width..], width, base + offset));
                    let b = rows.map(|row| mul_split(rc, &load2(row, width, s1 + offset), &split));
                    let y = rows.map(|row| load2(row, width, s2 + offset));
                    let terms = quad_terms(b, y, load2(constant, width, base + offset), |x, y| {
                        xor2(&x, &y)
                    });
                    for (acc, (b, y)) in acc.iter_mut().zip(terms) {
                        let p = karatsuba(&b, &y);
                        for s in 0..3 {
                            acc[s] = veorq_u64(acc[s], veorq_u64(p[0][s], p[1][s]));
                        }
                    }
                }
            }
            let finish = |[lo, mid, hi]: [uint64x2_t; 3]| {
                let acc = [lo, veorq_u64(mid, veorq_u64(lo, hi)), hi];
                let mut out = [0u64; 4];
                for (s, &sum) in acc.iter().enumerate() {
                    out[s] ^= vgetq_lane_u64(sum, 0);
                    out[s + 1] ^= vgetq_lane_u64(sum, 1);
                }
                out
            };
            acc.map(finish)
        }
    }

    #[inline(always)]
    unsafe fn add_karatsuba(acc: &mut [uint64x2_t; 3], a: &[uint64x2_t; 2], b: &[uint64x2_t; 2]) {
        // SAFETY: NEON/PMULL is enabled; all operands are vector values.
        unsafe {
            let p = karatsuba(a, b);
            for s in 0..3 {
                acc[s] = veorq_u64(acc[s], veorq_u64(p[0][s], p[1][s]));
            }
        }
    }

    pub(super) unsafe fn quad_sums_dickson(
        field: &PowerField,
        dickson: &DicksonWeights,
        rows: [&[u64]; 4],
    ) -> ([[u64; 4]; 8], [[u64; 4]; 4]) {
        // SAFETY: the caller checked all row lengths; LANE_BITS is even.
        unsafe {
            let rc = ReduceConsts::new(field);
            let mut acc = [[vdupq_n_u64(0); 3]; 8];
            let mut sq_acc = [[vdupq_n_u64(0); 3]; 4];
            // As on x86, the linear sums take a pass of their own, so that neither loop keeps all
            // twelve accumulators live.
            for r in 0..KECCAK_ROWS {
                let row_base = 5 * r * LANE_BITS;
                let d_base = r * LANE_BITS;
                for offset in (0..LANE_BITS).step_by(2) {
                    let d_idx = d_base + offset;
                    let t4 = rows.map(|row| load2(row, BITS, row_base + 4 * LANE_BITS + offset));
                    let sigma = load2(&dickson.sigma, DICKSON_WIDTH, d_idx);
                    for i in 0..4 {
                        add_karatsuba(&mut sq_acc[i], &sigma, &t4[i]);
                    }
                    let l4 = load2(&dickson.l4, DICKSON_WIDTH, d_idx);
                    add_karatsuba(&mut acc[0], &l4, &t4[0]);
                    add_karatsuba(&mut acc[2], &l4, &t4[2]);
                    add_karatsuba(&mut acc[4], &l4, &t4[1]);
                }
            }
            for r in 0..KECCAK_ROWS {
                let row_base = 5 * r * LANE_BITS;
                let d_base = r * LANE_BITS;
                for offset in (0..LANE_BITS).step_by(2) {
                    let d_idx = d_base + offset;
                    let t4 = rows.map(|row| load2(row, BITS, row_base + 4 * LANE_BITS + offset));
                    let k3 = [0, 1].map(|k| {
                        load2(&dickson.k[3][2 * k * DICKSON_WIDTH..], DICKSON_WIDTH, d_idx)
                    });
                    let k4 = [0, 1].map(|k| {
                        load2(&dickson.k[4][2 * k * DICKSON_WIDTH..], DICKSON_WIDTH, d_idx)
                    });
                    let m3 = t4.map(|x| mul_split(rc, &x, &k3));
                    let m4 = t4.map(|x| mul_split(rc, &x, &k4));

                    let t2 = rows.map(|row| load2(row, BITS, row_base + 2 * LANE_BITS + offset));
                    let u1 = std::array::from_fn(|i| xor2(&t2[i], &m3[i]));
                    let k2 = [0, 1].map(|k| {
                        load2(&dickson.k[2][2 * k * DICKSON_WIDTH..], DICKSON_WIDTH, d_idx)
                    });
                    let v1: [[uint64x2_t; 2]; 4] = std::array::from_fn(|i| {
                        let t3 = load2(rows[i], BITS, row_base + 3 * LANE_BITS + offset);
                        xor2(&mul_split(rc, &t3, &k2), &m4[i])
                    });
                    let alpha1 = load2(&dickson.alpha[1], DICKSON_WIDTH, d_idx);
                    let beta1 = load2(&dickson.beta[1], DICKSON_WIDTH, d_idx);
                    for (slot, (u, v)) in
                        acc.iter_mut()
                            .zip(quad_terms_affine(u1, v1, alpha1, beta1, |x, y| {
                                xor2(&x, &y)
                            }))
                    {
                        add_karatsuba(slot, &u, &v);
                    }

                    let k0 = [0, 1].map(|k| {
                        load2(&dickson.k[0][2 * k * DICKSON_WIDTH..], DICKSON_WIDTH, d_idx)
                    });
                    let u0: [[uint64x2_t; 2]; 4] = std::array::from_fn(|i| {
                        let t0 = load2(rows[i], BITS, row_base + offset);
                        xor2(&mul_split(rc, &t0, &k0), &t2[i])
                    });
                    let k1 = [0, 1].map(|k| {
                        load2(&dickson.k[1][2 * k * DICKSON_WIDTH..], DICKSON_WIDTH, d_idx)
                    });
                    let v0: [[uint64x2_t; 2]; 4] = std::array::from_fn(|i| {
                        let t1 = load2(rows[i], BITS, row_base + LANE_BITS + offset);
                        xor2(&mul_split(rc, &t1, &k1), &m4[i])
                    });
                    let alpha0 = load2(&dickson.alpha[0], DICKSON_WIDTH, d_idx);
                    let beta0 = load2(&dickson.beta[0], DICKSON_WIDTH, d_idx);
                    for (slot, (u, v)) in
                        acc.iter_mut()
                            .zip(quad_terms_affine(u0, v0, alpha0, beta0, |x, y| {
                                xor2(&x, &y)
                            }))
                    {
                        add_karatsuba(slot, &u, &v);
                    }
                }
            }
            let finish = |[lo, mid, hi]: [uint64x2_t; 3]| {
                let acc = [lo, veorq_u64(mid, veorq_u64(lo, hi)), hi];
                let mut out = [0u64; 4];
                for (s, &sum) in acc.iter().enumerate() {
                    out[s] ^= vgetq_lane_u64(sum, 0);
                    out[s + 1] ^= vgetq_lane_u64(sum, 1);
                }
                out
            };
            (acc.map(finish), sq_acc.map(finish))
        }
    }

    #[inline(always)]
    pub(super) unsafe fn reduce_row(
        field: &PowerField,
        dst: &mut [u64],
        wide: &[u64],
        width: usize,
    ) {
        // SAFETY: the caller checked both row lengths and that width is even.
        unsafe {
            let rc = ReduceConsts::new(field);
            for j in (0..width).step_by(2) {
                let w: [uint64x2_t; 3] =
                    std::array::from_fn(|k| vld1q_u64(wide.as_ptr().add(k * width + j)));
                store2(dst, width, j, &reduce3(rc, &w));
            }
        }
    }

    pub(super) unsafe fn fold_row<const N: usize>(
        field: &PowerField,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        // SAFETY: the caller checked all row lengths and that width is even.
        unsafe {
            let rc = ReduceConsts::new(field);
            let others = others
                .map(|(row, weight)| (row, field.split(weight).map(|c| c.map(|x| vdupq_n_u64(x)))));
            for j in (0..width).step_by(2) {
                let l = load2(lo, width, j);
                let mut sums = [[vdupq_n_u64(0); 3]; 2];
                for (row, split) in &others {
                    add_split(&mut sums, &xor2(&l, &load2(row, width, j)), split);
                }
                let folded = reduce3(rc, &std::array::from_fn(|w| word(&sums, w)));
                store2(dst, width, j, &xor2(&l, &folded));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::primitives::test_rng::Rng;

    // keep: (c) compare row kernels with arithmetic in the standard field basis.
    #[test]
    fn arithmetic_matches_the_standard_basis() {
        let mut rng = Rng::new(41);
        let s = rng.ext();
        let field = PowerField::new(s).unwrap();
        for (width, run) in [(1, 1), (2, 2), (3, 1), (12, 4), (16, 8), (64, 8)] {
            for _ in 0..3 {
                let mut elements = || {
                    let values = rng.ext_vec(width);
                    let mut encoded = vec![0; FIELD_WORDS * width];
                    for (j, &value) in values.iter().enumerate() {
                        set(&mut encoded, width, j, &field.encode(value));
                    }
                    (values, encoded)
                };
                let (weights, encoded_weights) = elements();
                let (constant, encoded_constant) = elements();
                let inputs: [_; 4] = std::array::from_fn(|_| elements());
                let rows = inputs.each_ref().map(|(_, row)| row.as_slice());
                let sources: Vec<_> = (0..width)
                    .step_by(run)
                    .map(|base| ((base + run) % width, base))
                    .collect();
                let split = field.split_row(&encoded_weights, width);
                let sums = field.quad_sums(&split, &encoded_constant, rows, width, run, &sources);
                assert_eq!(
                    sums,
                    field.quad_sums_portable(&split, &encoded_constant, rows, width, run, &sources)
                );

                let value = |picked: &[usize], scale: F128| -> F128 {
                    let row: Vec<F128> = (0..width)
                        .map(|j| picked.iter().map(|&i| inputs[i].0[j]).sum())
                        .collect();
                    (0..width)
                        .map(|j| {
                            (weights[j] * row[(j + run) % width] + scale * constant[j]) * row[j]
                        })
                        .sum()
                };
                let affine = |i| value(&[i], F128::one());
                let quadratic = |picked| value(picked, F128::zero());
                let expected = [
                    affine(0),
                    quadratic(&[0, 1]),
                    affine(2),
                    quadratic(&[2, 3]),
                    affine(1),
                    quadratic(&[0, 2]),
                    quadratic(&[1, 3]),
                    quadratic(&[0, 1, 2, 3]),
                ];
                let eval = PolyEval::new(s, 32);
                assert_eq!(sums.map(|sum| eval.eval(&sum)), expected);
                let direct =
                    field.row_sum(&split, &encoded_constant, rows[3], width, run, &sources);
                assert_eq!(eval.eval(&direct), affine(3));

                let pair = [rows[0], rows[1], rows[0], rows[1]];
                let sums = field.quad_sums(&split, &encoded_constant, pair, width, run, &sources);
                let [f0, q01, _, _, f1, _, _, _] = expected;
                let zero = F128::zero();
                assert_eq!(
                    sums.map(|sum| eval.eval(&sum)),
                    [f0, q01, f0, q01, f1, zero, zero, zero]
                );

                check_folds(&field, &inputs, width, [rng.ext(), rng.ext()]);
                let (mut fast, mut slow) = (vec![0u64; 2 * width], vec![0u64; 2 * width]);
                let wide: Vec<u64> = (0..3 * width).map(|_| rng.next_u64()).collect();
                field.reduce_row(&mut fast, &wide, width);
                field.reduce_row_portable(&mut slow, &wide, width);
                assert_eq!(fast, slow);
                let eval = PolyEval::new(s, 24);
                for j in 0..width {
                    let p = [wide[j], wide[width + j], wide[2 * width + j]];
                    assert_eq!(field.to_field(&get(&fast, width, j)), eval.eval(&p));
                }
            }
        }
    }

    // keep: (c) the factored sums equal the direct quadratic form, on the SIMD and portable paths.
    #[test]
    fn quad_sums_dickson_matches_quad_sums() {
        use crate::keccak::{along, shifted_lanes};
        let mut rng = Rng::new(73);
        let s = rng.ext();
        let field = PowerField::new(s).unwrap();
        let eval = PolyEval::new(s, 32);
        let shifted = shifted_lanes();

        let weights = rng.ext_vec(BITS);
        let kappa = rng.ext();
        let constant: Vec<F128> = (0..BITS)
            .map(|j| kappa * (weights[j] + weights[along(j, 2)]))
            .collect();

        let mut enc_w = vec![0u64; FIELD_WORDS * BITS];
        let mut enc_c = vec![0u64; FIELD_WORDS * BITS];
        for j in 0..BITS {
            set(&mut enc_w, BITS, j, &field.encode(weights[j]));
            set(&mut enc_c, BITS, j, &field.encode(constant[j]));
        }
        let split_w = field.split_row(&enc_w, BITS);
        let dickson = DicksonWeights::try_new(&field, &weights, &constant).expect("nonzero");

        let rows_owned: [Vec<u64>; 4] = std::array::from_fn(|_| {
            let mut buf = vec![0u64; FIELD_WORDS * BITS];
            for j in 0..BITS {
                set(&mut buf, BITS, j, &field.encode(rng.ext()));
            }
            buf
        });
        let rows = rows_owned.each_ref().map(Vec::as_slice);
        let pair = [rows[0], rows[1], rows[0], rows[1]];
        for rows in [rows, pair] {
            let expected = field
                .quad_sums(&split_w, &enc_c, rows, BITS, 64, &shifted)
                .map(|v| eval.eval(&v));
            let actual = field.quad_sums_dickson(&dickson, &eval, rows);
            assert_eq!(actual.map(|v| eval.eval(&v)), expected);

            // The dispatcher picks one kernel per host, so also run each supported one directly.
            let kernels = vec![field.quad_sums_dickson_portable(&dickson, rows)];
            #[cfg(target_arch = "x86_64")]
            #[expect(unsafe_code, reason = "each call follows its feature check")]
            let kernels = {
                let mut kernels = kernels;
                if has!("avx2") && has!("pclmulqdq") {
                    // SAFETY: the features were checked, and every row has `BITS` entries.
                    kernels.push(unsafe { x86::avx2::quad_sums_dickson(&field, &dickson, rows) });
                }
                if has!("avx512f") && has!("vpclmulqdq") {
                    // SAFETY: the features were checked, and every row has `BITS` entries.
                    kernels.push(unsafe { x86::avx512::quad_sums_dickson(&field, &dickson, rows) });
                }
                kernels
            };
            for (n, (acc, sq_acc)) in kernels.into_iter().enumerate() {
                let sums = field.finish_dickson(&dickson, &eval, acc, sq_acc);
                assert_eq!(sums.map(|v| eval.eval(&v)), expected, "kernel {n}");
            }
        }

        // With a zero weight, `try_new` may return no plan. A plan it returns must still match.
        for lane in 0..5 {
            let mut sparse = weights.clone();
            sparse[LANE_BITS * (5 + lane) + 7] = F128::zero();
            let Some(plan) = DicksonWeights::try_new(&field, &sparse, &constant) else {
                continue;
            };
            let mut enc_sparse = vec![0u64; FIELD_WORDS * BITS];
            for (j, &w) in sparse.iter().enumerate() {
                set(&mut enc_sparse, BITS, j, &field.encode(w));
            }
            let split_sparse = field.split_row(&enc_sparse, BITS);
            let expected = field
                .quad_sums(&split_sparse, &enc_c, rows, BITS, 64, &shifted)
                .map(|v| eval.eval(&v));
            let actual = field.quad_sums_dickson(&plan, &eval, rows);
            assert_eq!(actual.map(|v| eval.eval(&v)), expected, "lane {lane}");
        }
    }

    fn check_folds(
        field: &PowerField,
        inputs: &[(Vec<F128>, Vec<u64>); 4],
        width: usize,
        [u, v]: [F128; 2],
    ) {
        let rows = inputs.each_ref().map(|(_, row)| row.as_slice());
        let zero = F128::zero();
        let (mut fast, mut slow) = (vec![0; FIELD_WORDS * width], vec![0; FIELD_WORDS * width]);
        for u in [u, zero] {
            let challenge = field.encode(u);
            let pair = [(rows[1], &challenge)];
            field.fold_row(&mut fast, rows[0], pair, width);
            field.fold_row_portable(&mut slow, rows[0], pair, width);
            assert_eq!(fast, slow);
            for j in 0..width {
                let [t0, t1, _, _] = inputs.each_ref().map(|(values, _)| values[j]);
                assert_eq!(field.to_field(&get(&fast, width, j)), t0 + u * (t0 + t1));
            }
        }
        for (u, v) in [(u, v), (zero, v), (u, zero), (zero, zero)] {
            let [w1, w2, w3] =
                [u * (F128::one() + v), (F128::one() + u) * v, u * v].map(|w| field.encode(w));
            let quad = [(rows[1], &w1), (rows[2], &w2), (rows[3], &w3)];
            field.fold_row(&mut fast, rows[0], quad, width);
            field.fold_row_portable(&mut slow, rows[0], quad, width);
            assert_eq!(fast, slow);
            for j in 0..width {
                let [t0, t1, t2, t3] = inputs.each_ref().map(|(values, _)| values[j]);
                let low = t0 + u * (t0 + t1);
                let high = t2 + u * (t2 + t3);
                assert_eq!(
                    field.to_field(&get(&fast, width, j)),
                    low + v * (low + high)
                );
            }
        }
    }
}
