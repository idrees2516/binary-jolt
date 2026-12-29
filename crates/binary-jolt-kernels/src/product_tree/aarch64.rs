use super::{
    pattern::{lut_indices, Evaluation},
    Endpoint, ONE, ZERO,
};
use jolt_field::F128;
use std::arch::aarch64::{
    uint64x2_t, vdupq_n_u64, veorq_u64, vextq_u64, vgetq_lane_u64, vmull_high_p64, vmull_p64,
    vreinterpretq_p128_u64, vreinterpretq_p64_u64, vreinterpretq_u64_p128, vshlq_n_u64,
    vshrq_n_u64, vzip1q_u64, vzip2q_u64,
};

type V = uint64x2_t;

const MODULUS128: u64 = 0x87;

#[inline(always)]
fn pack(a: F128) -> V {
    // SAFETY: module cfg guarantees NEON and AES (PMULL).
    unsafe { vreinterpretq_u64_p128(a.to_raw()) }
}

#[inline(always)]
fn unpack(v: V) -> F128 {
    // SAFETY: module cfg guarantees NEON and AES (PMULL).
    unsafe { F128::from_raw(vreinterpretq_p128_u64(v)) }
}

#[inline(always)]
fn zero_v() -> V {
    // SAFETY: NEON is baseline on AArch64.
    unsafe { vdupq_n_u64(0) }
}

#[inline(always)]
fn xor2(a: V, b: V) -> V {
    // SAFETY: NEON is baseline on AArch64.
    unsafe { veorq_u64(a, b) }
}

#[inline(always)]
fn xor3(a: V, b: V, c: V) -> V {
    #[cfg(target_feature = "sha3")]
    // SAFETY: `target_feature = "sha3"` enables `veor3q_u64`.
    unsafe {
        std::arch::aarch64::veor3q_u64(a, b, c)
    }
    #[cfg(not(target_feature = "sha3"))]
    {
        xor2(xor2(a, b), c)
    }
}

#[inline(always)]
fn double_v(v: V) -> V {
    pack(crate::simd::double(unpack(v)))
}

#[inline(always)]
fn mul_x2_v(v: V) -> V {
    // SAFETY: module cfg guarantees NEON and AES (PMULL).
    unsafe {
        let top2 = vshrq_n_u64::<62>(v);
        let carry_hi = vextq_u64::<1>(zero_v(), top2);
        xor3(vshlq_n_u64::<2>(v), carry_hi, tail(top2))
    }
}

/// A multiplier with its `x^64` multiple precomputed, so each product costs
/// four PMULLs and one reduction.
#[derive(Clone, Copy)]
pub(super) struct Scalar {
    lo: V,
    hi: V,
}

impl Scalar {
    #[inline(always)]
    pub(super) fn new(r: F128) -> Self {
        // SAFETY: module cfg guarantees NEON and AES (PMULL).
        unsafe {
            let t = pack(r);
            let u = veorq_u64(low_to_high(t), tail(t));
            Self {
                lo: vzip1q_u64(t, u),
                hi: vzip2q_u64(t, u),
            }
        }
    }

    /// `self * rhs` before reduction, as `low + mid x^64`.
    #[inline(always)]
    fn products(self, rhs: V) -> (V, V) {
        // SAFETY: module cfg guarantees NEON and AES (PMULL).
        unsafe {
            let r_lo = vgetq_lane_u64::<0>(rhs);
            let p0 = vreinterpretq_u64_p128(vmull_p64(r_lo, vgetq_lane_u64::<0>(self.lo)));
            let p1 = vreinterpretq_u64_p128(vmull_high_p64(
                vreinterpretq_p64_u64(rhs),
                vreinterpretq_p64_u64(self.lo),
            ));
            let p2 = vreinterpretq_u64_p128(vmull_p64(r_lo, vgetq_lane_u64::<0>(self.hi)));
            let p3 = vreinterpretq_u64_p128(vmull_high_p64(
                vreinterpretq_p64_u64(rhs),
                vreinterpretq_p64_u64(self.hi),
            ));
            (veorq_u64(p0, p1), veorq_u64(p2, p3))
        }
    }

    #[inline(always)]
    fn mul(self, rhs: V) -> V {
        let (low, mid) = self.products(rhs);
        reduce(low, mid)
    }

    #[inline(always)]
    fn mul_add(self, addend: V, rhs: V) -> V {
        let (low, mid) = self.products(rhs);
        reduce(xor2(addend, low), mid)
    }

    #[inline(always)]
    pub(super) fn bind_row<const A: usize>(self, low: [F128; A], high: [F128; A]) -> [F128; A] {
        std::array::from_fn(|i| {
            let l = pack(low[i]);
            unpack(self.mul_add(l, xor2(l, pack(high[i]))))
        })
    }
}

/// Reduces `low + mid x^64` to 128 bits.
#[inline(always)]
fn reduce(low: V, mid: V) -> V {
    xor3(low, low_to_high(mid), tail(mid))
}

/// The four nodes of the quadratic `q` with `q(0) = p00`, `q(1) = p11` and
/// linear coefficient `middle`.
#[inline(always)]
fn nodes_from_basis(p00: V, p11: V, middle: V, endpoint: Endpoint) -> [F128; 4] {
    let p2 = xor3(p00, middle, p11);
    let delta = xor2(p00, p11);
    let at = endpoint.select(p00, p11);
    let two = xor3(p00, double_v(middle), mul_x2_v(p2));
    [
        unpack(at),
        unpack(p2),
        unpack(two),
        unpack(xor2(two, delta)),
    ]
}

#[inline(always)]
pub(super) fn quadratic_nodes([a, b, c]: [F128; 3], endpoint: Endpoint) -> [F128; 4] {
    let (a, b) = (pack(a), pack(b));
    nodes_from_basis(a, xor3(a, b, pack(c)), b, endpoint)
}

#[inline(always)]
fn pair_evals_endpoints(low: [F128; 2], high: [F128; 2], endpoint: Endpoint) -> [F128; 4] {
    let p00 = pack(low[0] * low[1]);
    let p11 = pack(high[0] * high[1]);
    let leading = pack((low[0] + high[0]) * (low[1] + high[1]));
    nodes_from_basis(p00, p11, xor3(p00, p11, leading), endpoint)
}

/// Factors `weight` into `(low[0], high[0])` so the caller can accumulate
/// `w_left[i] * right[i]` directly into `Sums` without an intermediate `mul_four`.
#[inline(always)]
pub(super) fn weighted_pair_evals(
    weight: F128,
    low: [F128; 4],
    high: [F128; 4],
    endpoint: Endpoint,
) -> [[F128; 4]; 2] {
    let ws = Scalar::new(weight);
    let wl0 = unpack(ws.mul(pack(low[0])));
    let wh0 = unpack(ws.mul(pack(high[0])));
    let w_left = pair_evals_endpoints([wl0, low[1]], [wh0, high[1]], endpoint);
    let right = pair_evals_endpoints([low[2], low[3]], [high[2], high[3]], endpoint);
    [w_left, right]
}

/// `q(0)`, `q(1)` and the linear coefficient of a pair's quadratic, read from
/// its lookup table.
#[inline(always)]
fn lut_basis(lut: &[F128; 256], bits: usize, a: usize, b: usize) -> (V, V, V) {
    let [i00, i11, i01, i10] = lut_indices(bits, a, b);
    (
        pack(lut[i00]),
        pack(lut[i11]),
        xor2(pack(lut[i01]), pack(lut[i10])),
    )
}

#[inline(always)]
fn lut_pair_nodes(
    lut: &[F128; 256],
    bits: usize,
    a: usize,
    b: usize,
    endpoint: Endpoint,
) -> [F128; 4] {
    let (p00, p11, middle) = lut_basis(lut, bits, a, b);
    nodes_from_basis(p00, p11, middle, endpoint)
}

/// Factors `weight` into the 3-element left LUT basis `(p00, p11, middle)`
/// so the caller accumulates `w_left[i] * right[i]` directly into `Sums`.
#[inline(always)]
pub(super) fn weighted_lut_nodes(
    weight: F128,
    left: &[F128; 256],
    right: &[F128; 256],
    bits: usize,
    [a, b, c, d]: [usize; 4],
    endpoint: Endpoint,
) -> [[F128; 4]; 2] {
    let (p00, p11, middle) = lut_basis(left, bits, a, b);
    let ws = Scalar::new(weight);
    let w_left = nodes_from_basis(ws.mul(p00), ws.mul(p11), ws.mul(middle), endpoint);
    let right = lut_pair_nodes(right, bits, c, d, endpoint);
    [w_left, right]
}

#[inline(always)]
fn tail(v: V) -> V {
    // SAFETY: module cfg guarantees NEON and AES (PMULL).
    unsafe {
        let mod_v = vdupq_n_u64(MODULUS128);
        vreinterpretq_u64_p128(vmull_high_p64(
            vreinterpretq_p64_u64(v),
            vreinterpretq_p64_u64(mod_v),
        ))
    }
}

#[inline(always)]
fn low_to_high(v: V) -> V {
    // SAFETY: NEON is baseline on AArch64.
    unsafe { vextq_u64::<1>(zero_v(), v) }
}

/// Two scalars whose products share one reduction.
#[derive(Clone, Copy)]
struct ScalarPair(Scalar, Scalar);

impl ScalarPair {
    #[inline(always)]
    fn new(c0: F128, c1: F128) -> Self {
        Self(Scalar::new(c0), Scalar::new(c1))
    }

    /// Computes `addend + c0 * x0 + c1 * x1` with one shared reduction.
    #[inline(always)]
    fn mul_add2(self, addend: V, x0: V, x1: V) -> V {
        let (low0, mid0) = self.0.products(x0);
        let (low1, mid1) = self.1.products(x1);
        reduce(xor3(addend, low0, low1), xor2(mid0, mid1))
    }
}

#[inline(always)]
fn nibble_sums(s: &[V; 16]) -> (V, V, V, V, V) {
    let t0 = xor2(s[0], s[8]);
    let t1 = xor2(s[1], s[9]);
    let t2 = xor2(s[2], s[10]);
    let t3 = xor2(s[3], s[11]);
    let t4 = xor2(s[4], s[12]);
    let t5 = xor2(s[5], s[13]);
    let t6 = xor2(s[6], s[14]);
    let t7 = xor2(s[7], s[15]);
    let m3 = xor3(
        xor3(s[8], s[9], s[10]),
        xor3(s[11], s[12], s[13]),
        xor2(s[14], s[15]),
    );

    let u0 = xor2(t0, t4);
    let u1 = xor2(t1, t5);
    let u2 = xor2(t2, t6);
    let u3 = xor2(t3, t7);
    let m2 = xor2(xor2(t4, t5), xor2(t6, t7));

    let m_all = xor2(xor2(u0, u1), xor2(u2, u3));
    let m1 = xor2(u2, u3);
    let m0 = xor2(u1, u3);
    (m_all, m0, m1, m2, m3)
}

#[inline(always)]
fn contract_nibble(sums: (V, V, V, V, V), sc: ScalarPair, kind: Evaluation) -> V {
    let (m_all, m0, m1, m2, m3) = sums;
    match kind {
        Evaluation::Endpoint(Endpoint::Zero) => sc.mul_add2(m_all, m0, m1),
        Evaluation::Endpoint(Endpoint::One) => sc.mul_add2(m_all, m2, m3),
        Evaluation::Leading => sc.mul_add2(zero_v(), xor2(m0, m2), xor2(m1, m3)),
        Evaluation::Two => sc.mul_add2(
            m_all,
            xor2(m0, double_v(xor2(m0, m2))),
            xor2(m1, double_v(xor2(m1, m3))),
        ),
        Evaluation::Three => sc.mul_add2(
            m_all,
            xor2(m2, double_v(xor2(m0, m2))),
            xor2(m3, double_v(xor2(m1, m3))),
        ),
    }
}

/// Active pairs from which round 1 sums the pair weights into the joint
/// pattern table and contracts it with [`contract_half_joint`]. The
/// contraction makes one fixed pass over the 65,536-entry table, so it
/// replaces the half buckets only for groups with many pairs.
pub(super) const HALF_JOINT_MIN_PAIRS: usize = 4096;

/// Contracts the 65,536-entry joint pattern table of round 1 over leaf
/// children at arity four by factoring each row's affine 4-bit evaluation.
///
/// Each row's table must have entry 0 equal to one and entries summing to
/// zero, as the round-0 bind leaves it: the contraction never reads entry 3,
/// which these determine. Debug asserts check both.
///
/// Key layout matches `PatternRounds::visit_bytes::<2>`:
/// `key = (b << 12) | (a << 8) | (d << 4) | c` for rows `(0, 1, 2, 3)`.
pub(super) fn contract_half_joint(
    joint: &[F128],
    tables: &[F128],
    endpoint: Endpoint,
) -> Option<[F128; 4]> {
    debug_assert_eq!(joint.len(), 1 << 16);
    debug_assert_eq!(tables.len(), 16);
    for row in tables.as_chunks::<4>().0 {
        debug_assert_eq!(row[0], ONE);
        debug_assert_eq!(row[0] + row[1] + row[2] + row[3], ZERO);
    }

    let sc0 = ScalarPair::new(tables[1] + ONE, tables[2] + ONE);
    let sc1 = ScalarPair::new(tables[5] + ONE, tables[6] + ONE);
    let sc2 = ScalarPair::new(tables[9] + ONE, tables[10] + ONE);
    let sc3 = ScalarPair::new(tables[13] + ONE, tables[14] + ONE);

    let zero = zero_v();
    let mut lo_evals = [[ZERO; 256]; 4];
    let ep_one = matches!(endpoint, Endpoint::One);

    for (lo, lo_block) in joint.as_chunks::<256>().0.iter().enumerate() {
        let mut t_ep = [zero; 16];
        let mut t_inf = [zero; 16];
        let mut t_2 = [zero; 16];
        let mut t_3 = [zero; 16];
        for (d, slice) in lo_block.as_chunks::<16>().0.iter().enumerate() {
            let sums = nibble_sums(&slice.map(pack));
            let v0 = contract_nibble(sums, sc2, Evaluation::Endpoint(Endpoint::Zero));
            let v_inf = contract_nibble(sums, sc2, Evaluation::Leading);
            let v2 = xor2(v0, double_v(v_inf));
            t_ep[d] = if ep_one { xor2(v0, v_inf) } else { v0 };
            t_inf[d] = v_inf;
            t_2[d] = v2;
            t_3[d] = xor2(v2, v_inf);
        }
        lo_evals[0][lo] = unpack(contract_nibble(
            nibble_sums(&t_ep),
            sc3,
            Evaluation::Endpoint(endpoint),
        ));
        lo_evals[1][lo] = unpack(contract_nibble(
            nibble_sums(&t_inf),
            sc3,
            Evaluation::Leading,
        ));
        lo_evals[2][lo] = unpack(contract_nibble(nibble_sums(&t_2), sc3, Evaluation::Two));
        lo_evals[3][lo] = unpack(contract_nibble(nibble_sums(&t_3), sc3, Evaluation::Three));
    }

    let kinds = [
        Evaluation::Endpoint(endpoint),
        Evaluation::Leading,
        Evaluation::Two,
        Evaluation::Three,
    ];
    let mut out = [ZERO; 4];
    for (e, &kind) in kinds.iter().enumerate() {
        let mut b_evals = [zero; 16];
        for (b, slice) in lo_evals[e].as_chunks::<16>().0.iter().enumerate() {
            b_evals[b] = contract_nibble(nibble_sums(&slice.map(pack)), sc0, kind);
        }
        out[e] = unpack(contract_nibble(nibble_sums(&b_evals), sc1, kind));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::product_tree::{mul_four, pair_evals};

    fn xorshift(mut seed: u128) -> impl FnMut() -> F128 {
        move || {
            seed ^= seed << 23;
            seed ^= seed >> 17;
            seed ^= seed << 26;
            F128::from_raw(seed)
        }
    }

    // keep: (c) Factored nibble contraction of round-1 joint buckets matches direct pair_evals sum.
    #[test]
    fn contract_half_joint_matches_pair_evals_reference() {
        let mut next = xorshift(0x517c_c1b7_2722_0a95_9e37_79b9_7f4a_7c15);
        let rho = next();
        let bases = [next(), next(), next(), next()];
        let mut tables = [ZERO; 16];
        for (h, &base) in bases.iter().enumerate() {
            tables[4 * h] = ONE;
            tables[4 * h + 1] = base + rho * (base + ONE);
            tables[4 * h + 2] = ONE + rho * (base + ONE);
            tables[4 * h + 3] = base;
        }
        let mut joint = vec![ZERO; 1 << 16];
        for i in 0usize..2048 {
            let key = (next().to_raw() as usize) & 0xffff;
            joint[key] += if i.is_multiple_of(4) { ZERO } else { next() };
        }
        for endpoint in [Endpoint::Zero, Endpoint::One] {
            let half = |t: &[F128], pattern: usize| {
                let (first, second) = t.split_at(4);
                let values = [first[pattern & 3], second[(pattern >> 4) & 3]];
                let slopes = [
                    values[0] + first[(pattern >> 2) & 3],
                    values[1] + second[pattern >> 6],
                ];
                pair_evals(values, slopes, endpoint)
            };
            let (low, high) = tables.split_at(8);
            let mut expected = [ZERO; 4];
            for (key, &weight) in joint.iter().enumerate() {
                if weight == ZERO {
                    continue;
                }
                let prod = mul_four(half(low, key >> 8), half(high, key & 0xff));
                for e in 0..4 {
                    expected[e] += prod[e] * weight;
                }
            }
            assert_eq!(
                contract_half_joint(&joint, &tables, endpoint),
                Some(expected)
            );
        }
    }

    // keep: (c) NEON binds and quadratic nodes match direct polynomial evaluation, and weighted pair and LUT factors match products of pair_evals.
    #[test]
    fn neon_kernels_match_polynomial_evaluation() {
        let mut next = xorshift(0x243f_6a88_85a3_08d3_1319_8a2e_0370_7344);
        let x = F128::from_raw(2);
        let point = |endpoint| match endpoint {
            Endpoint::Zero => ZERO,
            Endpoint::One => ONE,
        };
        let r = next();
        let scalar = Scalar::new(r);
        for _ in 0..64 {
            let weight = next();
            let low: [F128; 4] = std::array::from_fn(|_| next());
            let high: [F128; 4] = std::array::from_fn(|_| next());
            let expected_bind: [F128; 4] = std::array::from_fn(|i| low[i] + r * (low[i] + high[i]));
            assert_eq!(scalar.bind_row(low, high), expected_bind);

            let [a, b, c] = [low[0], low[1], low[2]];
            let q = |t: F128| a + t * (b + t * c);
            for ep in [Endpoint::Zero, Endpoint::One] {
                let expected = [q(point(ep)), c, q(x), q(x + ONE)];
                assert_eq!(quadratic_nodes([a, b, c], ep), expected);

                let slopes: [F128; 4] = std::array::from_fn(|i| low[i] + high[i]);
                let left = pair_evals([low[0], low[1]], [slopes[0], slopes[1]], ep);
                let right = pair_evals([low[2], low[3]], [slopes[2], slopes[3]], ep);
                let expected = mul_four(left, right).map(|v| weight * v);
                let [wl, wr] = weighted_pair_evals(weight, low, high, ep);
                assert_eq!(mul_four(wl, wr), expected);
            }
        }
        // Each lookup table is the outer product `lut[i << 4 | j] = t0[i] t1[j]`
        // of two rows' 4-bit tables, so a pair's product factors into the rows.
        let rows: [[F128; 16]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| next()));
        let lut = |t0: &[F128; 16], t1: &[F128; 16]| -> [F128; 256] {
            std::array::from_fn(|k| t0[k >> 4] * t1[k & 15])
        };
        let (lut_l, lut_r) = (lut(&rows[0], &rows[1]), lut(&rows[2], &rows[3]));
        for ep in [Endpoint::Zero, Endpoint::One] {
            let pair = |t0: &[F128; 16], t1: &[F128; 16], p0: usize, p1: usize| {
                let values = [t0[p0 & 15], t1[p1 & 15]];
                let slopes = [values[0] + t0[p0 >> 4], values[1] + t1[p1 >> 4]];
                pair_evals(values, slopes, ep)
            };
            for [a, b, c, d] in [
                [0, 0, 0, 0],
                [0x3a, 0xf1, 0x84, 0x0c],
                [0xff, 0xaa, 0x55, 0x77],
            ] {
                let weight = next();
                let expected = mul_four(
                    pair(&rows[0], &rows[1], a, b),
                    pair(&rows[2], &rows[3], c, d),
                )
                .map(|v| weight * v);
                let [wl, wr] = weighted_lut_nodes(weight, &lut_l, &lut_r, 4, [a, b, c, d], ep);
                assert_eq!(mul_four(wl, wr), expected);
            }
        }
    }
}
