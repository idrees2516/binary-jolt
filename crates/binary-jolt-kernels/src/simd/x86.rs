use super::{Row, F128, ZERO};
use std::arch::x86_64::*;
use std::mem::transmute;

mod kernels;
#[cfg(test)]
mod tests;

// The three polynomials multiply 1, x^64 and x^128 respectively. Keeping
// them separate saves both lane shifts until the end of an equality block.
#[derive(Clone, Copy, Default)]
pub(crate) struct Sums([Row; 3]);

#[inline(always)]
fn wide() -> bool {
    is_x86_feature_detected!("avx512f")
        && is_x86_feature_detected!("avx512bw")
        && is_x86_feature_detected!("avx512vl")
        && is_x86_feature_detected!("vpclmulqdq")
}

#[inline(always)]
fn narrow() -> bool {
    is_x86_feature_detected!("avx2") && is_x86_feature_detected!("pclmulqdq")
}

// is_x86_feature_detected! folds to true for features enabled at compile time.
macro_rules! dispatch {
    ($width:expr, $name:ident $(::<$n:ident>)? ($($arg:expr),*)) => {{
        // SAFETY: each branch checks the complete target-feature set of its
        // backend. Loads and stores use fixed-size arrays with no alignment requirement.
        unsafe {
            if $width >= 4 && wide() {
                if is_x86_feature_detected!("gfni") {
                    Some(gfni::$name $(::<$n>)? ($($arg),*))
                } else {
                    Some(avx512::$name $(::<$n>)? ($($arg),*))
                }
            } else if narrow() {
                if is_x86_feature_detected!("vpclmulqdq") {
                    Some(vp256::$name $(::<$n>)? ($($arg),*))
                } else {
                    Some(avx2::$name $(::<$n>)? ($($arg),*))
                }
            } else {
                None
            }
        }
    }};
}

macro_rules! entry {
    ($name:ident $(<const $n:ident: usize>)? ($($arg:ident: $ty:ty),*) -> $result:ty, $width:expr) => {
        #[inline(always)]
        pub(crate) fn $name $(<const $n: usize>)? ($($arg: $ty),*) -> Option<$result> {
            dispatch!($width, $name $(::<$n>)? ($($arg),*))
        }
    };
}
entry!(mul(a: Row, b: Row) -> Row, 4);
entry!(mul_x(a: Row) -> Row, 4);
entry!(mul_word(a: Row, b: [u64; 4]) -> Row, 4);
entry!(xor<const N: usize>(a: [F128; N], b: [F128; N]) -> [F128; N], N);
entry!(bind<const N: usize>(a: [F128; N], b: [F128; N], r: F128) -> [F128; N], N);
entry!(
    fold_to(out: &mut [F128], input: &[F128], r: F128) -> (),
    out.len()
);
entry!(fold(values: &mut [F128], r: F128) -> (), values.len() / 2);
entry!(
    scale(out: &mut [F128], input: &[F128], r: F128) -> (),
    out.len()
);
entry!(
    split(low: &mut [F128], high: &mut [F128], r: F128) -> (),
    low.len()
);
entry!(
    xor_assign(out: &mut [F128], input: &[F128]) -> (),
    out.len()
);
entry!(combine<const N: usize>(out: &mut [F128], columns: [(&[F128], F128); N]) -> (), out.len());
entry!(marginals<const N: usize>(buckets: &[F128]) -> [F128; N], buckets.len());
entry!(dot(a: &[F128], b: &[F128]) -> F128, a.len());
entry!(delta_sums<const N: usize>(values: &[F128], weights: [&[F128]; N]) -> [F128; N], values.len()/2);

#[inline(always)]
pub(crate) fn weighted_pair_evals(
    weight: F128,
    low: Row,
    high: Row,
    endpoint_one: bool,
) -> Option<[Row; 2]> {
    // SAFETY: each branch checks the complete target-feature set of its backend.
    unsafe {
        if wide() {
            if is_x86_feature_detected!("gfni") {
                Some(gfni::weighted_pair_evals(weight, low, high, endpoint_one))
            } else {
                Some(avx512::weighted_pair_evals(weight, low, high, endpoint_one))
            }
        } else {
            None
        }
    }
}

#[inline]
pub(crate) fn pair_sums<const ONE: bool>(a: &[F128], b: &[F128]) -> Option<[F128; 3]> {
    dispatch!(a.len() / 2, pair_sums::<ONE>(a, b))
}

#[inline]
pub(crate) fn residuals<const ONE: bool>(
    a: &[[F128; 2]],
    b: &[[F128; 2]],
    c: &[[F128; 2]],
    weights: &[F128],
) -> Option<[F128; 3]> {
    dispatch!(weights.len(), residuals::<ONE>(a, b, c, weights))
}

impl Sums {
    #[inline(always)]
    pub(crate) fn fmadd<const N: usize>(&mut self, a: Row, b: Row) {
        const { assert!(N == 2 || N == 4) };
        if dispatch!(N, fmadd::<N>(self, a, b)).is_none() {
            for i in 0..N {
                self.0[0][i] += a[i] * b[i];
            }
        }
    }

    #[inline]
    pub(crate) fn reduce(self) -> Row {
        dispatch!(4, finish(self)).unwrap_or(self.0[0])
    }
}

#[target_feature(enable = "avx2,pclmulqdq")]
#[inline]
fn paired<const IMM: i32>(a: __m256i, b: __m256i) -> __m256i {
    let low = _mm_clmulepi64_si128::<IMM>(_mm256_castsi256_si128(a), _mm256_castsi256_si128(b));
    let high = _mm_clmulepi64_si128::<IMM>(
        _mm256_extracti128_si256::<1>(a),
        _mm256_extracti128_si256::<1>(b),
    );
    _mm256_set_m128i(high, low)
}

// GFNI row 7-i holds the input-bit mask for output bit i. The last byte
// carries beyond x^127, requiring a second multiplication by x^7+x^2+x+1.
const fn matrix(overflow: bool, shift: u32) -> i64 {
    let mut m = 0u64;
    let mut bit = 0;
    while bit < 8 {
        let image = if overflow {
            (0x87u64 << bit) >> 8
        } else {
            1 << bit
        };
        let image = image ^ (image << 1) ^ (image << 2) ^ (image << 7);
        let mut row = 0;
        while row < 8 {
            m |= ((image >> (shift + row)) & 1) << (8 * (7 - row) + bit);
            row += 1;
        }
        bit += 1;
    }
    m as i64
}

#[target_feature(enable = "avx512f,avx512bw,avx512vl,vpclmulqdq,gfni")]
#[inline]
fn affine(low: __m512i, high: __m512i) -> __m512i {
    const LO: i64 = matrix(false, 0);
    const HI: i64 = matrix(false, 8);
    const O0: i64 = matrix(true, 0);
    const O1: i64 = matrix(true, 8);
    let head = _mm512_gf2p8affine_epi64_epi8::<0>(high, _mm512_set1_epi64(LO));
    let carry = _mm512_gf2p8affine_epi64_epi8::<0>(high, _mm512_set1_epi64(HI));
    let last = _mm512_srli_epi64::<56>(_mm512_shuffle_epi32::<0xee>(high));
    let tail =
        _mm512_gf2p8affine_epi64_epi8::<0>(last, _mm512_set_epi64(O1, O0, O1, O0, O1, O0, O1, O0));
    let wrap = _mm512_unpacklo_epi8(tail, _mm512_bsrli_epi128::<8>(tail));
    _mm512_ternarylogic_epi64::<0x96>(
        _mm512_xor_si512(low, head),
        _mm512_bslli_epi128::<1>(carry),
        wrap,
    )
}

#[target_feature(enable = "avx2")]
#[inline]
fn xor3_256(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
    _mm256_xor_si256(a, _mm256_xor_si256(b, c))
}

#[target_feature(enable = "avx512f")]
#[inline]
fn xor3_512(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}

macro_rules! fold_high {
    (shifts, $low:expr, $high:expr) => {{
        let carries = xor3(shr::<63>($high), shr::<62>($high), shr::<57>($high));
        xor3(
            $low,
            taps($high),
            add(left::<8>(carries), taps(right::<8>(carries))),
        )
    }};
    (affine, $low:expr, $high:expr) => {
        affine($low, $high)
    };
}

macro_rules! narrow_backend {
    ($module:ident, $features:literal, $clmul:ident) => {
        mod $module {
            use super::*;
            use super::{xor3_256 as xor3, $clmul as clmul};
            use std::arch::x86_64::{
                _mm256_shuffle_epi32 as shuffle, _mm256_slli_epi64 as shl,
                _mm256_slli_si256 as left, _mm256_srli_epi64 as shr, _mm256_srli_si256 as right,
                _mm256_xor_si256 as add,
            };
            kernels::implement!($features, __m256i, 2, shifts);
        }
    };
}

/// Multiplies each 128-bit lane by `x^SHL`; `SHR` is `64 - SHL`. One fold of the
/// carry suffices while `SHL <= 57`, so that `carry * 0x87` fits in one word.
#[target_feature(enable = "avx512f,avx512bw,avx512vl")]
#[inline]
fn mul_x_pow_256<const SHL: i32, const SHR: i32>(v: __m256i) -> __m256i {
    const { assert!(SHL + SHR == 64 && SHL <= 57) };
    let carries = _mm256_srli_epi64::<SHR>(v);
    let wrap = _mm256_srli_si256::<8>(carries);
    let taps = _mm256_ternarylogic_epi64::<0x96>(
        _mm256_xor_si256(wrap, _mm256_slli_epi64::<1>(wrap)),
        _mm256_slli_epi64::<2>(wrap),
        _mm256_slli_epi64::<7>(wrap),
    );
    _mm256_ternarylogic_epi64::<0x96>(
        _mm256_slli_epi64::<SHL>(v),
        _mm256_slli_si256::<8>(carries),
        taps,
    )
}

macro_rules! wide_backend {
    ($module:ident, $features:literal, $reduce:ident) => {
        mod $module {
            use super::xor3_512 as xor3;
            use super::*;
            use std::arch::x86_64::{
                _mm512_bslli_epi128 as left, _mm512_bsrli_epi128 as right,
                _mm512_clmulepi64_epi128 as clmul, _mm512_shuffle_epi32 as shuffle,
                _mm512_slli_epi64 as shl, _mm512_srli_epi64 as shr, _mm512_xor_si512 as add,
            };
            kernels::implement!($features, __m512i, 4, $reduce);

            /// Returns rows `a` and `b` with `a[i] * b[i]` equal to `weight` times node `i` of the
            /// product tree's `product_evals(low, low + high, endpoint)`. Over the four lanes,
            /// node 0 multiplies the endpoint values (`high` if `endpoint_one`, else `low`),
            /// node 1 the slopes, and nodes 2 and 3 the values at `x` and `x + 1`. Multiplying
            /// `weight` into lane 0 first takes two 4-wide products; scaling the unweighted
            /// result takes three.
            #[inline]
            #[target_feature(enable = $features)]
            pub(super) fn weighted_pair_evals(
                weight: F128,
                low: Row,
                high: Row,
                endpoint_one: bool,
            ) -> [Row; 2] {
                let low_v = pack(low);
                let high_v = pack(high);
                let low_lo = _mm512_castsi512_si256(low_v);
                let low_hi = _mm512_extracti64x4_epi64::<1>(low_v);
                let high_lo = _mm512_castsi512_si256(high_v);
                let high_hi = _mm512_extracti64x4_epi64::<1>(high_v);

                // SAFETY: F128 is transparent over u128, which has the size of one 128-bit register.
                let w_128 = unsafe { transmute::<F128, __m128i>(weight) };
                let w_256 = _mm256_broadcastsi128_si256(w_128);
                let l0_h0 = _mm256_permute2x128_si256::<0x20>(low_lo, high_lo);
                let l1_h1 = _mm256_permute2x128_si256::<0x31>(low_lo, high_lo);
                let l2_h2 = _mm256_permute2x128_si256::<0x20>(low_hi, high_hi);
                let l3_h3 = _mm256_permute2x128_si256::<0x31>(low_hi, high_hi);

                let a1 = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(w_256), l2_h2);
                let b1 = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(l0_h0), l3_h3);
                let r1 = product(a1, b1);

                let wl0_wh0 = _mm512_castsi512_si256(r1);
                let wd0 = _mm_xor_si128(
                    _mm256_castsi256_si128(wl0_wh0),
                    _mm256_extracti128_si256::<1>(wl0_wh0),
                );
                let d2 = _mm_xor_si128(
                    _mm256_castsi256_si128(l2_h2),
                    _mm256_extracti128_si256::<1>(l2_h2),
                );
                let d1 = _mm_xor_si128(
                    _mm256_castsi256_si128(l1_h1),
                    _mm256_extracti128_si256::<1>(l1_h1),
                );
                let d3 = _mm_xor_si128(
                    _mm256_castsi256_si128(l3_h3),
                    _mm256_extracti128_si256::<1>(l3_h3),
                );
                let a2 = _mm512_inserti64x4::<1>(
                    _mm512_castsi256_si512(wl0_wh0),
                    _mm256_set_m128i(d2, wd0),
                );
                let b2 = _mm512_inserti64x4::<1>(
                    _mm512_castsi256_si512(l1_h1),
                    _mm256_set_m128i(d3, d1),
                );
                let r2 = product(a2, b2);

                let w_01 = _mm512_castsi512_si256(r2);
                let q_01 = _mm512_extracti64x4_epi64::<1>(r1);
                let p2_wq = _mm512_extracti64x4_epi64::<1>(r2);

                let p00_wq = _mm256_permute2x128_si256::<0x20>(w_01, q_01);
                let p11_wq = _mm256_permute2x128_si256::<0x31>(w_01, q_01);
                let delta_wq = _mm256_xor_si256(p00_wq, p11_wq);
                let p1_wq = _mm256_xor_si256(delta_wq, p2_wq);
                let at_wq = if endpoint_one { p11_wq } else { p00_wq };
                let two_wq = _mm256_ternarylogic_epi64::<0x96>(
                    p00_wq,
                    mul_x_pow_256::<1, 63>(p1_wq),
                    mul_x_pow_256::<2, 62>(p2_wq),
                );
                let three_wq = _mm256_xor_si256(two_wq, delta_wq);

                let lo_w = _mm256_permute2x128_si256::<0x20>(at_wq, p2_wq);
                let lo_q = _mm256_permute2x128_si256::<0x31>(at_wq, p2_wq);
                let hi_w = _mm256_permute2x128_si256::<0x20>(two_wq, three_wq);
                let hi_q = _mm256_permute2x128_si256::<0x31>(two_wq, three_wq);
                [
                    unpack(_mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo_w), hi_w)),
                    unpack(_mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo_q), hi_q)),
                ]
            }
        }
    };
}

narrow_backend!(avx2, "avx2,pclmulqdq", paired);
narrow_backend!(vp256, "avx2,pclmulqdq,vpclmulqdq", _mm256_clmulepi64_epi128);
wide_backend!(avx512, "avx512f,avx512bw,avx512vl,vpclmulqdq", shifts);
wide_backend!(gfni, "avx512f,avx512bw,avx512vl,vpclmulqdq,gfni", affine);
