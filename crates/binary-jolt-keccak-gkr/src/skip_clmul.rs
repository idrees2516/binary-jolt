// Adapted from leanEthereum/leanVM skip_clmul.rs at 84780fb42 (Tom Wambsgans and Nicolas Consigny).
// SPDX-License-Identifier: MIT OR Apache-2.0
//! The four bit-level rounds' sums over a block, by carry-less products on registers of
//! `L` slice lanes (AVX2+PCLMULQDQ, AVX2+VPCLMULQDQ, and AVX-512+VPCLMULQDQ, where GFNI
//! is not enabled).
//!
//! A register holds one value of `L` slices, a word each, so the extension is a sum of
//! registers and a slot's products are a register's lanes, at `L` positions' weights at once.
//!
//! A row's sum `sum over x of w[x] e[x + 1] e[x + 2]` is factored into three terms:
//! `e[2] (w[0] e[1] + w[1] e[3]) + e[4] (w[2] e[3] + w[3] e[0]) + w[4] (e[0] e[1])`.
//! The two cofactors are linear in the embeddings, so they are multiplied out on the group's
//! 16 packs and extended like them (3 words each), cutting slot products from 15 to 9 per slice.

use std::arch::is_x86_feature_detected as has;

use crate::basis::carry;
use crate::keccak::BITS;
use crate::kernels::skip_words::{SkipBlock as ScalarBlock, SkipWeights as ScalarWeights};
use crate::kernels::{mixed_slot, GROUP, LOW_AT, MIXED, MIXED_PADDED, PACKS, SUMS_AT};
use crate::primitives::packed::FIELD_WORDS;
use crate::prover::{row_positions, words};
use crate::rmfe::EMBED_BITS;
use crate::witness::BLOCK_WORDS;

use avx2_pclmul::State as PclmulState;
use avx2_vpclmul::State as VpclmulState;
use avx512::State as Avx512State;

/// Words of a cofactor: a 128-bit weight times a 24-bit embedding has degree <= 150 < 192.
const WORDS: usize = FIELD_WORDS + 1;
const _: () = assert!(
    2 * (EMBED_BITS - 1) < 64,
    "a product of two embeddings fits in one word"
);
const _: () = assert!(
    64 * FIELD_WORDS - 1 + (EMBED_BITS - 1) < 64 * WORDS,
    "a weight times an embedding fits in WORDS words"
);
const _: () = assert!(
    64 * FIELD_WORDS - 1 + 2 * (EMBED_BITS - 1) < 64 * WORDS,
    "a slot sum fits in WORDS words"
);

/// Position weights laid out by word for contiguous slice loads, plus scalar fallback view.
pub(crate) struct SkipWeights<'a> {
    by_word: [Vec<u64>; FIELD_WORDS],
    raw: ScalarWeights<'a>,
}

impl<'a> SkipWeights<'a> {
    pub(crate) fn new(weights: &'a [[u64; FIELD_WORDS]]) -> Self {
        Self {
            by_word: std::array::from_fn(|k| weights[..BITS].iter().map(|w| w[k]).collect()),
            raw: ScalarWeights::new(weights),
        }
    }
}

/// Runtime-dispatched block Skip state for x86-64 without compile-time GFNI.
pub(crate) enum SkipBlock<'a> {
    Avx512(Box<Avx512State<'a>>),
    Avx2Vpclmul(Box<VpclmulState<'a>>),
    Avx2Pclmul(Box<PclmulState<'a>>),
    Scalar(Box<ScalarBlock<'a>>),
}

impl<'a> SkipBlock<'a> {
    pub(crate) fn new(weights: &'a SkipWeights<'a>) -> Self {
        if has!("avx512f") && has!("avx512bw") && has!("vpclmulqdq") {
            // SAFETY: this branch checked AVX-512F, AVX-512BW and VPCLMULQDQ.
            Self::Avx512(unsafe { Avx512State::new(&weights.by_word) })
        } else if has!("avx2") && has!("vpclmulqdq") {
            // SAFETY: this branch checked AVX2 and VPCLMULQDQ.
            Self::Avx2Vpclmul(unsafe { VpclmulState::new(&weights.by_word) })
        } else if has!("avx2") && has!("pclmulqdq") {
            // SAFETY: this branch checked AVX2 and PCLMULQDQ.
            Self::Avx2Pclmul(unsafe { PclmulState::new(&weights.by_word) })
        } else {
            Self::Scalar(ScalarBlock::new(&weights.raw))
        }
    }

    pub(crate) fn run(&mut self, block: &[u64]) {
        match self {
            Self::Avx512(state) => {
                // SAFETY: `SkipBlock::new` checked AVX-512F, AVX-512BW, and VPCLMULQDQ.
                unsafe { avx512::run(state, block) };
            }
            Self::Avx2Vpclmul(state) => {
                // SAFETY: `SkipBlock::new` checked AVX2 and VPCLMULQDQ.
                unsafe { avx2_vpclmul::run(state, block) };
            }
            Self::Avx2Pclmul(state) => {
                // SAFETY: `SkipBlock::new` checked AVX2 and PCLMULQDQ.
                unsafe { avx2_pclmul::run(state, block) };
            }
            Self::Scalar(state) => state.run(block),
        }
    }

    pub(crate) fn get(&self, i: usize) -> [u64; WORDS] {
        match self {
            Self::Avx512(state) => state.get(i),
            Self::Avx2Vpclmul(state) => state.get(i),
            Self::Avx2Pclmul(state) => state.get(i),
            Self::Scalar(state) => state.get(i),
        }
    }
}

/// An x86 register that only [`Lane::load`] and [`Lane::zero`] make: its field is private to this
/// module, and both require a CPU with every instruction the implementation uses. The other
/// methods take a register, so they are safe.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub(crate) struct Register<T>(T);

/// A register of 64-bit words.
pub(crate) trait Lane: Copy {
    /// # Safety
    /// The CPU must support every instruction of this implementation, and the register's words
    /// must be readable at `p`.
    unsafe fn load(p: *const u64) -> Self;
    /// # Safety
    /// The CPU must support every instruction of this implementation.
    unsafe fn zero() -> Self;
    fn xor(self, other: Self) -> Self;
    fn clmul<const IMM: i32>(self, other: Self) -> Self;
    fn unpacklo(self, other: Self) -> Self;
    fn unpackhi(self, other: Self) -> Self;
    fn sum(self) -> u128;
}

/// The four low binary assignments at the `k`-th of the nine points of the two high variables.
#[inline(always)]
fn high_points<V: Lane>(v: &[V; GROUP], k: usize) -> [V; 4] {
    let mut w = [v[0]; 4];
    for (l, w) in w.iter_mut().enumerate() {
        *w = match k {
            0..4 => v[4 * k + l],
            4 => v[l].xor(v[4 + l]),
            5 => v[8 + l].xor(v[12 + l]),
            6 => v[l].xor(v[8 + l]),
            7 => v[4 + l].xor(v[12 + l]),
            _ => v[l].xor(v[4 + l]).xor(v[8 + l].xor(v[12 + l])),
        };
    }
    w
}

#[inline(always)]
fn low_sums<V: Lane>(w: &[V; 4]) -> [V; 4] {
    [
        w[0].xor(w[1]),
        w[2].xor(w[3]),
        w[0].xor(w[2]),
        w[1].xor(w[3]),
    ]
}

/// Extend two groups of 16 registers to the 65 mixed points of `{0, 1, infinity}^4`.
///
/// A macro and not a function over a closure: a closure does not inherit the caller's target
/// features, so where LLVM keeps one out of line, each intrinsic in it becomes a call.
macro_rules! extend_group {
    ($a:expr, $b:expr, |$i:ident, $x:ident, $y:ident| $output:block) => {
        for k in 0..9 {
            let (a, b) = (high_points($a, k), high_points($b, k));
            if k >= 4 {
                for l in 0..4 {
                    let ($i, $x, $y) = (4 * (k - 4) + l, a[l], b[l]);
                    $output
                }
            }
            let (a, b) = (low_sums(&a), low_sums(&b));
            for l in 0..4 {
                let ($i, $x, $y) = (LOW_AT + 4 * k + l, a[l], b[l]);
                $output
            }
            let ($i, $x, $y) = (SUMS_AT + k, a[0].xor(a[1]), b[0].xor(b[1]));
            $output
        }
    };
}

/// A cofactor `wa * a + wb * b` on `L` slices' values, a register per word.
#[inline(always)]
fn cofactor<V: Lane>(a: V, wa: &[V; FIELD_WORDS], b: V, wb: &[V; FIELD_WORDS]) -> [V; WORDS] {
    let mut parts = [[a; 2]; FIELD_WORDS];
    for (part, (&wa, &wb)) in parts.iter_mut().zip(wa.iter().zip(wb)) {
        *part = [
            a.clmul::<0x00>(wa).xor(b.clmul::<0x00>(wb)),
            a.clmul::<0x11>(wa).xor(b.clmul::<0x11>(wb)),
        ];
    }
    let [[p0, q0], [p1, q1]] = parts;
    [
        p0.unpacklo(q0),
        p0.unpackhi(q0).xor(p1.unpacklo(q1)),
        p1.unpackhi(q1),
    ]
}

#[repr(C, align(64))]
pub(crate) struct StateInner<'a, V: Lane, const L: usize> {
    acc: [[V; WORDS]; MIXED_PADDED],
    packs: [[[u64; L]; PACKS]; 5],
    cofactors: [[[V; GROUP]; WORDS]; 2],
    factors: [[V; 2]; MIXED],
    weights: &'a [Vec<u64>; FIELD_WORDS],
}

impl<'a, V: Lane, const L: usize> StateInner<'a, V, L> {
    /// # Safety
    /// The CPU must support every instruction of `V`'s [`Lane`] implementation.
    unsafe fn new(weights: &'a [Vec<u64>; FIELD_WORDS]) -> Box<Self> {
        const { assert!(size_of::<V>() == L * size_of::<u64>()) };
        // SAFETY: the caller provides the instructions of `V`.
        let zero = unsafe { V::zero() };
        Box::new(Self {
            acc: [[zero; WORDS]; MIXED_PADDED],
            packs: [[[0; L]; PACKS]; 5],
            cofactors: [[[zero; GROUP]; WORDS]; 2],
            factors: [[zero; 2]; MIXED],
            weights,
        })
    }

    /// # Safety
    /// The CPU must support every instruction of `V`'s [`Lane`] implementation.
    #[inline(always)]
    unsafe fn run_with_embed(
        &mut self,
        block: &[u64],
        embed_fn: impl Fn(&[u64; BLOCK_WORDS]) -> [u32; PACKS],
    ) {
        // SAFETY: the caller provides the instructions of `V`.
        let zero = unsafe { V::zero() };
        self.acc.fill([zero; WORDS]);
        for r in 0..5 {
            for z in (0..64).step_by(L) {
                let js = row_positions(r, z);
                for (packs, &j) in self.packs.iter_mut().zip(&js) {
                    for s in 0..L {
                        let e = embed_fn(words(block, j + s));
                        for (pack, val) in packs.iter_mut().zip(e) {
                            pack[s] = u64::from(val);
                        }
                    }
                }
                let mut w = [[zero; FIELD_WORDS]; 5];
                for (w, &j) in w.iter_mut().zip(&js) {
                    for (w, weights) in w.iter_mut().zip(self.weights) {
                        // SAFETY: `z + L <= 64`, so `j + L <= BITS`, the words of `weights`.
                        *w = unsafe { V::load(weights.as_ptr().add(j)) };
                    }
                }
                for half in 0..2 {
                    // SAFETY: the caller provides the instructions of `V`.
                    unsafe { self.run_group(half, &w) };
                }
            }
        }
    }

    /// # Safety
    /// The CPU must support every instruction of `V`'s [`Lane`] implementation.
    #[inline(always)]
    unsafe fn run_group(&mut self, half: usize, w: &[[V; FIELD_WORDS]; 5]) {
        let Self {
            acc,
            packs,
            cofactors,
            factors,
            ..
        } = self;
        let mut e = [[w[0][0]; GROUP]; 5];
        for (e, packs) in e.iter_mut().zip(packs) {
            for (e, pack) in e.iter_mut().zip(&packs[GROUP * half..]) {
                // SAFETY: `pack` has `L` readable words, the width that `new` asserts for `V`.
                *e = unsafe { V::load(pack.as_ptr()) };
            }
        }
        for q in 0..GROUP {
            let values = [
                cofactor(e[1][q], &w[0], e[3][q], &w[1]),
                cofactor(e[3][q], &w[2], e[0][q], &w[3]),
            ];
            for (cof, vals) in cofactors.iter_mut().zip(values) {
                for (word, val) in cof.iter_mut().zip(vals) {
                    word[q] = val;
                }
            }
        }
        extend_group!(&e[0], &e[1], |i, e0, e1| {
            let products = e0.clmul::<0x00>(e1).unpacklo(e0.clmul::<0x11>(e1));
            let slot_acc = &mut acc[mixed_slot(half, i)];
            for (a, &wk) in slot_acc.iter_mut().zip(&w[4]) {
                *a = a
                    .xor(products.clmul::<0x00>(wk))
                    .xor(products.clmul::<0x11>(wk));
            }
        });
        extend_group!(&e[2], &e[4], |i, e2, e4| {
            factors[i] = [e2, e4];
        });
        for k in 0..WORDS {
            extend_group!(&cofactors[0][k], &cofactors[1][k], |i, a, b| {
                let [e2, e4] = factors[i];
                let slot_acc = &mut acc[mixed_slot(half, i)][k];
                *slot_acc = slot_acc
                    .xor(e2.clmul::<0x00>(a).xor(e2.clmul::<0x11>(a)))
                    .xor(e4.clmul::<0x00>(b).xor(e4.clmul::<0x11>(b)));
            });
        }
    }

    #[inline(always)]
    fn get(&self, i: usize) -> [u64; WORDS] {
        let [sum @ .., _] = carry::<WORDS, { WORDS + 1 }>(&self.acc[i].map(V::sum));
        sum
    }
}

/// 2-slice native 128-bit PCLMULQDQ + AVX2 `embed` (avoids YMM extract/insert shuffles on CPUs without VPCLMULQDQ).
pub(crate) mod avx2_pclmul {
    use core::arch::x86_64::{
        __m128i, _mm_clmulepi64_si128 as clmul, _mm_loadu_si128 as load, _mm_setzero_si128 as zero,
        _mm_unpackhi_epi64 as unpackhi, _mm_unpacklo_epi64 as unpacklo, _mm_xor_si128 as xor,
    };

    use super::{Lane, Register, StateInner};
    use crate::kernels::x86::narrow::embed;

    pub(crate) type State<'a> = StateInner<'a, Register<__m128i>, 2>;

    impl Lane for Register<__m128i> {
        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            // SAFETY: caller provides 2 readable u64s; unaligned load is valid.
            Self(unsafe { load(p.cast()) })
        }
        #[inline(always)]
        unsafe fn zero() -> Self {
            // SAFETY: the caller provides this instruction.
            Self(unsafe { zero() })
        }
        #[inline(always)]
        fn xor(self, other: Self) -> Self {
            // SAFETY: SSE2 is baseline on x86-64.
            Self(unsafe { xor(self.0, other.0) })
        }
        #[inline(always)]
        fn clmul<const IMM: i32>(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { clmul::<IMM>(self.0, other.0) })
        }
        #[inline(always)]
        fn unpacklo(self, other: Self) -> Self {
            // SAFETY: SSE2 is baseline on x86-64.
            Self(unsafe { unpacklo(self.0, other.0) })
        }
        #[inline(always)]
        fn unpackhi(self, other: Self) -> Self {
            // SAFETY: SSE2 is baseline on x86-64.
            Self(unsafe { unpackhi(self.0, other.0) })
        }
        #[inline(always)]
        fn sum(self) -> u128 {
            // SAFETY: `__m128i` and `u128` have identical 16-byte layout on LE x86-64.
            unsafe { core::mem::transmute(self.0) }
        }
    }

    /// # Safety
    /// The CPU must support AVX2 and PCLMULQDQ.
    #[target_feature(enable = "avx2,pclmulqdq")]
    pub(crate) unsafe fn run(state: &mut State<'_>, block: &[u64]) {
        // SAFETY: AVX2 and PCLMULQDQ are enabled on this function.
        unsafe { state.run_with_embed(block, |w| embed(w)) };
    }
}

/// 4-slice native 256-bit VPCLMULQDQ + AVX2 `embed`.
pub(crate) mod avx2_vpclmul {
    use core::arch::x86_64::{
        __m256i, _mm256_clmulepi64_epi128 as clmul, _mm256_loadu_si256 as load,
        _mm256_setzero_si256 as zero, _mm256_unpackhi_epi64 as unpackhi,
        _mm256_unpacklo_epi64 as unpacklo, _mm256_xor_si256 as xor,
    };

    use super::{Lane, Register, StateInner};
    use crate::kernels::x86::narrow::embed;

    pub(crate) type State<'a> = StateInner<'a, Register<__m256i>, 4>;

    impl Lane for Register<__m256i> {
        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            // SAFETY: caller provides 4 readable u64s; unaligned load is valid.
            Self(unsafe { load(p.cast()) })
        }
        #[inline(always)]
        unsafe fn zero() -> Self {
            // SAFETY: the caller provides this instruction.
            Self(unsafe { zero() })
        }
        #[inline(always)]
        fn xor(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { xor(self.0, other.0) })
        }
        #[inline(always)]
        fn clmul<const IMM: i32>(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { clmul::<IMM>(self.0, other.0) })
        }
        #[inline(always)]
        fn unpacklo(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { unpacklo(self.0, other.0) })
        }
        #[inline(always)]
        fn unpackhi(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { unpackhi(self.0, other.0) })
        }
        #[inline(always)]
        fn sum(self) -> u128 {
            // SAFETY: each 128-bit lane is a valid u128.
            let lanes: [u128; 2] = unsafe { core::mem::transmute(self.0) };
            lanes[0] ^ lanes[1]
        }
    }

    /// # Safety
    /// The CPU must support AVX2 and VPCLMULQDQ.
    #[target_feature(enable = "avx2,vpclmulqdq")]
    pub(crate) unsafe fn run(state: &mut State<'_>, block: &[u64]) {
        // SAFETY: AVX2 and VPCLMULQDQ are enabled on this function.
        unsafe { state.run_with_embed(block, |w| embed(w)) };
    }
}

/// 8-slice native 512-bit VPCLMULQDQ + AVX-512 `embed`.
pub(crate) mod avx512 {
    use core::arch::x86_64::{
        __m512i, _mm512_clmulepi64_epi128 as clmul, _mm512_loadu_si512 as load,
        _mm512_setzero_si512 as zero, _mm512_unpackhi_epi64 as unpackhi,
        _mm512_unpacklo_epi64 as unpacklo, _mm512_xor_si512 as xor,
    };

    use super::{Lane, Register, StateInner};
    use crate::kernels::x86::wide::embed;

    pub(crate) type State<'a> = StateInner<'a, Register<__m512i>, 8>;

    impl Lane for Register<__m512i> {
        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            // SAFETY: caller provides 8 readable u64s; unaligned load is valid.
            Self(unsafe { load(p.cast()) })
        }
        #[inline(always)]
        unsafe fn zero() -> Self {
            // SAFETY: the caller provides this instruction.
            Self(unsafe { zero() })
        }
        #[inline(always)]
        fn xor(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { xor(self.0, other.0) })
        }
        #[inline(always)]
        fn clmul<const IMM: i32>(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { clmul::<IMM>(self.0, other.0) })
        }
        #[inline(always)]
        fn unpacklo(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { unpacklo(self.0, other.0) })
        }
        #[inline(always)]
        fn unpackhi(self, other: Self) -> Self {
            // SAFETY: `load` and `zero`, the sources of `self`, require this instruction.
            Self(unsafe { unpackhi(self.0, other.0) })
        }
        #[inline(always)]
        fn sum(self) -> u128 {
            // SAFETY: each 128-bit lane is a valid u128.
            let lanes: [u128; 4] = unsafe { core::mem::transmute(self.0) };
            lanes[0] ^ lanes[1] ^ lanes[2] ^ lanes[3]
        }
    }

    /// # Safety
    /// The CPU must support AVX-512F, AVX-512BW and VPCLMULQDQ.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(crate) unsafe fn run(state: &mut State<'_>, block: &[u64]) {
        // SAFETY: AVX-512F, AVX-512BW, and VPCLMULQDQ are enabled on this function.
        unsafe { state.run_with_embed(block, |w| embed(w)) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::primitives::test_rng::Rng;

    // keep: (c) `SkipBlock::new` picks one kernel per host, so run each supported one against the scalar sums.
    #[test]
    fn every_supported_kernel_matches_the_scalar_sums() {
        let mut rng = Rng::new(97);
        let raw: Vec<[u64; FIELD_WORDS]> = (0..BITS)
            .map(|_| std::array::from_fn(|_| rng.next_u64()))
            .collect();
        let weights = SkipWeights::new(&raw);
        let mut scalar = ScalarBlock::new(&weights.raw);

        let mut kernels = Vec::new();
        if has!("avx2") && has!("pclmulqdq") {
            // SAFETY: this branch checked AVX2 and PCLMULQDQ.
            let state = unsafe { PclmulState::new(&weights.by_word) };
            kernels.push(SkipBlock::Avx2Pclmul(state));
        }
        if has!("avx2") && has!("vpclmulqdq") {
            // SAFETY: this branch checked AVX2 and VPCLMULQDQ.
            let state = unsafe { VpclmulState::new(&weights.by_word) };
            kernels.push(SkipBlock::Avx2Vpclmul(state));
        }
        if has!("avx512f") && has!("avx512bw") && has!("vpclmulqdq") {
            // SAFETY: this branch checked AVX-512F, AVX-512BW and VPCLMULQDQ.
            let state = unsafe { Avx512State::new(&weights.by_word) };
            kernels.push(SkipBlock::Avx512(state));
        }
        // The second block runs on the scratch that the first one left.
        for _ in 0..2 {
            let block: Vec<u64> = (0..BITS * BLOCK_WORDS).map(|_| rng.next_u64()).collect();
            scalar.run_portable(&block);
            for (n, kernel) in kernels.iter_mut().enumerate() {
                kernel.run(&block);
                for i in 0..MIXED_PADDED {
                    assert_eq!(kernel.get(i), scalar.get(i), "kernel {n}, slot {i}");
                }
            }
        }
    }
}
