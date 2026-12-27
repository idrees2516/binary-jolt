#pragma once
#include "f128.cuh"
#include "round/recipe_fields.cuh"
#include "bitz/partials.cuh"
#ifdef BJC_TREE_HOST
#define BJC_TREE_INLINE inline
#else
#define BJC_TREE_INLINE __device__ __forceinline__
#endif

namespace bjc_tree {
using bjc::F128;
using bjc::f128_add;
using bjc::f128_mul;

BJC_TREE_INLINE const F128* fields(uint64_t p) { return reinterpret_cast<const F128*>(p); }
BJC_TREE_INLINE F128 fold(F128 lo, F128 hi, F128 rho) {
  return f128_add(lo, f128_mul(rho, f128_add(lo, hi)));
}
// `A` is the step's arity. A compile-time arity keeps the per-child arrays in registers.
template <unsigned A>
BJC_TREE_INLINE void evals(bool at_one, const F128* lo, const F128* hi, F128 (&e)[4]) {
  F128 slopes[A];
  for (unsigned h = 0; h < A; ++h) slopes[h] = f128_add(lo[h], hi[h]);
  const bjc_recipe::BinaryOps ops;
  if constexpr (A == 1) {
    e[0] = slopes[0];
  } else if constexpr (A == 2) {
    // The recipe writes all four nodes. The binary layer consumes the first two.
    if (at_one) bjc_recipe::product_pair_one(ops, lo, slopes, e);
    else bjc_recipe::product_pair_zero(ops, lo, slopes, e);
  } else {
    if (at_one) bjc_recipe::product_four_one(ops, lo, slopes, e);
    else bjc_recipe::product_four_zero(ops, lo, slopes, e);
  }
}

// A step stages at most this many flattened rectangles; a view with more reads its tables.
constexpr unsigned STAGED_RUNS = 128;
constexpr unsigned STRIPE_ROWS = 4;

// A word contains one leaf group's four rows across 16 consecutive columns.
// At each stripe, adjacent words serve adjacent groups.
BJC_TREE_INLINE uint64_t stripe_index(uint64_t rows, uint64_t stripe, uint64_t group) {
  return stripe * (rows / STRIPE_ROWS) + group;
}
// Compress one child's bits from the four-row interleaved stripe.
BJC_TREE_INLINE unsigned stripe_child(uint64_t bits, unsigned child) {
  bits = (bits >> child) & 0x1111111111111111ull;
  bits = (bits | (bits >> 3)) & 0x0303030303030303ull;
  bits = (bits | (bits >> 6)) & 0x000f000f000f000full;
  bits = (bits | (bits >> 12)) & 0x000000ff000000ffull;
  return unsigned((bits | (bits >> 24)) & 0xffff);
}

// Dense banks for arity 2 and 4 align each row to an even field so a 32-byte
// instruction fills a whole sector. `load_row` stays barrier-ordered for banks
// that alias writes in the same kernel; `load_row_ro` omits volatile/memory
// clobber only when the source bank is read-only.
template <unsigned A>
BJC_TREE_INLINE void load_row(const F128* src, F128* values) {
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1000
  if constexpr (A > 1) {
    for (unsigned h = 0; h < A; h += 2)
      asm volatile("ld.global.v4.u64 {%0, %1, %2, %3}, [%4];" :
                   "=l"(values[h].lo), "=l"(values[h].hi), "=l"(values[h + 1].lo),
                   "=l"(values[h + 1].hi) : "l"(src + h) : "memory");
    return;
  }
#endif
  for (unsigned h = 0; h < A; ++h) values[h] = src[h];
}
template <unsigned A>
BJC_TREE_INLINE void load_row_ro(const F128* src, F128* values) {
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1000
  if constexpr (A > 1) {
    for (unsigned h = 0; h < A; h += 2)
      asm("ld.global.v4.u64 {%0, %1, %2, %3}, [%4];" :
          "=l"(values[h].lo), "=l"(values[h].hi), "=l"(values[h + 1].lo),
          "=l"(values[h + 1].hi) : "l"(src + h));
    return;
  }
#endif
  for (unsigned h = 0; h < A; ++h) values[h] = src[h];
}
template <unsigned A>
BJC_TREE_INLINE void store_row(F128* dst, const F128* values) {
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1000
  if constexpr (A > 1) {
    for (unsigned h = 0; h < A; h += 2)
      asm volatile("st.global.v4.u64 [%0], {%1, %2, %3, %4};" ::
                   "l"(dst + h), "l"(values[h].lo), "l"(values[h].hi),
                   "l"(values[h + 1].lo), "l"(values[h + 1].hi) : "memory");
    return;
  }
#endif
  for (unsigned h = 0; h < A; ++h) dst[h] = values[h];
}
}
#undef BJC_TREE_INLINE
