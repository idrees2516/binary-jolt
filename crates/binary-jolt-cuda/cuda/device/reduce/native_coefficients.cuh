#pragma once

template <int R>
struct TopCoeffs {
  F128 t[R];
  __device__ __forceinline__ F128 get(int idx) const {
    if constexpr (R == 1) return t[0];
    if constexpr (R == 2) return idx == 0 ? t[0] : t[1];
    return idx == 0 ? t[0] : (idx == 1 ? t[1] : t[2]);
  }
  __device__ __forceinline__ void set(int idx, F128 v) {
    if constexpr (R == 1) t[0] = v;
    else if constexpr (R == 2) { if (idx == 0) t[0] = v; else t[1] = v; }
    else { if (idx == 0) t[0] = v; else if (idx == 1) t[1] = v; else t[2] = v; }
  }
};

template <>
struct TopCoeffs<0> {
  __device__ __forceinline__ F128 get(int) const { return zero(); }
  __device__ __forceinline__ void set(int, F128) {}
};

// Stores the chunk-product polynomial of degree <= N - 2 split between
// per-thread SMEM slots [0..S) and scalar registers [S..N-1).
template <int N, int S, bool HalfTop = false>
struct SplitPoly {
  static constexpr int kCap = N - 1;
  static constexpr int kTop = kCap - S;
  static_assert(N >= kLow && S >= 1 && kTop >= 0 && kTop <= 3);
  static_assert(!HalfTop || kTop == 2);

  int deg;
  TopCoeffs<HalfTop ? 1 : kTop> top;
  uint64_t half_hi;

  __device__ __forceinline__ void reset(F128 (&smem)[S][kBlockThreads]) {
    deg = 0;
    smem[0][threadIdx.x] = {1, 0};
  }

  __device__ __forceinline__ F128 get(int k, const F128 (&smem)[S][kBlockThreads],
                                      const uint64_t* half_lo) const {
    if constexpr (HalfTop) {
      if (k == S) return F128{half_lo[threadIdx.x], half_hi};
      if (k > S) return top.get(0);
    } else if constexpr (kTop > 0) {
      if (k >= S) return top.get(k - S);
    }
    return smem[k][threadIdx.x];
  }

  __device__ __forceinline__ void set(int k, F128 v, F128 (&smem)[S][kBlockThreads],
                                      uint64_t* half_lo) {
    if constexpr (HalfTop) {
      if (k == S) { half_lo[threadIdx.x] = v.lo; half_hi = v.hi; return; }
      if (k > S) { top.set(0, v); return; }
    } else if constexpr (kTop > 0) {
      if (k >= S) { top.set(k - S, v); return; }
    }
    smem[k][threadIdx.x] = v;
  }

  __device__ __forceinline__ void push_linear_form(F128 c0, F128 delta, F128Mul mul,
                                                   F128 (&smem)[S][kBlockThreads],
                                                   uint64_t* half_lo) {
    if (deg < 0) return;
    if (!nonzero(delta)) {
      if (!nonzero(c0)) {
        deg = -1;
      } else if (nonzero(one_plus(c0))) {
#pragma unroll 1
        for (int k = 0; k <= deg; ++k) set(k, mul(get(k, smem, half_lo), c0), smem, half_lo);
      }
      return;
    }
    if (deg == 0) {
      const F128 s = smem[0][threadIdx.x];
      const bool unit = !nonzero(one_plus(s));
      set(0, unit ? c0 : mul(s, c0), smem, half_lo);
      set(1, unit ? delta : mul(s, delta), smem, half_lo);
      deg = 1;
      return;
    }
    F128 cur = get(deg, smem, half_lo);
    set(deg + 1, mul(delta, cur), smem, half_lo);
#pragma unroll 1
    for (int k = deg; k >= 1; --k) {
      const F128 prev = get(k - 1, smem, half_lo);
      set(k, f128_add(mul(delta, prev), mul(c0, cur)), smem, half_lo);
      cur = prev;
    }
    set(0, mul(c0, cur), smem, half_lo);
    ++deg;
  }

  __device__ __forceinline__ void push_quadratic(F128 q0, F128 q1, F128 q2, F128Mul mul,
                                                 F128 (&smem)[S][kBlockThreads],
                                                 uint64_t* half_lo) {
    static_assert(S >= 3, "push_quadratic writes initial degree-2 terms into smem[0..2]");
    if (deg < 0) return;
    const unsigned tid = threadIdx.x;
    if (deg == 0) {
      const F128 s = smem[0][tid];
      if (nonzero(one_plus(s))) {
        q0 = mul(s, q0);
        q1 = mul(s, q1);
        q2 = mul(s, q2);
      }
      smem[0][tid] = q0;
      smem[1][tid] = q1;
      smem[2][tid] = q2;
      deg = 2;
      return;
    }
#pragma unroll 1
    for (int k = deg + 2; k >= 0; --k) {
      F128 acc = (k <= deg) ? mul(q0, get(k, smem, half_lo)) : zero();
      if (k >= 1 && k - 1 <= deg) acc = f128_add(acc, mul(q1, get(k - 1, smem, half_lo)));
      if (k >= 2) acc = f128_add(acc, mul(q2, get(k - 2, smem, half_lo)));
      set(k, acc, smem, half_lo);
    }
    deg += 2;
  }

  // All 32 lanes of a warp must call finish together for warp-cooperative sums.
  __device__ __forceinline__ void finish(bool active, F128 w0, F128 w1, F128Mul mul,
                                         const F128 (&smem)[S][kBlockThreads],
                                         const uint64_t* half_lo,
                                         F128 (&block_acc)[N][kWarps]) const {
    F128 wa = zero(), wb = zero();
    int my_deg = -1;
    if (active && deg >= 0) {
      wa = w0;
      wb = f128_add(w0, w1);
      if (nonzero(wa) || nonzero(wb)) my_deg = deg + (nonzero(wb) ? 1 : 0);
    }
    const int max_deg = __reduce_max_sync(0xffffffffu, my_deg);
    if (max_deg < 0) return;
    const unsigned lane = threadIdx.x & 31u;
    const unsigned warp = threadIdx.x >> 5;
    const F128 wab = f128_add(wa, wb);
    F128 carry = zero();
#pragma unroll 1
    for (int k = 0; k <= max_deg; k += 2) {
      F128 even = zero(), odd = zero();
      if (k <= my_deg) {
        if (k <= deg) {
          const F128 p0 = get(k, smem, half_lo);
          const F128 low = mul(p0, wa);
          even = f128_add(carry, low);
          if (k + 1 <= deg) {
            const F128 p1 = get(k + 1, smem, half_lo);
            const F128 top = mul(p1, wb);
            odd = f128_add(mul(f128_add(p0, p1), wab), f128_add(low, top));
            carry = top;
          } else {
            odd = mul(p0, wb);
            carry = zero();
          }
        } else {
          even = carry;
          carry = zero();
        }
      }
#pragma unroll
      for (int off = 16; off > 0; off >>= 1) even = f128_add(even, shuffle_xor(even, off));
      if (lane == 0) block_acc[k][warp] = f128_add(block_acc[k][warp], even);
      if (k + 1 <= max_deg) {
#pragma unroll
        for (int off = 16; off > 0; off >>= 1) odd = f128_add(odd, shuffle_xor(odd, off));
        if (lane == 0) block_acc[k + 1][warp] = f128_add(block_acc[k + 1][warp], odd);
      }
    }
  }
};
