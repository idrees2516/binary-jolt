// Shared device runtime for the Phase P2 declaration-driven batch engine:
// F128 arithmetic, 11-mul Itoh-Tsujii inversion, single-pass `grid_xor_cta`
// reduction, inline `LaneKeccak` sponge ops, and `RoundSink` (Gruen cubic,
// direct quadratic, general degree 1..=5 monomials, leading/trailing batch
// padding, and prefix retirement at restart).
#pragma once

#define BJC_CLMAD_UNIT_GUARD
#include "../f128.cuh"
#include "../device/keccak.cuh"
#include "engine_summands.cuh"

#include <cuda/atomic>
#include <cuda_runtime.h>
#include <cstddef>
#include <cstdint>

namespace bje {

using F128 = bjc::F128Lanes<16>;
using F128Accumulator = bjc::F128ProductSum<F128>;
static_assert(sizeof(F128) == 16 && alignof(F128) == 16);

constexpr unsigned kBlockThreads = 256;
constexpr unsigned kWarps = kBlockThreads / 32;
constexpr uint32_t kMaxBlocks = 4096;
constexpr uint32_t kMaxDegree = 5;
constexpr uint32_t kWireSlots = 8;
constexpr uint32_t kTailPairs = 2048;
constexpr uint32_t kMaxPointBits = 32;
constexpr uint32_t kAbsent = UINT32_MAX;
constexpr unsigned kFullWarp = 0xffffffffu;
constexpr unsigned kSpongeRate = 128;

// Keep 16-byte aligned helpers in namespace `bje`.
__device__ __forceinline__ F128 f128_add(F128 a, F128 b) {
  return {a.lo ^ b.lo, a.hi ^ b.hi};
}

__device__ __forceinline__ F128 f128_mul(F128 a, F128 b) {
  return bjc::f128_mul<F128>(a, b);
}

__device__ __forceinline__ F128 f128_sq(F128 a) {
  const uint64_t r[4] = {
      bjc::clmad_lo(a.lo, a.lo),
      bjc::clmad_hi(a.lo, a.lo),
      bjc::clmad_lo(a.hi, a.hi),
      bjc::clmad_hi(a.hi, a.hi),
  };
  return bjc::f128_reduce<F128>(r);
}

__device__ __forceinline__ F128 f128_sq_n(F128 a, unsigned count) {
  for (unsigned i = 0; i < count; ++i) a = f128_sq(a);
  return a;
}

// 11-mul Itoh-Tsujii inversion: a^(2^128 - 2) = (a^(2^127 - 1))^2; maps 0 -> 0.
// Out-of-line so calling from thread 0 in `RoundSink` adds zero register pressure
// to the main sumcheck loops.
static __device__ __noinline__ F128 f128_inv(F128 a) {
  if ((a.lo | a.hi) == 0) return {0, 0};
  const F128 x1 = a;
  const F128 x2 = f128_mul(f128_sq(x1), x1);
  const F128 x3 = f128_mul(f128_sq(x2), x1);
  const F128 x6 = f128_mul(f128_sq_n(x3, 3), x3);
  const F128 x12 = f128_mul(f128_sq_n(x6, 6), x6);
  const F128 x15 = f128_mul(f128_sq_n(x12, 3), x3);
  const F128 x30 = f128_mul(f128_sq_n(x15, 15), x15);
  const F128 x31 = f128_mul(f128_sq(x30), x1);
  const F128 x62 = f128_mul(f128_sq_n(x31, 31), x31);
  const F128 x63 = f128_mul(f128_sq(x62), x1);
  const F128 x126 = f128_mul(f128_sq_n(x63, 63), x63);
  const F128 x127 = f128_mul(f128_sq(x126), x1);
  return f128_sq(x127);
}

// Ops adapter consumed by generated `bje_recipe::*` straight-line functions.
struct FieldOps {
  using Value = F128;
  __device__ __forceinline__ F128 add(F128 a, F128 b) const { return f128_add(a, b); }
  __device__ __forceinline__ F128 mul(F128 a, F128 b) const { return f128_mul(a, b); }
  __device__ __forceinline__ F128 one() const { return {1, 0}; }
};

__device__ __forceinline__ F128 load_nc(const F128* p) {
  const ulonglong2 v = __ldg(reinterpret_cast<const ulonglong2*>(p));
  return {uint64_t(v.x), uint64_t(v.y)};
}

__device__ __forceinline__ F128 shuffle_from(F128 v, unsigned lane) {
  const unsigned a = __shfl_sync(kFullWarp, unsigned(v.lo), lane);
  const unsigned b = __shfl_sync(kFullWarp, unsigned(v.lo >> 32), lane);
  const unsigned c = __shfl_sync(kFullWarp, unsigned(v.hi), lane);
  const unsigned d = __shfl_sync(kFullWarp, unsigned(v.hi >> 32), lane);
  return {uint64_t(a) | (uint64_t(b) << 32), uint64_t(c) | (uint64_t(d) << 32)};
}

__device__ __forceinline__ F128 warp_xor(F128 v) {
#pragma unroll
  for (int offset = 16; offset > 0; offset >>= 1) {
    v = f128_add(v, bjc::shuffle_xor(v, offset));
  }
  return v;
}

__device__ __forceinline__ F128 bind_linear(F128 lo, F128 hi, F128 r) {
  const F128 diff = f128_add(lo, hi);
  return f128_add(lo, f128_mul(r, diff));
}

__device__ __forceinline__ F128 bind_pair_32(F128 v0, F128 v1, F128 r, unsigned lane) {
  const bool odd = (lane & 1u) != 0u;
  const F128 recv = bjc::shuffle_xor(odd ? v0 : v1, 1);
  const F128 lo = odd ? recv : v0;
  const F128 hi = odd ? v1 : recv;
  const F128 diff = f128_add(lo, hi);
  F128 bound = lo;
  if (__any_sync(kFullWarp, (diff.lo | diff.hi) != 0)) bound = f128_add(lo, f128_mul(r, diff));
  const unsigned src = lane < 16u ? 2u * lane : 2u * (lane - 16u) + 1u;
  return shuffle_from(bound, src);
}

__device__ __forceinline__ F128 bind_half_32(const F128* from, uint64_t base, F128 r,
                                             unsigned lane) {
  return bind_pair_32(load_nc(from + base + lane), load_nc(from + base + 32u + lane), r, lane);
}

__device__ __forceinline__ void pair_32(F128 b0, F128 b1, unsigned lane, F128& x, F128& y) {
  const bool odd = (lane & 1u) != 0u;
  const F128 recv = bjc::shuffle_xor(odd ? b0 : b1, 1);
  x = odd ? recv : b0;
  y = odd ? b1 : recv;
}

__device__ __forceinline__ F128 split_weight(const F128* eq, uint64_t lo_offset, uint64_t hi_offset,
                                             uint32_t lo_bits, uint64_t index) {
  const uint64_t lo_mask = (uint64_t(1) << lo_bits) - 1u;
  return f128_mul(load_nc(eq + lo_offset + (index & lo_mask)),
                  load_nc(eq + hi_offset + (index >> lo_bits)));
}

// Safe eq factor avoiding compile-time unit constant products.
__device__ __forceinline__ F128 eq_bit(F128 r, unsigned bit) {
  return bit ? r : F128{r.lo ^ 1u, r.hi};
}

template <int N>
__device__ __forceinline__ void block_reduce(F128 (&v)[N]) {
  __shared__ F128 warp_sums[N][kWarps];
  const unsigned lane = threadIdx.x & 31u;
  const unsigned warp = threadIdx.x >> 5;
#pragma unroll
  for (int k = 0; k < N; ++k) v[k] = warp_xor(v[k]);
  __syncthreads();
  if (lane == 0u) {
#pragma unroll
    for (int k = 0; k < N; ++k) warp_sums[k][warp] = v[k];
  }
  __syncthreads();
  if (warp == 0u) {
#pragma unroll
    for (int k = 0; k < N; ++k) {
      F128 s = lane < kWarps ? warp_sums[k][lane] : F128{0, 0};
      s = warp_xor(s);
      v[k] = s;
    }
  }
  __syncthreads();
}

// Single-pass grid XOR reduction. Every thread in the grid must call it.
// Returns true on ALL threads of the last arriving CTA, with thread 0 holding
// the grid totals in `v[0..N-1]`. Resets `*counter` back to 0 automatically.
template <int N>
__device__ __forceinline__ bool grid_xor_cta(F128 (&v)[N], F128* partials, unsigned* counter) {
  block_reduce<N>(v);
  if (gridDim.x == 1u) return true;
  __shared__ bool last;
  if (threadIdx.x == 0u) {
#pragma unroll
    for (int k = 0; k < N; ++k) partials[uint64_t(blockIdx.x) * N + k] = v[k];
    cuda::atomic_ref<unsigned, cuda::thread_scope_device> arrive(*counter);
    last = arrive.fetch_add(1u, cuda::memory_order_acq_rel) == gridDim.x - 1u;
  }
  __syncthreads();
  if (!last) return false;
  F128 s[N];
#pragma unroll
  for (int k = 0; k < N; ++k) s[k] = {0, 0};
  for (unsigned b = threadIdx.x; b < gridDim.x; b += blockDim.x) {
#pragma unroll
    for (int k = 0; k < N; ++k) {
      const ulonglong2 p = __ldcg(reinterpret_cast<const ulonglong2*>(&partials[uint64_t(b) * N + k]));
      s[k] = f128_add(s[k], F128{uint64_t(p.x), uint64_t(p.y)});
    }
  }
  block_reduce<N>(s);
  if (threadIdx.x == 0u) {
#pragma unroll
    for (int k = 0; k < N; ++k) v[k] = s[k];
    cuda::atomic_ref<unsigned, cuda::thread_scope_device> arrive(*counter);
    arrive.store(0u, cuda::memory_order_relaxed);
  }
  __syncthreads();
  return true;
}

// Schedule command ABI matching `EngineCommand` in `src/device/engine/ffi.rs`.
enum OpTag : uint32_t {
  kOpLabel = 0,
  kOpAbsorb = 1,
  kOpRound = 2,
  kOpDigest = 3,
  kOpGrind = 4,
  kOpSqueeze = 5,
  kOpIndices = 6,
  kOpRestart = 7,
  kOpFinish = 8,
};

struct Command {
  uint32_t tag;
  uint32_t a;
  uint32_t b;
  uint32_t out;
  uint64_t limit;
  uint64_t words[4];
};
static_assert(sizeof(Command) == 56);
static_assert(alignof(Command) == 8 && offsetof(Command, limit) == 16 && offsetof(Command, words) == 24);

// `LaneKeccak` duplex state matching `EndState` and `SpongeState`.
struct Sponge {
  uint64_t lanes[25];
  uint32_t absorb_pos;
  uint32_t squeeze_pos;
};
static_assert(sizeof(Sponge) == 208);

__device__ __forceinline__ uint64_t load_lane(const Sponge& sponge, unsigned lane) {
  return lane < 25u ? sponge.lanes[lane] : 0ull;
}

__device__ __forceinline__ uint64_t word_from(const uint64_t* input, uint64_t idx) {
  return input[idx];
}

__device__ __forceinline__ uint64_t word_from(const F128* input, uint64_t idx) {
  const F128 pair = input[idx >> 1];
  return (idx & 1ull) ? pair.hi : pair.lo;
}

template <typename T>
__device__ __forceinline__ void sponge_absorb(Sponge& sponge, const T* input, uint64_t count) {
  if (count == 0) return;
  const unsigned lane = threadIdx.x & 31u;
  unsigned pos = bjg::lane_read(lane == 0u ? sponge.absorb_pos : 0u, 0u);
  if (pos == kSpongeRate) pos = 0u;
  uint64_t word = load_lane(sponge, lane);
  uint64_t offset = 0;
  while (count != 0) {
    const unsigned space = (kSpongeRate - pos) / 8u;
    const unsigned step = count < space ? unsigned(count) : space;
    const unsigned start = pos / 8u;
    if (lane >= start && lane < start + step) word = word_from(input, offset + lane - start);
    offset += step;
    count -= step;
    pos += step * 8u;
    if (pos == kSpongeRate) {
      word = bjg::permute_sponge(word, lane);
      if (count != 0) pos = 0u;
    }
  }
  if (lane < 25u) sponge.lanes[lane] = word;
  if (lane == 0u) {
    sponge.absorb_pos = pos;
    sponge.squeeze_pos = kSpongeRate;
  }
  __syncwarp();
}

__device__ __forceinline__ F128 sponge_squeeze(Sponge& sponge, unsigned words) {
  if (words == 0) return {0, 0};
  const unsigned lane = threadIdx.x & 31u;
  unsigned pos = bjg::lane_read(lane == 0u ? sponge.squeeze_pos : 0u, 0u);
  uint64_t word = load_lane(sponge, lane);
  const bool permutes = pos + 8u * words > kSpongeRate;
  const bool normalized = bjg::lane_read(lane == 0u ? sponge.absorb_pos : 0u, 0u) == kSpongeRate;
  F128 result{0, 0};
  for (unsigned i = 0; i < words; ++i) {
    if (pos == kSpongeRate) {
      if (!normalized) word = bjg::permute_sponge(word, lane);
      pos = 0u;
    }
    const uint64_t next = bjg::lane_read(word, pos / 8u);
    if (i == 0u) result.lo = next;
    else result.hi = next;
    pos += 8u;
  }
  if (permutes && !normalized && lane < 25u) sponge.lanes[lane] = word;
  if (lane == 0u) {
    sponge.absorb_pos = 0u;
    sponge.squeeze_pos = pos;
  }
  __syncwarp();
  return result;
}

__device__ __forceinline__ void sponge_snapshot(const Sponge& sponge, F128* out) {
  const unsigned lane = threadIdx.x & 31u;
  if (lane < 13u) {
    const uint64_t hi = lane == 12u
        ? uint64_t(sponge.absorb_pos) | (uint64_t(sponge.squeeze_pos) << 32)
        : sponge.lanes[2u * lane + 1u];
    out[lane] = {sponge.lanes[2u * lane], hi};
  }
}

__device__ __forceinline__ void init_sponge_from_data(Sponge& sponge, const F128* data) {
  const unsigned t = threadIdx.x;
  const F128* seed = data + 1;
  if (t < 25u) sponge.lanes[t] = word_from(seed, t);
  if (t == 0u) {
    sponge.absorb_pos = uint32_t(seed[12].hi);
    sponge.squeeze_pos = uint32_t(seed[12].hi >> 32);
  }
  __syncthreads();
}

// Single-CTA warp-collaborative PoW grind for small difficulties (`1 <= bits <= 10`,
// covering every `grind_round` op). Each warp tests one consecutive nonce per pass via
// `bjg::permute_sponge`, guaranteeing the minimum valid nonce in `[0, op.limit]` with
// zero extra kernel launches and zero register pressure on surrounding sumcheck loops.
static __device__ __noinline__ void inline_cta_grind(const Command& op, uint32_t index, F128* data,
                                                     Sponge& sponge) {
  const unsigned t = threadIdx.x;
  const unsigned warp = t >> 5;
  const unsigned lane = t & 31u;
  const unsigned warps = blockDim.x >> 5;
  const uint64_t mask = op.a >= 64u ? ~uint64_t(0) : (uint64_t(1) << op.a) - 1u;
  const unsigned pos = (sponge.absorb_pos % kSpongeRate) / 8u;
  __shared__ uint64_t seed[25];
  __shared__ uint32_t warp_hit[8];
  __shared__ uint32_t winner;
  if (t < 25u) seed[t] = sponge.lanes[t];
  __syncthreads();

  uint64_t base = 0;
  for (;;) {
    const bool in_range = (op.limit - base) >= uint64_t(warp);
    const uint64_t nonce = base + uint64_t(warp);
    const uint64_t word = lane == pos ? nonce : (lane < 25u ? seed[lane] : 0ull);
    const uint64_t out = bjg::permute_sponge(word, lane);
    if (lane == 0u) warp_hit[warp] = (in_range && ((out & mask) == 0ull)) ? 1u : 0u;
    __syncthreads();
    if (t == 0u) {
      uint32_t best = warps;
      for (uint32_t w = 0u; w < warps; ++w) {
        if (warp_hit[w] != 0u) {
          best = w;
          break;
        }
      }
      winner = best;
    }
    __syncthreads();
    const uint32_t best = winner;
    if (best < warps) {
      if (warp == best && lane < 25u) sponge.lanes[lane] = out;
      if (t == 0u) {
        sponge.absorb_pos = 0u;
        sponge.squeeze_pos = 8u;
        data[op.out] = {base + uint64_t(best), 1ull};
      }
      __syncthreads();
      return;
    }
    if (op.limit - base < uint64_t(warps)) {
      if (t == 0u) data[0] = {uint64_t(index) + 1ull, 1ull};
      __syncthreads();
      return;
    }
    base += uint64_t(warps);
  }
}

// `MemberState::flags` bits.
enum MemberFlags : uint32_t {
  kMemberRetired = 1u << 0,
  kMemberClaimKnown = 1u << 1,
};

// Device-resident state for one batch member (allocated dynamically per schedule).
struct MemberState {
  F128 scalar;
  F128 claim;
  F128 prev_poly[kMaxDegree + 1];
  F128 weight;
  F128 initial_claim;
  uint32_t coeff_slot;
  uint32_t offset;
  uint32_t end;
  uint32_t prev_degree;
  uint32_t gruen_start;
  uint32_t flags;
  uint32_t pad0;
  uint32_t pad1;
};
static_assert(sizeof(MemberState) == 192);

// Device-resident state for one batch execution (lives in workspace arena).
struct BatchState {
  Sponge sponge;
  F128 wire[kWireSlots];
  MemberState* members;
  uint32_t member_count;
  uint32_t batch_round;
  uint32_t sponge_initialized;
  uint32_t arrival_counter;
  uint64_t reserved;
};
static_assert(sizeof(BatchState) == 368);

// Executes one schedule op across a CTA.
static __device__ __noinline__ void execute_op(const Command& op, uint32_t index, F128* data,
                                               BatchState& st, uint32_t native_width) {
  const unsigned t = threadIdx.x;
  Sponge& sponge = st.sponge;
  const F128* round = st.wire;
  switch (op.tag) {
    case kOpLabel:
      if (t < 32u) sponge_absorb(sponge, op.words, 4);
      break;
    case kOpAbsorb: {
      const F128* message = data + op.a;
      if (op.out != kAbsent) {
        message = data + op.out;
        for (uint64_t i = t; i < op.b; i += blockDim.x) data[op.a + i] = message[i];
      }
      uint32_t next = op.a;
      const uint32_t end = op.a + op.b;
      for (unsigned i = 0; i < sizeof(Sponge) / sizeof(uint64_t) && next < end; ++i) {
        const uint64_t range = word_from(data + op.limit, i);
        const uint32_t first = uint32_t(range);
        const uint32_t last = uint32_t(range >> 32);
        if (!range || first >= end) break;
        if (last <= next) continue;
        if (t < 32u && first > next)
          sponge_absorb(sponge, message + (next - op.a), 2ull * (first - next));
        next = last;
      }
      if (t < 32u && next < end)
        sponge_absorb(sponge, message + (next - op.a), 2ull * (end - next));
      break;
    }
    case kOpRound:
      if (t == 0u) {
        if (native_width == 0u || native_width >= kWireSlots) {
          data[0] = {uint64_t(index) + 1ull, 3ull};
        } else {
          for (uint32_t i = op.b; i < native_width; ++i) {
            const F128 coeff = round[i];
            if ((coeff.lo | coeff.hi) != 0) {
              data[0] = {uint64_t(index) + 1ull, 3ull};
              break;
            }
          }
          data[op.a + op.b] = round[native_width];
        }
      }
      for (unsigned i = t; i < op.b; i += blockDim.x)
        data[op.a + i] = i < native_width ? round[i] : F128{0, 0};
      __syncthreads();
      if (t < 32u && data[0].lo == 0) sponge_absorb(sponge, data + op.a, 2ull * op.b);
      break;
    case kOpDigest:
      if (t < 32u) sponge_absorb(sponge, data + op.a, 4);
      break;
    case kOpSqueeze:
      if (t < 32u) {
        for (uint64_t i = 0; i < op.b; ++i) {
          const F128 r = sponge_squeeze(sponge, 2);
          if (t == 0u) data[op.a + i] = data[op.out + i] = r;
        }
      }
      break;
    case kOpIndices:
      if (t < 32u) {
        const uint64_t mask = (uint64_t(1) << op.limit) - 1u;
        for (uint64_t i = 0; i < op.b; i += 4) {
          const F128 draw = sponge_squeeze(sponge, 2);
          const uint64_t bits = t < 2u ? draw.lo : draw.hi;
          if (t < 4u && i + t < op.b)
            data[op.a + i + t] = data[op.out + i + t] = {(bits >> (32u * (t & 1u))) & mask, 0};
        }
      }
      break;
    case kOpGrind:
      if (op.a != 0u) inline_cta_grind(op, index, data, sponge);
      break;
    case kOpRestart:
      if (t == 0u) {
        const uint32_t cutoff = op.b;
        for (uint32_t mi = 0u; mi < st.member_count; ++mi) {
          if (st.members[mi].end <= cutoff) st.members[mi].flags |= kMemberRetired;
        }
      }
      break;
    case kOpFinish:
      if (t < 32u) sponge_snapshot(sponge, data + op.out);
      break;
  }
  __syncthreads();
}

// `RoundSink::mode` values.
enum SinkMode : uint32_t {
  kSinkGruenCubic = 0,
  kSinkDeg2Direct = 1,
  kSinkDirectPoly = 2,
};

// `RoundSink::flags` bits.
enum SinkFlags : uint32_t {
  kSinkResetWire = 1u << 0,
  kSinkFinishRound = 1u << 1,
  kSinkAtOne = 1u << 2,
  kSinkGruenFirst = 1u << 3,
  kSinkClaimKnown = 1u << 4,
};

struct RoundSink {
  const Command* ops;
  F128* data;
  BatchState* state;
  F128* partials;
  const F128* tau;
  uint32_t member_idx;
  uint32_t local_round;
  uint32_t batch_round;
  uint32_t joint_degree;
  uint32_t member_degree;
  uint32_t prev_challenge_slot;
  uint32_t op_begin;
  uint32_t op_end;
  uint32_t mode;
  uint32_t flags;
  uint32_t blocks;
  uint32_t reserved;
};
static_assert(sizeof(RoundSink) == 88);

__device__ __forceinline__ unsigned wire_slot(unsigned power, unsigned degree) {
  return power < 2u ? power * degree : power - 1u;
}

__device__ __forceinline__ void wire_add_monomials(F128* wire, unsigned joint_degree,
                                                   const F128* poly, unsigned member_degree,
                                                   F128 scale) {
  // Accumulate scaled polynomial in compressed wire layout:
  // power 0 -> slot 0, power k>=2 -> slot k-1, power 1 (omitted) -> slot joint_degree.
  for (unsigned k = 0; k <= member_degree; ++k) {
    const F128 term = f128_mul(scale, poly[k]);
    const unsigned dst = wire_slot(k, joint_degree);
    wire[dst] = f128_add(wire[dst], term);
  }
}

__device__ __forceinline__ F128 eval_poly_horner(const F128* poly, unsigned degree, F128 r) {
  F128 v = poly[degree];
  for (unsigned k = degree; k > 0u; --k) v = f128_add(f128_mul(v, r), poly[k - 1u]);
  return v;
}

__device__ __forceinline__ void update_active_weight(MemberState& m, const F128* data,
                                                     uint32_t batch_round, F128 r_prev) {
  if (batch_round == 0u) {
    m.weight = data[m.coeff_slot];
  } else if (batch_round == m.offset) {
    const FieldOps ops{};
    F128 next_w;
    bje_recipe::batch_pad_weight(ops, &m.weight, &r_prev, &next_w);
    m.weight = next_w;
  }
}

__device__ __forceinline__ F128 member_claim_at(const MemberState& m, uint32_t challenge_round,
                                                F128 r) {
  if ((m.flags & kMemberRetired) != 0u) return {0, 0};
  const F128 one_plus_r = {r.lo ^ 1u, r.hi};
  if (challenge_round < m.offset) return f128_mul(f128_mul(m.weight, one_plus_r), m.initial_claim);
  if (challenge_round >= m.end) return f128_mul(m.weight, one_plus_r);
  return f128_mul(m.weight, eval_poly_horner(m.prev_poly, m.prev_degree, r));
}

__device__ __forceinline__ void apply_inactive_padding(BatchState& st, const F128* data,
                                                       uint32_t batch_round, uint32_t joint_degree,
                                                       F128 r_prev) {
  const FieldOps ops{};
  for (uint32_t i = 0; i < st.member_count; ++i) {
    MemberState& m = st.members[i];
    if ((m.flags & kMemberRetired) != 0u) continue;
    if (batch_round < m.offset) {
      if (batch_round == 0u) {
        m.weight = data[m.coeff_slot];
      } else {
        F128 next_w;
        bje_recipe::batch_pad_weight(ops, &m.weight, &r_prev, &next_w);
        m.weight = next_w;
      }
      const F128 v = f128_mul(m.weight, m.initial_claim);
      st.wire[0] = f128_add(st.wire[0], v);
      st.wire[joint_degree] = f128_add(st.wire[joint_degree], v);
    } else if (batch_round >= m.end) {
      F128 v;
      if (batch_round == m.end) {
        const F128 unscaled = eval_poly_horner(m.prev_poly, m.prev_degree, r_prev);
        v = f128_mul(m.weight, unscaled);
      } else {
        bje_recipe::batch_pad_weight(ops, &m.weight, &r_prev, &v);
      }
      m.weight = v;
      st.wire[0] = f128_add(st.wire[0], v);
      st.wire[joint_degree] = f128_add(st.wire[joint_degree], v);
    }
  }
}

// Single-CTA round finalizer shared by every producer kernel (row, decode,
// fused round, direct monomial producer). Kept `__noinline__` with
// shared-memory pointer arguments so the once-per-grid epilogue never adds
// register or call-stack pressure to hot sumcheck inner loops.
static __device__ __noinline__ void finish_round_sink_impl(const RoundSink* sink_ptr,
                                                           const F128* sums, int count) {
  const RoundSink& sink = *sink_ptr;
  BatchState& st = *sink.state;
  if (threadIdx.x == 0u) {
    if (sink.flags & kSinkResetWire) {
#pragma unroll
      for (unsigned k = 0; k < kWireSlots; ++k) st.wire[k] = {0, 0};
    }
    const F128 r_prev =
        sink.prev_challenge_slot != kAbsent ? sink.data[sink.prev_challenge_slot] : F128{0, 0};
    MemberState& m = st.members[sink.member_idx];
    update_active_weight(m, sink.data, sink.batch_round, r_prev);
    const FieldOps ops{};
    F128 poly[kMaxDegree + 1] = {};
    unsigned deg = sink.member_degree;

    if (sink.mode == kSinkGruenCubic) {
      const uint32_t g_idx = sink.local_round - m.gruen_start;
      const bool first_g = (sink.flags & kSinkGruenFirst) != 0u;
      F128 s = {1, 0};
      if (!first_g) {
        const F128 eq_prev = f128_add(F128{1, 0}, f128_add(sink.tau[g_idx - 1u], r_prev));
        s = f128_mul(m.scalar, eq_prev);
        m.claim = eval_poly_horner(m.prev_poly, m.prev_degree, r_prev);
      } else if (sink.local_round > 0u) {
        m.claim = eval_poly_horner(m.prev_poly, m.prev_degree, r_prev);
      } else if ((sink.flags & kSinkClaimKnown) != 0u) {
        m.claim = m.initial_claim;
      }
      m.scalar = s;
      const F128 tau_j = sink.tau[g_idx];
      if ((s.lo | s.hi) != 0) {
        F128 moments[3];
        moments[0] = sums[0];
        moments[1] = sums[1];
        const bool use_summed_q1 =
            ((sink.flags & kSinkAtOne) != 0u) || ((tau_j.lo | tau_j.hi) == 0);
        if (use_summed_q1) {
          if (count < 3) {
            sink.data[0] = {uint64_t(sink.op_begin) + 1ull, 2ull};
            moments[2] = {0, 0};
          } else {
            moments[2] = sums[2];
          }
        } else {
          const F128 l0 = first_g ? F128{tau_j.lo ^ 1u, tau_j.hi}
                                  : f128_mul(s, F128{tau_j.lo ^ 1u, tau_j.hi});
          const F128 l1 = first_g ? tau_j : f128_mul(s, tau_j);
          const F128 inv_l1 = f128_inv(l1);
          bje_recipe::gruen_recover_q1(ops, &m.claim, &l0, &moments[0], &inv_l1, &moments[2]);
        }
        if (first_g) {
          const F128 l0 = {tau_j.lo ^ 1u, tau_j.hi};
          const F128 b = f128_add(f128_add(moments[0], moments[2]), moments[1]);
          poly[0] = f128_mul(l0, moments[0]);
          poly[1] = f128_add(f128_mul(l0, b), moments[0]);
          poly[2] = f128_add(f128_mul(l0, moments[1]), b);
          poly[3] = moments[1];
        } else {
          bje_recipe::gruen_cubic_unscaled(ops, moments, &s, &tau_j, poly);
        }
      }
      deg = 3u;
    } else if (sink.mode == kSinkDeg2Direct) {
      if (count < 3) {
        sink.data[0] = {uint64_t(sink.op_begin) + 1ull, 3ull};
      } else {
        // sums = [even, cross, diag] -> p0 = even, p1 = cross, p2 = diag ^ cross.
        const F128 even = sums[0];
        const F128 cross = sums[1];
        const F128 diag = sums[2];
        poly[0] = even;
        poly[1] = cross;
        poly[2] = f128_add(diag, cross);
      }
      deg = 2u;
    } else if (sink.mode == kSinkDirectPoly) {
      if (deg == 0u || deg > kMaxDegree || count < int(deg + 1u)) {
        sink.data[0] = {uint64_t(sink.op_begin) + 1ull, 3ull};
      } else {
        for (unsigned k = 0; k <= deg; ++k) poly[k] = sums[k];
      }
    }

#pragma unroll
    for (unsigned k = 0; k <= kMaxDegree; ++k) m.prev_poly[k] = poly[k];
    m.prev_degree = deg;
    if (sink.joint_degree == 0u || sink.joint_degree >= kWireSlots || deg > sink.joint_degree) {
      sink.data[0] = {uint64_t(sink.op_begin) + 1ull, 3ull};
    } else {
      wire_add_monomials(st.wire, sink.joint_degree, m.prev_poly, deg, m.weight);
    }

    if (sink.flags & kSinkFinishRound) {
      apply_inactive_padding(st, sink.data, sink.batch_round, sink.joint_degree, r_prev);
      st.batch_round = sink.batch_round + 1u;
    }
  }
  __syncthreads();

  if ((sink.flags & kSinkFinishRound) && sink.op_begin < sink.op_end) {
    if (!st.sponge_initialized) {
      init_sponge_from_data(st.sponge, sink.data);
      if (threadIdx.x == 0u) st.sponge_initialized = 1u;
      __syncthreads();
    }
    for (uint32_t i = sink.op_begin; i < sink.op_end; ++i) {
      if (__syncthreads_or(threadIdx.x == 0u && sink.data[0].lo != 0)) return;
      execute_op(sink.ops[i], i, sink.data, st, sink.joint_degree);
    }
  }
}

template <int N>
__device__ __forceinline__ void finish_round_sink(const RoundSink& sink, const F128 (&sums)[N]) {
  __shared__ RoundSink s_sink;
  __shared__ F128 s_sums[N];
  if (threadIdx.x == 0u) {
    s_sink = sink;
#pragma unroll
    for (int k = 0; k < N; ++k) s_sums[k] = sums[k];
  }
  __syncthreads();
  finish_round_sink_impl(&s_sink, s_sums, N);
}

// `lt(point, end)` over `bits` coordinates; returns 1 when `end >= 2^bits`.
// Out-of-line and guarded on zero `lt` so no compile-time 0 or 1 reaches `clmad`.
static __device__ __noinline__ F128 less_than_point(const F128* point, uint32_t bits,
                                                    uint64_t end) {
  if (bits < 64u && (end >> bits) != 0) return {1, 0};
  if (bits == 0u) return {0, 0};
  F128 lt = (end & 1u) ? F128{point[0].lo ^ 1u, point[0].hi} : F128{0, 0};
  for (uint32_t k = 1u; k < bits; ++k) {
    const F128 a = point[k];
    const F128 one_plus_a = {a.lo ^ 1u, a.hi};
    const bool nonzero = (lt.lo | lt.hi) != 0ull;
    if ((end >> k) & 1u) {
      lt = nonzero ? f128_add(one_plus_a, f128_mul(a, lt)) : one_plus_a;
    } else {
      lt = nonzero ? f128_mul(one_plus_a, lt) : F128{0, 0};
    }
  }
  return lt;
}

}  // namespace bje
