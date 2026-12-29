// CUDA kernels and runtime entry points for the Keccak GKR backend (`src/keccak_gkr/cuda.rs`).
#include <cstddef>
#include <cuda_runtime.h>

// Keep unit-constant guarding on and apply the runtime operand barrier only at
// explicit unit-constant sites (`f128_mul_guarded`) to avoid NVIDIA bug 7129386
// without penalizing every `clmad` across the TU.
#define BJC_CLMAD_UNIT_GUARD
#include "keccak_gkr/kernels.cuh"

namespace bjk {
namespace {

constexpr unsigned FULL = 0xffffffffu;

__device__ __forceinline__ void xor_atomic(F128* out, F128 v) {
  auto* words = reinterpret_cast<unsigned long long*>(out);
  atomicXor(words, (unsigned long long)v.lo);
  atomicXor(words + 1, (unsigned long long)v.hi);
}

__device__ __forceinline__ F128 warp_xor(F128 v) {
#pragma unroll
  for (int offset = 16; offset > 0; offset /= 2) {
    const F128 other = bjc::shuffle_xor(v, offset);
    v = bjc::f128_add(v, other);
  }
  return v;
}

// The XOR of every thread's value, in thread 0. `scratch` holds one value per warp.
__device__ __forceinline__ F128 block_xor(F128 v, F128* scratch) {
  v = warp_xor(v);
  const unsigned warp = threadIdx.x / 32, warps = (blockDim.x + 31) / 32;
  if (threadIdx.x % 32 == 0) scratch[warp] = v;
  __syncthreads();
  F128 out = zero();
  if (threadIdx.x == 0)
    for (unsigned w = 0; w < warps; ++w) out = bjc::f128_add(out, scratch[w]);
  __syncthreads();
  return out;
}

__device__ __forceinline__ void transpose_lane(uint64_t* out, uint32_t* tile, uint64_t value) {
  const unsigned t = threadIdx.x;
  for (unsigned z = 0; z < 64; ++z) {
    const uint32_t bits = __ballot_sync(FULL, (value >> z) & 1);
    if (t % 32 == 0) tile[z * 16 + t / 32] = bits;
  }
  __syncthreads();
  out[t] = tile[2*t] | (uint64_t(tile[2*t+1]) << 32);
  __syncthreads();
}

__global__ void __launch_bounds__(BLOCK) witness_kernel(WitnessLaunch l) {
  __shared__ uint32_t stage[64 * 16];
  const uint32_t g = blockIdx.x, t = threadIdx.x;
  uint64_t a[LANES], u[LANES];
  const auto* input = slice(l.extent, g);
#pragma unroll
  for (uint32_t lane = 0; lane < LANES; ++lane)
    a[lane] = occupied(l, g, t) ? input[t * LANES + lane] : 0;
  // The first slice is also the upload buffer. Finish reading it before transposing.
  __syncthreads();
  for (uint32_t segment = 0; segment < l.extent.segments; ++segment) {
    auto* out = slice(l.extent, segment * l.extent.groups.stored + g);
#pragma unroll
    for (uint32_t lane = 0; lane < LANES; ++lane)
      transpose_lane(out + lane * 64 * WORDS, stage, a[lane]);
    if (segment + 1 < l.extent.segments || l.outputs)
      for (uint32_t k = 1; k <= l.extent.depth; ++k) {
        linear(a, u);
        chi_iota(u, a, segment * l.extent.depth + k);
      }
  }
  if (!l.outputs || g >= l.extent.groups.first + l.extent.groups.second) return;
  __shared__ F128 scratch[BLOCK / 32];
  const unsigned i = logical(l.extent.groups, g) * BLOCK + t;
  const auto weight = eq_entry(at<const F128>(l.point), 0, l.low, i);
  auto* out = at<F128>(l.outputs) + (1 + (i >> l.low)) * LANES;
  // Two 256-instance corners share a block, but never a warp.
  const bool split = (1u << l.low) < BLOCK;
#pragma unroll
  for (uint32_t lane = 0; lane < LANES; ++lane) {
    const auto v = output_delta(l, weight, lane, a[lane]);
    const auto sum = split ? warp_xor(v) : block_xor(v, scratch);
    if (split ? t % 32 == 0 : t == 0) xor_atomic(out + lane, sum);
  }
}

__global__ void eq_kernel(EqLaunch l, uint64_t total, const unsigned* status = nullptr) {
  if (status && *status) return;
  auto* out = at<F128>(l.out);
  for (uint64_t i = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; i < total;
       i += uint64_t(gridDim.x) * blockDim.x)
    out[i] = eq_suffix(l, i);
}

constexpr uint32_t MIDDLE_CHUNK = 256;

__global__ void __launch_bounds__(64) middle_kernel(MiddleLaunch l, const unsigned* status = nullptr) {
  if (status && *status) return;
  __shared__ F128 table[8 * 256];
  __shared__ F128 low[64];
  __shared__ F128 scratch[2];
  const uint32_t t = threadIdx.x;
  const auto* point = at<const F128>(l.point);
  low[t] = eq_entry(point, 0, 6, t);
  __syncthreads();
  for (uint32_t e = t; e < 8 * 256; e += 64) table[e] = byte_subset(low, e);
  __syncthreads();
  const uint32_t segment = blockIdx.x / LANES, lane = blockIdx.x % LANES;
  const uint32_t j = 64 * lane + t;
  const uint64_t words = uint64_t(l.extent.groups.stored) * WORDS;
  const uint64_t begin = uint64_t(blockIdx.y) * MIDDLE_CHUNK;
  const uint64_t end = begin + MIDDLE_CHUNK < words ? begin + MIDDLE_CHUNK : words;
  const auto* eq = at<const F128>(l.eq_high);
  F128Accumulator acc;
  for (uint64_t word = begin; word < end; ++word) {
    const uint64_t* block = slice(l.extent, segment * l.extent.groups.stored + uint32_t(word / WORDS));
    acc.add(eq[word], lookup_bytes(table, block[j * WORDS + word % WORDS], 8));
  }
  const F128 total = block_xor(f128_mul_guarded(acc.reduce(), F128{uint64_t(1) << t, 0}), scratch);
  if (t == 0) xor_atomic(at<F128>(l.out) + LANES * segment + lane, total);
}

constexpr uint32_t PRODUCT_WARPS = 8;

// Resident equality tables combine each omitted interval at its representative.
// The standalone backend still passes dense weights.
template <bool Prepared>
__device__ __forceinline__ F128 row_weight(const Groups& g, uint32_t row, uint64_t address) {
  const F128* eq = at<const F128>(address);
  if constexpr (Prepared) return eq[logical(g, row)];
  return group_weight(g, row, eq);
}

template <bool Prepared, bool SplitRow = false>
__device__ __forceinline__ void product_tile(ProductsLaunch l) {
  __shared__ F128 weight;
  __shared__ uint32_t table[EMBED_TABLE];
  __shared__ F128 lookup[4 * 256];
  __shared__ F128 low[32];
  __shared__ F128 sums[PRODUCT_BITS];
  const uint32_t t = threadIdx.x, lane = t % 32, warp = t / 32;
  for (uint32_t e = t; e < EMBED_TABLE; e += blockDim.x) table[e] = at<const uint32_t>(l.embed)[e];
  if (t < 32) low[t] = eq_entry(at<const F128>(l.point), 0, 5, t);
  if (t < PRODUCT_BITS) sums[t] = zero();
  if (t == 0) weight = row_weight<Prepared>(l.extent.groups, blockIdx.x, l.eq_high);
  __syncthreads();
  for (uint32_t e = t; e < 4 * 256; e += blockDim.x) lookup[e] = byte_subset(low, e);
  __syncthreads();
  const uint32_t row = blockIdx.x;
  const uint64_t* block = slice(l.extent, row);
  const auto* weights = at<const F128>(l.weights);
  F128Accumulator low_acc, high_acc;
  // Eight lanes load a complete slice. The warp reuses each of the five
  // embeddings in all three chi terms.
  const uint32_t limit = SplitRow ? 64u : ROW;
  for (uint32_t i = warp; i < limit; i += PRODUCT_WARPS) {
    const uint32_t first = SplitRow ? blockIdx.y * ROW + i : (i / 64) * ROW + i % 64;
    uint32_t e[5];
#pragma unroll
    for (uint32_t x = 0; x < 5; ++x) {
      const auto* words = block + (first + 64 * x) * WORDS;
      const auto word = lane < WORDS ? words[lane] : uint64_t(0);
      const auto bits = __shfl_sync(FULL, static_cast<unsigned long long>(word), lane / 4);
      e[x] = embed(table, uint32_t(bits >> (16 * (lane % 4))) & 0xffff);
    }
#pragma unroll
    for (uint32_t x = 0; x < 5; ++x) {
      const auto c = e[(x + 2) % 5];
      const uint64_t product = clmul24(l.ones, e[x] ^ c) ^ clmul24(e[(x + 1) % 5], c);
      uint32_t mine_low = 0, mine_high = 0;
#pragma unroll
      for (uint32_t k = 0; k < 32; ++k) {
        const uint32_t mask = __ballot_sync(FULL, (product >> k) & 1);
        if (lane == k) mine_low = mask;
      }
#pragma unroll
      for (uint32_t k = 32; k < PRODUCT_BITS; ++k) {
        const uint32_t mask = __ballot_sync(FULL, (product >> k) & 1);
        if (lane == k - 32) mine_high = mask;
      }
      const F128 w = weights[first + 64 * x];
      low_acc.add(w, lookup_bytes(lookup, mine_low, 4));
      if (lane + 32 < PRODUCT_BITS) high_acc.add(w, lookup_bytes(lookup, mine_high, 4));
    }
  }
  const F128 low_sum = low_acc.reduce(), high_sum = high_acc.reduce();
  auto* shared_words = reinterpret_cast<unsigned long long*>(sums);
  atomicXor(shared_words + 2 * lane, (unsigned long long)low_sum.lo);
  atomicXor(shared_words + 2 * lane + 1, (unsigned long long)low_sum.hi);
  if (lane + 32 < PRODUCT_BITS) {
    atomicXor(shared_words + 2 * (lane + 32), (unsigned long long)high_sum.lo);
    atomicXor(shared_words + 2 * (lane + 32) + 1, (unsigned long long)high_sum.hi);
  }
  __syncthreads();
  if (t < PRODUCT_BITS) xor_atomic(at<F128>(l.out) + t, bjc::f128_mul(sums[t], weight));
}

__global__ void __launch_bounds__(32 * PRODUCT_WARPS) products_kernel(ProductsLaunch l) {
  product_tile<false, true>(l);
}

constexpr uint32_t SKIP_THREADS = 192;
constexpr uint32_t SKIP_GROUP = 96;
constexpr uint32_t SKIP_ZTILE = 4;

__global__ void __launch_bounds__(SKIP_THREADS) skip_kernel(SkipLaunch l) {
  __shared__ F128 powers[POWER_TABLE];
  __shared__ uint32_t table[EMBED_TABLE];
  __shared__ uint32_t pe[2][SKIP_ZTILE][5][16];
  __shared__ F128 w_tile[2][SKIP_ZTILE][5];
  __shared__ F128 partial[POINTS];

  const uint32_t t = threadIdx.x;
  for (uint32_t e = t; e < POWER_TABLE; e += blockDim.x) powers[e] = at<const F128>(l.powers)[e];
  for (uint32_t e = t; e < EMBED_TABLE; e += blockDim.x) table[e] = at<const uint32_t>(l.embed)[e];
  __syncthreads();

  const uint32_t row = blockIdx.x, half = blockIdx.y, r = blockIdx.z;
  const uint64_t* block = slice(l.extent, row) + r * ROW * WORDS;
  const auto* weights = at<const F128>(l.weights) + r * ROW;

  const uint32_t zh = t / SKIP_GROUP;
  const uint32_t local_t = t % SKIP_GROUP;
  const bool active = local_t < POINTS;
  const bool binary = local_t < 16;
  uint32_t point = 0;
  uint32_t pack_set = 0;
  if (binary) {
    point = (local_t & 1u) + 3u * ((local_t >> 1) & 1u) + 9u * ((local_t >> 2) & 1u) +
            27u * ((local_t >> 3) & 1u);
    pack_set = 1u << local_t;
  } else if (active) {
    // Group non-binary points by pack count (2, 4, 8, 16) to minimize warp divergence.
    const uint32_t target = local_t - 16;
    uint32_t seen = 0;
    for (uint32_t infs = 1; infs <= 4 && !pack_set; ++infs) {
      for (uint32_t p = 0; p < POINTS; ++p) {
        uint32_t cnt = 0, tmp = p;
        for (uint32_t k = 0; k < 4; ++k, tmp /= 3)
          if (tmp % 3 == 2) ++cnt;
        if (cnt == infs) {
          if (seen == target) {
            point = p;
            pack_set = point_packs(p);
            break;
          }
          ++seen;
        }
      }
    }
  }

  F128Accumulator acc;
  for (uint32_t zt = 0; zt < 32 / SKIP_ZTILE; ++zt) {
    if (t < 2 * SKIP_ZTILE * 5 * 4) {
      const uint32_t wi = t & 3u;
      const uint32_t pos = t >> 2;
      const uint32_t x = pos % 5u;
      const uint32_t dz = (pos / 5u) & (SKIP_ZTILE - 1u);
      const uint32_t load_zh = pos / (5u * SKIP_ZTILE);
      const uint32_t z = 32u * load_zh + SKIP_ZTILE * zt + dz;
      const uint64_t word = block[(64u * x + z) * WORDS + 4u * half + wi];
#pragma unroll
      for (uint32_t k = 0; k < 4; ++k)
        pe[load_zh][dz][x][4u * wi + k] = embed(table, uint32_t(word >> (16u * k)) & 0xffffu);
    }
    if (t < 2 * SKIP_ZTILE * 5) {
      const uint32_t x = t % 5u;
      const uint32_t dz = (t / 5u) & (SKIP_ZTILE - 1u);
      const uint32_t load_zh = t / (5u * SKIP_ZTILE);
      const uint32_t z = 32u * load_zh + SKIP_ZTILE * zt + dz;
      w_tile[load_zh][dz][x] = weights[64u * x + z];
    }
    __syncthreads();

    if (active) {
      for (uint32_t dz = 0; dz < SKIP_ZTILE; ++dz) {
        uint32_t e[5];
        if (binary) {
#pragma unroll
          for (uint32_t x = 0; x < 5; ++x) e[x] = pe[zh][dz][x][local_t];
        } else {
#pragma unroll
          for (uint32_t x = 0; x < 5; ++x) e[x] = 0;
          uint32_t mask = pack_set;
          while (mask) {
            const uint32_t q = uint32_t(__ffs(int(mask)) - 1);
            mask &= mask - 1u;
#pragma unroll
            for (uint32_t x = 0; x < 5; ++x) e[x] ^= pe[zh][dz][x][q];
          }
        }
#pragma unroll
        for (uint32_t x = 0; x < 5; ++x) {
          const uint32_t ec = e[(x + 2) % 5];
          uint64_t product = clmul24(e[(x + 1) % 5], ec);
          if (binary) product ^= clmul24(l.ones, e[x] ^ ec);
          acc.add(w_tile[zh][dz][x], lookup_bytes(powers, product, 6));
        }
      }
    }
    __syncthreads();
  }

  if (active && zh == 0) partial[local_t] = acc.reduce();
  __syncthreads();
  if (active && zh == 1) {
    const F128 total = bjc::f128_add(acc.reduce(), partial[local_t]);
    const F128 weight = group_weight(l.extent.groups, row, at<const F128>(l.eq_group), 2, half);
    xor_atomic(at<F128>(l.out) + point, bjc::f128_mul(total, weight));
  }
}

__device__ __forceinline__ void finish_round(RoundTerms& terms, F128 weight, F128* sums,
                                             bool strip = false) {
  F128 values[ROUND_SUMS] = {terms.zero.reduce(), terms.infinity.reduce(), terms.one.reduce()};
  if (strip) {
#pragma unroll
    for (unsigned k = 0; k < ROUND_SUMS; ++k) values[k] = local::warp_sum(values[k]);
  } else {
    local::sum_many(values);
  }
  if (strip ? threadIdx.x % 32 == 0 : threadIdx.x == 0) {
#pragma unroll
    for (unsigned k = 0; k < ROUND_SUMS; ++k)
      xor_atomic(sums + k, bjc::f128_mul(values[k], weight));
  }
}

template <bool Prepared, bool SplitRow = false>
__device__ __forceinline__ void build_tile(BuildLaunch l) {
  __shared__ F128 nibbles[NIBBLE_TABLE];
  const uint32_t t = threadIdx.x;
  for (uint32_t e = t; e < NIBBLE_TABLE; e += blockDim.x) nibbles[e] = at<const F128>(l.nibbles)[e];
  __syncthreads();
  const uint32_t pair = blockIdx.x;
  const uint64_t* block = slice(l.extent, pair);
  const uint32_t r = SplitRow ? blockIdx.y : t / 64;
  const uint32_t z = SplitRow ? t : t % 64;
  auto* rows = at<F128>(l.rows);
  F128 a[5], b[5];
#pragma unroll
  for (uint32_t x = 0; x < 5; ++x) {
    const uint32_t j = 64 * (x + 5 * r) + z;
    a[x] = fold_half(block + j * WORDS, nibbles);
    b[x] = fold_half(block + j * WORDS + 4, nibbles);
    rows[uint64_t(2 * pair) * BITS + j] = a[x];
    rows[uint64_t(2 * pair + 1) * BITS + j] = b[x];
  }
  RoundTerms terms;
  round_terms(a, b, at<const F128>(l.weights), at<const F128>(l.constants), r, z, terms);
  const bool leader = SplitRow ? t % 32 == 0 : t == 0;
  const F128 weight = leader ? row_weight<Prepared>(l.extent.groups, pair, l.eq_high) : zero();
  finish_round(terms, weight, at<F128>(l.sums), SplitRow);
}

__global__ void __launch_bounds__(64) build_kernel(BuildLaunch l) {
  build_tile<false, true>(l);
}

template <bool Prepared>
__device__ __forceinline__ void fold_tile(FoldLaunch l, uint32_t pair, unsigned strips = 1,
                                          const F128* rho_dev = nullptr) {
  const uint32_t t = threadIdx.x, z = t % 64;
  const bool strip = strips > 1;
  if (strip && t >= 64) return;
  const uint32_t r = strip ? blockIdx.x % strips : t / 64;
  const uint32_t dst_rows = (l.src_rows + 1) / 2;
  const uint32_t base = 4 * logical(l.target, pair);
  const uint32_t left = 2 * compact(l.source, base / 2);
  const uint32_t right = 2 * compact(l.source, base / 2 + 1);
  const F128 rho = rho_dev ? *rho_dev : F128{l.rho_lo, l.rho_hi};
  const auto* src = at<const F128>(l.src);
  auto* dst = at<F128>(l.dst);
  F128 a[5], b[5];
#pragma unroll
  for (uint32_t x = 0; x < 5; ++x) {
    const uint32_t j = 64 * (x + 5 * r) + z;
    F128 s[4];
#pragma unroll
    for (uint32_t k = 0; k < 4; ++k) {
      const uint32_t source = (k < 2 ? left : right) + k % 2;
      s[k] = base + k < l.src_rows ? src[uint64_t(source) * BITS + j] : zero();
    }
    a[x] = fold_pair(s[0], s[1], rho);
    b[x] = fold_pair(s[2], s[3], rho);
    dst[uint64_t(2 * pair) * BITS + j] = a[x];
    if (2 * pair + 1 < dst_rows) dst[uint64_t(2 * pair + 1) * BITS + j] = b[x];
  }
  if (!l.with_round) return;
  RoundTerms terms;
  round_terms(a, b, at<const F128>(l.weights), at<const F128>(l.constants), r, z, terms);
  const bool leader = strip ? t % 32 == 0 : t == 0;
  const F128 weight = leader ? row_weight<Prepared>(l.target, pair, l.eq) : zero();
  finish_round(terms, weight, at<F128>(l.sums), strip);
}

__global__ void __launch_bounds__(64) fold_kernel(FoldLaunch l, const F128* rho_dev = nullptr) {
  fold_tile<false>(l, blockIdx.x / 5, 5, rho_dev);
}

__global__ void __launch_bounds__(256) inputs_kernel(InputsLaunch l) {
  __shared__ F128 lookup[4 * 256];
  __shared__ F128 low[32];
  const uint32_t t = threadIdx.x;
  if (t < 32) low[t] = eq_entry(at<const F128>(l.point), 0, 5, t);
  __syncthreads();
  for (uint32_t e = t; e < 4 * 256; e += blockDim.x) lookup[e] = byte_subset(low, e);
  __syncthreads();
  const uint32_t segment = blockIdx.x / LANES, lane = blockIdx.x % LANES;
  const uint32_t i = t % 16, z = 16 * blockIdx.y + t / 16;
  const uint32_t j = 64 * lane + z;
  const auto* eq = at<const F128>(l.eq_high);
  F128Accumulator acc;
  for (uint32_t g = 0; g < l.extent.groups.stored; ++g) {
    const uint64_t* block = slice(l.extent, segment * l.extent.groups.stored + g);
    uint32_t mask = 0;
    for (uint32_t w = 0; w < WORDS; ++w)
      mask |= gather_packs(block[j * WORDS + w] >> i) << (4 * w);
    acc.add(eq[g], lookup_bytes(lookup, mask, 4));
  }
  at<F128>(l.out)[(uint64_t(i) + 16 * (LANES * segment + lane)) * 64 + z] = acc.reduce();
}

constexpr uint32_t SHARED_MAX_ROUNDS = 48;
constexpr uint32_t SHARED_MAX_Y_VARS = 32;
constexpr uint32_t SHARED_MAX_BITZ = 37;
constexpr uint32_t SHARED_TICK_FIELDS = 8960;

struct SharedTickPlan {
  uint64_t duplex_lanes[25];
  uint32_t absorb_pos;
  uint32_t squeeze_pos;
  uint32_t bitz_rounds;
  uint32_t keccak_y_vars;
  uint32_t keccak_rounds;
  uint32_t child_bits;
  uint64_t child_bound;
  uint64_t bitz_global;
  uint64_t bitz_slots;
  uint64_t bitz_fault;
  uint64_t keccak_point;
  uint64_t keccak_weights;
  uint64_t keccak_out;
  uint64_t keccak_sums;
  uint64_t keccak_nibbles;
  uint64_t keccak_endpoint_row;
  F128 claims[2];
  F128 coeffs[2];
  F128 kappa;
  F128 mu[16];
  F128 bitz_point[SHARED_MAX_BITZ];
  uint32_t round_bits[SHARED_MAX_ROUNDS];
  uint64_t round_bounds[SHARED_MAX_ROUNDS];
};
static_assert(sizeof(SharedTickPlan) == 1808);

struct SharedTickReceipt {
  uint32_t status;
  uint32_t bitz_fault;
  uint64_t child_nonce;
  uint64_t round_nonces[SHARED_MAX_ROUNDS];
  F128 round_msgs[SHARED_MAX_ROUNDS][5];
  F128 challenges[SHARED_MAX_ROUNDS];
  F128 children[4];
  F128 terminals[3];
  F128 selector[2];
};
static_assert(sizeof(SharedTickReceipt) == 5152);
static_assert(offsetof(SharedTickReceipt, challenges) == 4240);
static_assert(offsetof(SharedTickReceipt, selector) == 5120);

struct SharedTickBuffer {
  SharedTickReceipt receipt;
  Duplex duplex;
  SharedTickPlan plan;
  F128 running_claim;
  F128 bitz_prefix;
  F128 bitz_value;
  F128 bitz_padding;
  F128 keccak_prefix;
  F128 keccak_value;
  F128 keccak_padding;
  F128 skips[2][POINTS];
  uint32_t skip_side;
  uint32_t skip_points;
  uint32_t pos_side;
  F128 pos[2][4][1024];
};
static_assert(sizeof(SharedTickBuffer) <= SHARED_TICK_FIELDS * sizeof(F128));

__device__ __forceinline__ F128 eval_poly_guarded(const F128* coeffs, uint32_t deg, F128 x) {
  F128 value = coeffs[deg];
  while (deg != 0) value = bjc::f128_add(coeffs[--deg], f128_mul_guarded(x, value));
  return value;
}

__device__ __forceinline__ bool shared_tick_grind(Duplex& s, uint32_t bits, uint64_t bound,
                                                  uint64_t* nonce_out) {
  __shared__ unsigned long long s_best;
  __shared__ uint64_t s_word;
  if (bits == 0) {
    if (!tid()) *nonce_out = 0;
    __syncthreads();
    return true;
  }
  if (bits >= 64 || bound == 0) return false;
  const unsigned pos = (s.absorb_pos % 128) / 8;
  const uint64_t mask = (uint64_t(1) << bits) - 1;
  if (!tid()) s_best = static_cast<unsigned long long>(bound);
  __syncthreads();
  for (uint64_t base = 0; base < bound; base += blockDim.x) {
    const uint64_t candidate = base + tid();
    if (candidate < bound) {
      uint64_t a[25];
#pragma unroll
      for (unsigned j = 0; j < 25; ++j) a[j] = (j == pos) ? candidate : s.lanes[j];
      if ((bjc::grind_digest(a) & mask) == 0)
        atomicMin(&s_best, static_cast<unsigned long long>(candidate));
    }
    __syncthreads();
    const uint64_t best = static_cast<uint64_t>(s_best);
    __syncthreads();
    if (best < bound) break;
  }
  const uint64_t best = static_cast<uint64_t>(s_best);
  if (best >= bound) return false;
  if (!tid()) {
    *nonce_out = best;
    s_word = best;
  }
  __syncthreads();
  absorb(s, &s_word, 1);
  if (tid() < 32) bjg::sponge_squeeze(s, 1);
  __syncthreads();
  return true;
}

__global__ void __launch_bounds__(256)
shared_tick_init_kernel(SharedTickBuffer* state, const __grid_constant__ SharedTickPlan plan) {
  const uint32_t t = threadIdx.x;
  const uint32_t total = plan.bitz_rounds > plan.keccak_rounds ? plan.bitz_rounds : plan.keccak_rounds;
  const bool valid = plan.absorb_pos <= 128 && plan.squeeze_pos <= 128 &&
      ((plan.absorb_pos | plan.squeeze_pos) & 7u) == 0 && plan.bitz_rounds >= 1 &&
      plan.bitz_rounds <= SHARED_MAX_BITZ && plan.keccak_y_vars >= 5 &&
      plan.keccak_y_vars <= SHARED_MAX_Y_VARS && plan.keccak_rounds == plan.keccak_y_vars + 11 &&
      total <= SHARED_MAX_ROUNDS;
  if (t == 0) {
    state->plan = plan;
    state->receipt.status = valid ? 0u : 0x53000010u;
    state->receipt.bitz_fault = 0;
    state->receipt.child_nonce = 0;
    state->duplex.absorb_pos = plan.absorb_pos;
    state->duplex.squeeze_pos = plan.squeeze_pos;
    state->skip_side = 0;
    state->skip_points = POINTS;
    state->pos_side = 0;
    state->bitz_prefix = F128{1, 0};
    state->bitz_value = plan.claims[0];
    state->bitz_padding = F128{1, 0};
    state->keccak_prefix = F128{1, 0};
    state->keccak_value = plan.claims[1];
    state->keccak_padding = F128{1, 0};
    state->running_claim = bjc::f128_add(
        f128_mul_guarded(plan.coeffs[0], plan.claims[0]),
        f128_mul_guarded(plan.coeffs[1], plan.claims[1]));
  }
  if (t < 25) state->duplex.lanes[t] = plan.duplex_lanes[t];
  if (t < SHARED_MAX_ROUNDS) {
    state->receipt.round_nonces[t] = 0;
    state->receipt.challenges[t] = zero();
  }
  if (valid && t < POINTS) state->skips[0][t] = at<const F128>(plan.keccak_out)[t];
}

__global__ void __launch_bounds__(256) shared_tick_nibbles_kernel(SharedTickBuffer* state) {
  __shared__ uint32_t s_abort;
  __shared__ F128 weights[256];
  const uint32_t t = threadIdx.x;
  if (t == 0) {
    const uint32_t bf = *at<const uint32_t>(state->plan.bitz_fault);
    if (bf != 0) {
      state->receipt.bitz_fault = bf;
      if (!state->receipt.status) state->receipt.status = 0x53000001u;
    }
    s_abort = state->receipt.status;
  }
  __syncthreads();
  if (s_abort) return;
  weights[t] = f128_mul_guarded(eq_entry(state->receipt.challenges, 0, 4, t / 16),
                                state->plan.mu[t % 16]);
  __syncthreads();
  auto* nibbles = at<F128>(state->plan.keccak_nibbles);
  for (uint32_t e = t; e < NIBBLE_TABLE; e += 256) {
    F128 v = zero();
    for (uint32_t bit = 0; bit < 4; ++bit)
      if ((e >> bit) & 1u) v = bjc::f128_add(v, weights[4 * (e / 16) + bit]);
    nibbles[e] = v;
  }
}

__device__ __forceinline__ local::PositionPair shared_load_pos_pair(const SharedTickBuffer& st,
                                                                    uint32_t pr, uint32_t pair) {
  local::PositionPair p{};
  const uint32_t bit = 2 * pair;
  if (pr == 0) {
    if (bit >= BITS) return p;
    const auto* w = at<const F128>(st.plan.keccak_weights);
    const auto* row = at<const F128>(st.plan.keccak_endpoint_row);
    p.low[0] = w[bit];
    p.delta[0] = bjc::f128_add(w[bit], w[bit + 1]);
#pragma unroll
    for (unsigned m = 1; m < 4; ++m) {
      const F128* base = row + along(bit, m - 1);
      p.low[m] = base[0];
      p.delta[m] = bjc::f128_add(base[0], base[1]);
    }
    return p;
  }
#pragma unroll
  for (unsigned m = 0; m < 4; ++m) {
    const F128* src = st.pos[st.pos_side][m] + bit;
    p.low[m] = src[0];
    p.delta[m] = bjc::f128_add(src[0], src[1]);
  }
  return p;
}

__global__ void __launch_bounds__(256)
shared_tick_step_kernel(SharedTickBuffer* state, uint32_t round) {
  __shared__ uint32_t s_abort;
  __shared__ uint64_t s_words[10];
  __shared__ F128 s_rho;
  const uint32_t t = threadIdx.x;
  if (t == 0) {
    const uint32_t bf = *at<const uint32_t>(state->plan.bitz_fault);
    if (bf != 0) {
      state->receipt.bitz_fault = bf;
      if (!state->receipt.status) state->receipt.status = 0x53000001u;
    }
    s_abort = state->receipt.status;
  }
  __syncthreads();
  if (s_abort) return;

  const auto& plan = state->plan;
  const uint32_t b = plan.bitz_rounds;
  const uint32_t y = plan.keccak_y_vars;
  const uint32_t k = plan.keccak_rounds;
  const uint32_t deg = round < b ? 5u : 3u;
  const auto* k_point = at<const F128>(plan.keccak_point);

  F128 keccak_raw[3] = {zero(), zero(), zero()};
  F128 pos_h[4] = {zero(), zero(), zero(), zero()};
  if (round < 4) {
    const uint32_t later = 3 - round;
    const F128* src = state->skips[state->skip_side];
    F128 v[3] = {zero(), zero(), zero()};
    for (uint32_t idx = t; idx < (1u << later); idx += 256) {
      const F128 w = eq_entry(k_point, round + 1, later, idx);
      const uint32_t base = 3 * local::ternary(idx);
      for (uint32_t m = 0; m < 3; ++m)
        v[m] = bjc::f128_add(v[m], f128_mul_guarded(w, src[base + m]));
    }
    local::sum_many(v);
    if (t == 0) {
      keccak_raw[0] = v[0];
      keccak_raw[1] = v[2];
      keccak_raw[2] = v[1];
    }
  } else if (round < y) {
    if (t == 0) {
      const auto* sums = at<const F128>(plan.keccak_sums);
      keccak_raw[0] = sums[0];
      keccak_raw[1] = sums[1];
      keccak_raw[2] = sums[2];
    }
  } else if (round < k) {
    const uint32_t pr = round - y;
    const uint32_t pairs = 1024u >> pr;
    for (uint32_t j = t; j < pairs; j += 256) {
      const auto p = shared_load_pos_pair(*state, pr, j);
      local::position_terms(p, plan.kappa, pos_h);
    }
    local::sum_many(pos_h);
  }

  __shared__ F128 bitz_poly[6];
  __shared__ F128 keccak_poly[4];
  __shared__ F128 batched[6];
  if (t == 0) {
    for (uint32_t j = 0; j < 6; ++j) bitz_poly[j] = batched[j] = zero();
    for (uint32_t j = 0; j < 4; ++j) keccak_poly[j] = zero();
    if (round < b) {
      const auto* global = at<const F128>(plan.bitz_global);
      const F128 tau = plan.bitz_point[round];
      const F128 prefix = state->bitz_prefix;
      const F128 y0 = f128_mul_guarded(prefix, F128{tau.lo ^ 1, tau.hi});
      for (uint32_t j = 0; j < 5; ++j) {
        const F128 c = global[1 + j];
        bitz_poly[j] = bjc::f128_add(bitz_poly[j], f128_mul_guarded(c, y0));
        bitz_poly[j + 1] = bjc::f128_add(bitz_poly[j + 1], f128_mul_guarded(c, prefix));
      }
      const F128 scale = f128_mul_guarded(plan.coeffs[0], state->bitz_padding);
      for (uint32_t j = 0; j <= 5; ++j)
        batched[j] = bjc::f128_add(batched[j], f128_mul_guarded(scale, bitz_poly[j]));
    } else {
      const F128 contrib = f128_mul_guarded(
          f128_mul_guarded(plan.coeffs[0], state->bitz_padding), state->bitz_value);
      batched[0] = bjc::f128_add(batched[0], contrib);
      batched[1] = bjc::f128_add(batched[1], contrib);
    }

    if (round < k) {
      if (round < y) {
        const F128 lo = keccak_raw[0], inf = keccak_raw[1], hi = keccak_raw[2];
        const F128 c[3] = {lo, bjc::f128_add(bjc::f128_add(lo, hi), inf), inf};
        const F128 tau = k_point[round];
        const F128 prefix = state->keccak_prefix;
        const F128 y0 = f128_mul_guarded(prefix, F128{tau.lo ^ 1, tau.hi});
        for (uint32_t j = 0; j < 3; ++j) {
          keccak_poly[j] = bjc::f128_add(keccak_poly[j], f128_mul_guarded(c[j], y0));
          keccak_poly[j + 1] = bjc::f128_add(keccak_poly[j + 1], f128_mul_guarded(c[j], prefix));
        }
      } else {
        for (uint32_t j = 0; j < 4; ++j)
          keccak_poly[j] = f128_mul_guarded(pos_h[j], state->keccak_prefix);
      }
      const F128 scale = f128_mul_guarded(plan.coeffs[1], state->keccak_padding);
      for (uint32_t j = 0; j <= 3; ++j)
        batched[j] = bjc::f128_add(batched[j], f128_mul_guarded(scale, keccak_poly[j]));
    } else {
      const F128 contrib = f128_mul_guarded(
          f128_mul_guarded(plan.coeffs[1], state->keccak_padding), state->keccak_value);
      batched[0] = bjc::f128_add(batched[0], contrib);
      batched[1] = bjc::f128_add(batched[1], contrib);
    }

    F128 sum = zero();
    for (uint32_t j = 1; j <= deg; ++j) sum = bjc::f128_add(sum, batched[j]);
    if (sum.lo != state->running_claim.lo || sum.hi != state->running_claim.hi) {
      state->receipt.status = 0x53000100u + round;
      s_abort = state->receipt.status;
    } else {
      state->receipt.round_msgs[round][0] = batched[0];
      s_words[0] = batched[0].lo;
      s_words[1] = batched[0].hi;
      for (uint32_t j = 2; j <= deg; ++j) {
        state->receipt.round_msgs[round][j - 1] = batched[j];
        s_words[2 * (j - 1)] = batched[j].lo;
        s_words[2 * (j - 1) + 1] = batched[j].hi;
      }
      s_abort = 0;
    }
  }
  __syncthreads();
  if (s_abort) return;

  absorb(state->duplex, s_words, 2 * deg);
  if (!shared_tick_grind(state->duplex, plan.round_bits[round], plan.round_bounds[round],
                         &state->receipt.round_nonces[round])) {
    if (t == 0) state->receipt.status = 0x53000200u + round;
    return;
  }
  const F128 squeezed = squeeze(state->duplex);
  if (t == 0) {
    s_rho = squeezed;
    state->receipt.challenges[round] = squeezed;
    state->running_claim = eval_poly_guarded(batched, deg, squeezed);
    if (round < b) {
      state->bitz_value = eval_poly_guarded(bitz_poly, 5, squeezed);
      state->bitz_prefix = f128_mul_guarded(
          state->bitz_prefix,
          bjc::f128_add(F128{1, 0}, bjc::f128_add(plan.bitz_point[round], squeezed)));
    } else {
      state->bitz_padding =
          f128_mul_guarded(state->bitz_padding, F128{squeezed.lo ^ 1, squeezed.hi});
    }
    if (round < k) {
      state->keccak_value = eval_poly_guarded(keccak_poly, 3, squeezed);
      if (round < y) {
        state->keccak_prefix = f128_mul_guarded(
            state->keccak_prefix,
            bjc::f128_add(F128{1, 0}, bjc::f128_add(k_point[round], squeezed)));
      }
    } else {
      state->keccak_padding =
          f128_mul_guarded(state->keccak_padding, F128{squeezed.lo ^ 1, squeezed.hi});
    }
  }
  __syncthreads();
  const F128 rho = s_rho;

  if (round < 4) {
    const uint32_t next_points = state->skip_points / 3;
    const F128* src = state->skips[state->skip_side];
    F128* dst = state->skips[1 - state->skip_side];
    const F128 curvature = bjc::f128_add(rho, bjc::f128_mul(rho, rho));
    for (uint32_t j = t; j < next_points; j += 256) {
      dst[j] = bjc::f128_add(fold_pair(src[3 * j], src[3 * j + 1], rho),
                             bjc::f128_mul(curvature, src[3 * j + 2]));
    }
    __syncthreads();
    if (t == 0) {
      state->skip_side = 1 - state->skip_side;
      state->skip_points = next_points;
    }
  } else if (round >= y && round < k) {
    const uint32_t pr = round - y;
    const uint32_t pairs = 1024u >> pr;
    const uint32_t dst_side = pr == 0 ? 0u : (1u - state->pos_side);
    for (uint32_t j = t; j < pairs; j += 256) {
      const auto p = shared_load_pos_pair(*state, pr, j);
#pragma unroll
      for (unsigned m = 0; m < 4; ++m)
        state->pos[dst_side][m][j] = bjc::f128_add(p.low[m], bjc::f128_mul(p.delta[m], rho));
    }
    __syncthreads();
    if (t == 0) {
      state->pos_side = dst_side;
    }
  }
}

__global__ void __launch_bounds__(256) shared_tick_finish_kernel(SharedTickBuffer* state) {
  __shared__ uint32_t s_abort;
  __shared__ uint64_t s_words[17];
  const uint32_t t = threadIdx.x;
  if (t == 0) {
    const uint32_t bf = *at<const uint32_t>(state->plan.bitz_fault);
    if (bf != 0) {
      state->receipt.bitz_fault = bf;
      if (!state->receipt.status) state->receipt.status = 0x53000300u;
    }
    s_abort = state->receipt.status;
    if (!s_abort) {
      const auto* slots = at<const F128>(state->plan.bitz_slots);
      for (uint32_t i = 0; i < 4; ++i) {
        const F128 c = slots[i];
        state->receipt.children[i] = c;
        s_words[2 * i] = c.lo;
        s_words[2 * i + 1] = c.hi;
      }
      for (uint32_t i = 0; i < 3; ++i) {
        const F128 term = state->pos[state->pos_side][1 + i][0];
        state->receipt.terminals[i] = term;
        s_words[8 + 3 * i] = 2ull;
        s_words[8 + 3 * i + 1] = term.lo;
        s_words[8 + 3 * i + 2] = term.hi;
      }
    }
  }
  __syncthreads();
  if (s_abort) return;

  absorb(state->duplex, s_words, 17);
  if (!shared_tick_grind(state->duplex, state->plan.child_bits, state->plan.child_bound,
                         &state->receipt.child_nonce)) {
    if (t == 0) state->receipt.status = 0x53000301u;
    return;
  }
  const F128 s0 = squeeze(state->duplex);
  if (t == 0) state->receipt.selector[0] = s0;
  __syncthreads();
  const F128 s1 = squeeze(state->duplex);
  if (t == 0) state->receipt.selector[1] = s1;
}

unsigned grid(uint64_t work, unsigned threads) {
  const uint64_t blocks = (work + threads - 1) / threads;
  return unsigned(blocks == 0 ? 1 : (blocks > 65535 ? 65535 : blocks));
}

cudaStream_t stream_of(uint64_t stream) { return reinterpret_cast<cudaStream_t>(stream); }

int status() { return int(cudaGetLastError()); }

}  // namespace
}  // namespace bjk

using namespace bjk;

extern "C" int bjk_cuda_bind(int device) { return int(cudaSetDevice(device)); }

extern "C" int bjk_cuda_stream_create(uint64_t* stream) {
  cudaStream_t s = nullptr;
  const int result = int(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
  *stream = reinterpret_cast<uint64_t>(s);
  return result;
}

extern "C" int bjk_cuda_stream_destroy(uint64_t stream) {
  return int(cudaStreamDestroy(stream_of(stream)));
}

extern "C" int bjk_cuda_malloc(uint64_t* address, uint64_t bytes) {
  void* pointer = nullptr;
  const int result = int(cudaMalloc(&pointer, bytes));
  *address = reinterpret_cast<uint64_t>(pointer);
  return result;
}

extern "C" int bjk_cuda_free(uint64_t address) {
  return int(cudaFree(reinterpret_cast<void*>(address)));
}

extern "C" int bjk_cuda_upload(uint64_t stream, uint64_t dst, const void* src, uint64_t bytes) {
  return int(cudaMemcpyAsync(reinterpret_cast<void*>(dst), src, bytes, cudaMemcpyHostToDevice,
                             stream_of(stream)));
}

extern "C" int bjk_cuda_download(uint64_t stream, void* dst, uint64_t src, uint64_t bytes) {
  const int result = int(cudaMemcpyAsync(dst, reinterpret_cast<const void*>(src), bytes,
                                         cudaMemcpyDeviceToHost, stream_of(stream)));
  return result != 0 ? result : int(cudaStreamSynchronize(stream_of(stream)));
}

extern "C" int bjk_cuda_zero(uint64_t stream, uint64_t dst, uint64_t bytes) {
  return int(cudaMemsetAsync(reinterpret_cast<void*>(dst), 0, bytes, stream_of(stream)));
}

extern "C" int bjk_cuda_synchronize(uint64_t stream) {
  return int(cudaStreamSynchronize(stream_of(stream)));
}

extern "C" int bjk_cuda_witness(uint64_t stream, const WitnessLaunch* l) {
  witness_kernel<<<l->extent.groups.stored, BLOCK, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_walk(uint64_t stream, const WalkLaunch* l) {
  const int pending = status();
  if (pending != 0) return pending;
  const int launched = int(launch_walk_tiles(*l, nullptr, stream_of(stream)));
  return launched != 0 ? launched : int(cudaStreamSynchronize(stream_of(stream)));
}

extern "C" int bjk_cuda_eq(uint64_t stream, const EqLaunch* l) {
  const uint64_t total = eq_total(*l);
  eq_kernel<<<grid(total, 256), 256, 0, stream_of(stream)>>>(*l, total);
  return status();
}

extern "C" int bjk_cuda_middle(uint64_t stream, const MiddleLaunch* l) {
  const uint64_t words = uint64_t(l->extent.groups.stored) * WORDS;
  const dim3 blocks(LANES * l->extent.segments, unsigned((words + MIDDLE_CHUNK - 1) / MIDDLE_CHUNK));
  middle_kernel<<<blocks, 64, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_products(uint64_t stream, const ProductsLaunch* l) {
  const dim3 blocks(l->extent.groups.stored * l->extent.segments, 5);
  products_kernel<<<blocks, 32 * PRODUCT_WARPS, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_skip(uint64_t stream, const SkipLaunch* l) {
  const dim3 blocks(l->extent.groups.stored * l->extent.segments, 2, 5);
  skip_kernel<<<blocks, SKIP_THREADS, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_build(uint64_t stream, const BuildLaunch* l) {
  const dim3 blocks(l->extent.groups.stored * l->extent.segments, 5);
  build_kernel<<<blocks, 64, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_fold(uint64_t stream, const FoldLaunch* l) {
  fold_kernel<<<5 * fold_pairs(*l), 64, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_inputs(uint64_t stream, const InputsLaunch* l) {
  const dim3 blocks(LANES * l->extent.segments, 4);
  inputs_kernel<<<blocks, 256, 0, stream_of(stream)>>>(*l);
  return status();
}

extern "C" int bjk_cuda_shared_tick_init(uint64_t stream, uint64_t state,
                                         const SharedTickPlan* plan) {
  if (!state || !plan) return int(cudaErrorInvalidValue);
  shared_tick_init_kernel<<<1, 256, 0, stream_of(stream)>>>(at<SharedTickBuffer>(state), *plan);
  return status();
}

extern "C" int bjk_cuda_shared_tick_nibbles(uint64_t stream, uint64_t state) {
  if (!state) return int(cudaErrorInvalidValue);
  shared_tick_nibbles_kernel<<<1, 256, 0, stream_of(stream)>>>(at<SharedTickBuffer>(state));
  return status();
}

extern "C" int bjk_cuda_shared_tick_fold(uint64_t stream, const FoldLaunch* l, uint64_t rho_dev) {
  if (!l || !rho_dev) return int(cudaErrorInvalidValue);
  fold_kernel<<<5 * fold_pairs(*l), 64, 0, stream_of(stream)>>>(*l, at<const F128>(rho_dev));
  return status();
}

extern "C" int bjk_cuda_shared_tick_step(uint64_t stream, uint64_t state, uint32_t round) {
  if (!state) return int(cudaErrorInvalidValue);
  shared_tick_step_kernel<<<1, 256, 0, stream_of(stream)>>>(at<SharedTickBuffer>(state), round);
  return status();
}

extern "C" int bjk_cuda_shared_tick_finish(uint64_t stream, uint64_t state) {
  if (!state) return int(cudaErrorInvalidValue);
  shared_tick_finish_kernel<<<1, 256, 0, stream_of(stream)>>>(at<SharedTickBuffer>(state));
  return status();
}
