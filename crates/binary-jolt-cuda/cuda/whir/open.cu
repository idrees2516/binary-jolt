// Dense WHIR arithmetic, commit sample answers and later-level sample weights.

#include "open.cuh"

struct WhirOpeningArgs {
  uint64_t banks[6];
  uint64_t offsets[6];
  uint64_t len;
  uint64_t low_len;
  uint64_t high_len;
  uint32_t blocks;
  uint32_t reserved;
};
static_assert(sizeof(WhirOpeningArgs) == 16 * 8, "WhirOpeningArgs layout");

template <class T>
__device__ __forceinline__ T* bank(const WhirOpeningArgs& args, unsigned slot) {
  return reinterpret_cast<T*>(args.banks[slot] + args.offsets[slot] * 8);
}

__global__ void __launch_bounds__(THREADS) binary_jolt_whir_dense_fold(WhirOpeningArgs args) {
  const F128 challenge = bank<const F128>(args, 4)[0];
  const F128* src0 = bank<const F128>(args, 0);
  const F128* src1 = bank<const F128>(args, 1);
  F128* dst0 = bank<F128>(args, 2);
  F128* dst1 = bank<F128>(args, 3);
  const bool s0_16 = element_aligned(src0), s0_32 = sector_aligned(src0);
  const bool s1_16 = element_aligned(src1), s1_32 = sector_aligned(src1);
  const bool d0_16 = element_aligned(dst0), d1_16 = element_aligned(dst1);
  const uint64_t step = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t i = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; i < args.len / 2; i += step) {
    F128 p0[2], p1[2];
    if (s0_16) {
      affine_load_pair(src0 + 2 * i, s0_32, p0);
    } else {
      p0[0] = src0[2 * i];
      p0[1] = src0[2 * i + 1];
    }
    if (s1_16) {
      affine_load_pair(src1 + 2 * i, s1_32, p1);
    } else {
      p1[0] = src1[2 * i];
      p1[1] = src1[2 * i + 1];
    }
    const F128 f0 = f128_add(p0[0], f128_mul(challenge, f128_add(p0[0], p0[1])));
    const F128 f1 = f128_add(p1[0], f128_mul(challenge, f128_add(p1[0], p1[1])));
    if (d0_16) affine_store(dst0 + i, f0);
    else dst0[i] = f0;
    if (d1_16) affine_store(dst1 + i, f1);
    else dst1[i] = f1;
  }
}

__global__ void __launch_bounds__(THREADS) binary_jolt_whir_dense_fold_coefficients(WhirOpeningArgs args) {
  const F128 challenge = bank<const F128>(args, 4)[0];
  const F128* src[2] = {bank<const F128>(args, 0), bank<const F128>(args, 1)};
  F128* dst[2] = {bank<F128>(args, 2), bank<F128>(args, 3)};
  const bool src_16[2] = {element_aligned(src[0]), element_aligned(src[1])};
  const bool src_32[2] = {sector_aligned(src[0]), sector_aligned(src[1])};
  const bool dst_16[2] = {element_aligned(dst[0]), element_aligned(dst[1])};
  const bool dst_32[2] = {sector_aligned(dst[0]), sector_aligned(dst[1])};
  F128Accumulator sums[2];
  const uint64_t step = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t i = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; i < args.len / 4; i += step) {
    F128 folded[2][2];
#pragma unroll
    for (unsigned lane = 0; lane < 2; ++lane) {
#pragma unroll
      for (unsigned pair = 0; pair < 2; ++pair) {
        F128 p[2];
        if (src_16[lane]) {
          affine_load_pair(src[lane] + 4 * i + 2 * pair, src_32[lane], p);
        } else {
          p[0] = src[lane][4 * i + 2 * pair];
          p[1] = src[lane][4 * i + 2 * pair + 1];
        }
        folded[lane][pair] = f128_add(p[0], f128_mul(challenge, f128_add(p[0], p[1])));
      }
      if (dst_16[lane]) {
        affine_store_pair(dst[lane] + 2 * i, dst_32[lane], folded[lane]);
      } else {
        dst[lane][2 * i] = folded[lane][0];
        dst[lane][2 * i + 1] = folded[lane][1];
      }
    }
    sums[0].add(folded[0][0], folded[1][0]);
    sums[1].add(f128_add(folded[0][0], folded[0][1]),
                f128_add(folded[1][0], folded[1][1]));
  }
  F128 values[2] = {sums[0].reduce(), sums[1].reduce()};
  bjc::block_reduce<2>(values, bank<F128>(args, 5) + 2 * blockIdx.x);
}

struct ScalarWeights {
  const F128* values;
  const bool aligned16;
  const bool aligned32;

  __device__ explicit ScalarWeights(const F128* ptr)
      : values(ptr), aligned16(element_aligned(ptr)), aligned32(sector_aligned(ptr)) {}

  __device__ __forceinline__ void pair(uint64_t i, F128 (&weight)[2]) const {
    if (aligned16) {
      affine_load_pair(values + 2 * i, aligned32, weight);
    } else {
      weight[0] = values[2 * i];
      weight[1] = values[2 * i + 1];
    }
  }
};

template <class Weights>
__device__ __forceinline__ void scalar_coefficients(const WhirOpeningArgs& args,
                                                    const Weights& weights) {
  const F128* message = bank<const F128>(args, 0);
  const bool msg16 = element_aligned(message), msg32 = sector_aligned(message);
  F128Accumulator sums[2];
  const uint64_t step = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t i = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; i < args.len / 2; i += step) {
    F128 m[2];
    if (msg16) {
      affine_load_pair(message + 2 * i, msg32, m);
    } else {
      m[0] = message[2 * i];
      m[1] = message[2 * i + 1];
    }
    F128 weight[2];
    weights.pair(i, weight);
    sums[0].add(m[0], weight[0]);
    sums[1].add(f128_add(m[0], m[1]), f128_add(weight[0], weight[1]));
  }
  F128 values[2] = {sums[0].reduce(), sums[1].reduce()};
  bjc::block_reduce<2>(values, bank<F128>(args, 2) + 2 * blockIdx.x);
}

__global__ void __launch_bounds__(THREADS) binary_jolt_whir_coefficients(WhirOpeningArgs args) {
  scalar_coefficients(args, ScalarWeights(bank<const F128>(args, 1)));
}

template <unsigned POINTS>
__global__ void __launch_bounds__(THREADS) binary_jolt_whir_scalar_bridge_coefficients(
    WhirOpeningArgs args, WhirBridgeArgs bridge) {
  __shared__ typename BridgeWeights<POINTS>::Subsets subsets;
  scalar_coefficients(args, BridgeWeights<POINTS>(bridge, subsets));
}

__global__ void __launch_bounds__(THREADS) binary_jolt_whir_reduce(WhirOpeningArgs args) {
  const F128* partials = bank<const F128>(args, 0);
  F128 values[2] = {{0, 0}, {0, 0}};
  for (uint64_t i = threadIdx.x; i < args.len; i += THREADS) {
    values[0] = f128_add(values[0], partials[2 * i]);
    values[1] = f128_add(values[1], partials[2 * i + 1]);
  }
  bjc::block_reduce<2>(values, bank<F128>(args, 1));
}

static bool opening_banks(const WhirOpeningArgs* args, unsigned count) {
  for (unsigned i = 0; i < count; ++i) {
    if (!args->banks[i]) return false;
    for (unsigned j = 0; j < i; ++j) {
      if (args->banks[i] == args->banks[j]) return false;
    }
  }
  return true;
}

static bool scalar_input(const WhirOpeningArgs* args) {
  return args && opening_banks(args, 3) && args->len >= 2 && power_of_two(args->len) &&
         args->blocks == grid_for(args->len / 2);
}

extern "C" int binary_jolt_launch_whir_dense_fold(cudaStream_t stream, const WhirOpeningArgs* args) {
  if (!opening_banks(args, 5) || args->len < 2 || !power_of_two(args->len) ||
      args->blocks != grid_for(args->len / 2)) return int(cudaErrorInvalidValue);
  binary_jolt_whir_dense_fold<<<args->blocks, THREADS, 0, stream>>>(*args);
  return int(cudaGetLastError());
}
extern "C" int binary_jolt_launch_whir_dense_fold_coefficients(cudaStream_t stream, const WhirOpeningArgs* args) {
  if (!opening_banks(args, 6) || args->len < 4 || !power_of_two(args->len) ||
      args->blocks != grid_for(args->len / 4)) return int(cudaErrorInvalidValue);
  binary_jolt_whir_dense_fold_coefficients<<<args->blocks, THREADS, 0, stream>>>(*args);
  return int(cudaGetLastError());
}
extern "C" int binary_jolt_launch_whir_coefficients(cudaStream_t stream, const WhirOpeningArgs* args) {
  if (!scalar_input(args)) return int(cudaErrorInvalidValue);
  binary_jolt_whir_coefficients<<<args->blocks, THREADS, 0, stream>>>(*args);
  return int(cudaGetLastError());
}
extern "C" int binary_jolt_launch_whir_reduce(cudaStream_t stream, const WhirOpeningArgs* args) {
  if (!opening_banks(args, 2) || !args->len || args->len > MAX_BLOCKS || args->blocks != 1)
    return int(cudaErrorInvalidValue);
  binary_jolt_whir_reduce<<<1, THREADS, 0, stream>>>(*args);
  return int(cudaGetLastError());
}

extern "C" int binary_jolt_launch_whir_scalar_bridge_coefficients(
    cudaStream_t stream, const WhirOpeningArgs* args, const WhirBridgeArgs* bridge) {
  if (!scalar_input(args) || !bridge_input(bridge) || args->len / 2 != bridge->pairs ||
      args->offsets[1] > (UINT64_MAX - args->banks[1]) / 8 ||
      args->banks[1] + args->offsets[1] * 8 != reinterpret_cast<uintptr_t>(bridge->weight))
    return int(cudaErrorInvalidValue);
  if (bridge->point_stride) {
    binary_jolt_whir_scalar_bridge_coefficients<2><<<args->blocks, THREADS, 0, stream>>>(*args, *bridge);
  } else {
    binary_jolt_whir_scalar_bridge_coefficients<1><<<args->blocks, THREADS, 0, stream>>>(*args, *bridge);
  }
  return int(cudaGetLastError());
}

// Per point, block zero builds the paired Φ columns and the remaining
// blocks expand the split equality tables, including the final face bit.
__global__ void __launch_bounds__(THREADS) binary_jolt_whir_bridge_tables(
    const F128* inputs, F128* tables, unsigned log_rows) {
  const unsigned low_bits = log_rows / 2, high_bits = log_rows - low_bits;
  const unsigned low = 1u << low_bits, high = 1u << high_bits;
  const F128* input = inputs + blockIdx.y * (log_rows + 3);
  F128* output = tables + blockIdx.y * (256 + low + high);
  const unsigned i = threadIdx.x;
  if (!blockIdx.x) {
    __shared__ F128 powers[128];
    if (i < 128) {
      F128 factor = input[0], power = input[1];
#pragma unroll
      for (unsigned bit = 0; bit < 7; ++bit) {
        if ((i >> bit) & 1) power = f128_mul(power, factor);
        factor = f128_mul(factor, factor);
      }
      powers[i] = power;
    }
    __syncthreads();
    if (i < 128) {
      const uint64_t mask = uint64_t(1) << (i & 63);
      const F128 basis = {i < 64 ? mask : 0, i < 64 ? 0 : mask};
      const F128 rx = f128_mul(input[2], basis);
      F128 second = {0, 0};
      for (unsigned j = 0; j < 128; ++j) {
        const uint64_t limb = j < 64 ? rx.lo : rx.hi;
        if ((limb >> (j & 63)) & 1) second = f128_add(second, powers[j]);
      }
      output[2 * i] = powers[i];
      output[2 * i + 1] = second;
    }
    return;
  }
  const unsigned index = (blockIdx.x - 1) * THREADS + i;
  if (index >= low + high) return;
  const bool upper = index >= low;
  const unsigned value = upper ? index - low : index;
  const unsigned bits = upper ? high_bits : low_bits;
  const F128* point = input + 3 + (upper ? low_bits : 0);
  F128 eq = {1, 0};
  for (unsigned j = 0; j < bits; ++j) {
    F128 factor = point[j];
    factor.lo ^= 1 ^ ((value >> j) & 1);
    eq = j ? f128_mul(eq, factor) : factor;
  }
  output[256 + index] = eq;
}

extern "C" int binary_jolt_launch_whir_bridge_tables(cudaStream_t stream, uint64_t inputs,
                                                    uint64_t tables, uint32_t log_rows,
                                                    uint32_t points) {
  if (!inputs || !tables || inputs == tables || !log_rows || log_rows > 32 ||
      !points || points > 2) return int(cudaErrorInvalidValue);
  const unsigned entries = (1u << (log_rows / 2)) + (1u << ((log_rows + 1) / 2));
  const dim3 grid(1 + (entries + THREADS - 1) / THREADS, points);
  binary_jolt_whir_bridge_tables<<<grid, THREADS, 0, stream>>>(
      reinterpret_cast<const F128*>(inputs), reinterpret_cast<F128*>(tables), log_rows);
  return int(cudaGetLastError());
}

struct WhirExpandSampleArgs {
  const F128* factors;
  F128* high_tables;
  uint64_t lower;
  uint64_t upper;
  uint32_t samples;
  uint32_t blocks;
};
static_assert(sizeof(WhirExpandSampleArgs) == 5 * 8, "WhirExpandSampleArgs layout");

__global__ void __launch_bounds__(THREADS) binary_jolt_whir_expand_samples(WhirExpandSampleArgs args) {
  const uint64_t size = args.lower * args.upper;
  const unsigned low_bits = trailing_zeros(args.lower), bits = trailing_zeros(size);
  const F128* upper = args.factors + args.samples * args.lower;
  const uint64_t step = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t i = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; i < args.samples * size;
       i += step) {
    const uint64_t sample = i >> bits;
    const uint64_t lo = i & (args.lower - 1), hi = (i & (size - 1)) >> low_bits;
    args.high_tables[i] = f128_mul(args.factors[sample * args.lower + lo],
                                  upper[sample * args.upper + hi]);
  }
}

extern "C" int binary_jolt_launch_whir_expand_samples(cudaStream_t stream,
                                                       const WhirExpandSampleArgs* args) {
  if (!args || !args->factors || !args->high_tables || !power_of_two(args->lower) ||
      !power_of_two(args->upper) || args->upper < 2 ||
      args->lower > UINT64_MAX / args->upper / SAMPLES ||
      !args->samples || args->samples > SAMPLES ||
      args->blocks != grid_for(args->samples * args->lower * args->upper)) {
    return int(cudaErrorInvalidValue);
  }
  binary_jolt_whir_expand_samples<<<args->blocks, THREADS, 0, stream>>>(*args);
  return int(cudaGetLastError());
}

// Univariate out-of-domain samples of a Johnson level (`docs/book/src/02-commitment.md`),
// as `binary-jolt-pcs/src/sample.rs` splits them: `banks[1]` holds the low tables
// L_0, L_1 of `low_len` entries, then the high tables H_0, H_1 of `high_len`, and
// X_t(z_s) = L_s[t mod low_len]·H_s[t / low_len]. A thread's indices are its
// thread index modulo THREADS, a multiple of `low_len`, so its low entry is fixed:
// L multiplies the thread's sums once, and each value costs one product per sample.

// Per-block sums of ĝ(z_s) = Σ_t g[t]·X_t(z_s) for both samples, in one pass over g.
__global__ void __launch_bounds__(THREADS) binary_jolt_whir_sample_answers(WhirOpeningArgs args) {
  const F128* message = bank<const F128>(args, 0);
  const F128* low = bank<const F128>(args, 1);
  const F128* high = low + SAMPLES * args.low_len;
  const bool msg16 = element_aligned(message);
  const unsigned log_low = trailing_zeros(args.low_len);
  F128Accumulator sums[SAMPLES];
  const uint64_t step = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t t = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; t < args.len; t += step) {
    const F128 g = msg16 ? affine_load(message + t) : message[t];
    const uint64_t h = t >> log_low;
#pragma unroll
    for (unsigned s = 0; s < SAMPLES; ++s) sums[s].add(g, high[s * args.high_len + h]);
  }
  const uint64_t l = threadIdx.x & (args.low_len - 1);
  F128 values[SAMPLES];
#pragma unroll
  for (unsigned s = 0; s < SAMPLES; ++s)
    values[s] = f128_mul(sums[s].reduce(), low[s * args.low_len + l]);
  bjc::block_reduce<SAMPLES>(values, bank<F128>(args, 2) + SAMPLES * uint64_t(blockIdx.x));
}

static bool sample_shape(const WhirOpeningArgs* args, unsigned banks) {
  return args != nullptr && opening_banks(args, banks) && power_of_two(args->low_len) &&
         args->low_len <= THREADS && power_of_two(args->high_len) &&
         args->high_len <= UINT64_MAX / args->low_len &&
         args->len == args->low_len * args->high_len && args->blocks == grid_for(args->len);
}

extern "C" int binary_jolt_launch_whir_sample_answers(cudaStream_t stream,
                                                      const WhirOpeningArgs* args) {
  if (!sample_shape(args, 3)) return int(cudaErrorInvalidValue);
  binary_jolt_whir_sample_answers<<<args->blocks, THREADS, 0, stream>>>(*args);
  return int(cudaGetLastError());
}
