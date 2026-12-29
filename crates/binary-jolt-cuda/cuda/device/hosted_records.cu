// The standalone hosted record rounds of `src/device/schedule/hosted_records.rs`.
//
// `meta` is the lowered image's `u32` metadata (`hosted_records/lower.rs`): leaf
// levels (`HostedLevel`), each round's column views (`HostedView`), the product
// terms with their factor lists, each round's fold jobs (`HostedJob`), the
// endpoint columns or the indicator bank, and the indexed levels' bytes. A level
// is a prefix followed by a power-of-two period indexed by the absolute row; an
// indexed prefix reads its lookup through a byte per row.
//
// Every challenge is a device read of the schedule's draw, so a round never
// waits on the host. A round message is `[c0, c2, ..., cd, c1]` of the batching
// coefficient times the member's round polynomial, with zeros past its width.

#include <type_traits>
#include "bigint/ports.cuh"
#include "launch.cuh"
#include "port_limits.cuh"
#include "ram/wire.cuh"

namespace bjg {
namespace hosted {

static __device__ unsigned g_hosted_round_counter = 0u;

constexpr uint32_t kNone = 0xffffffffu;
constexpr unsigned kMaxFactors = 4;
constexpr unsigned kMaxWidth = 16;
constexpr unsigned kMaxRounds = 32;
constexpr unsigned kGroup = 8;
constexpr unsigned kLevelWords = 8;
constexpr unsigned kViewWords = 4 + 2 * kMaxFactors;
constexpr unsigned kCachedCols = 4;
constexpr unsigned kBatchMaxJobs = 64;
static_assert(kMaxRounds == 32 && kMaxFactors == 4 && kViewWords == 12);
static_assert(kMaxWidth == 16 && kLevelWords == 8 && kGroup == 8);
// CUDA's `gridDim.y` limit. The fold and indicator kernels stride their grid
// rows over the jobs or groups, so a launch caps its rows here.
constexpr uint32_t kMaxGridRows = 65535;

inline unsigned grid_rows(uint32_t work) {
  return work == 0 ? 1u : (work < kMaxGridRows ? work : kMaxGridRows);
}

// The argument structs mirror `src/device/schedule/hosted_records.rs`.
struct HostedFoldArgs {
  const F128* inputs;
  const uint32_t* meta;
  F128* levels;
  const F128* challenge;
  uint32_t jobs_at, jobs, widest, level_at;
};

struct HostedRoundArgs {
  const F128* inputs;
  const uint32_t* meta;
  F128* levels;
  F128* partials;
  const F128* coefficient;
  F128* out;
  const F128* challenge;
  uint64_t pairs;
  uint32_t level_at, view_at, terms_at, terms;
  uint32_t width, degree, blocks, num_cols;
  uint32_t fold_jobs_at, fold_jobs, fold_widest, reserved;
};

struct HostedEndpointArgs {
  const F128* inputs;
  const uint32_t* meta;
  F128* levels;
  F128* out;
  const F128* challenge;
  uint32_t level_at, view_at, columns_at, len;
  uint32_t fold_jobs_at, fold_jobs;
};

struct HostedIndicatorArgs {
  const uint32_t* meta;
  F128* partials;
  const F128* point[kMaxRounds];
  uint64_t records;
  uint32_t bank_at, words, count, rounds, blocks, groups;
};

struct HostedCollectArgs {
  const F128* partials;
  F128* out;
  uint32_t blocks, first, len, reserved;
};

struct BatchPrepJob {
  const F128* coefficient;
  F128* base;
  F128* weight;
  uint64_t claim[2];
  uint32_t kind;
  uint32_t prev_degree;
};

struct BatchPrepArgs {
  const F128* previous;
  uint32_t count;
  uint32_t reserved;
  BatchPrepJob jobs[kBatchMaxJobs];
};

struct BatchAddArgs {
  F128* out;
  const F128* sources[kBatchMaxJobs];
  uint8_t source_degrees[kBatchMaxJobs];
  uint32_t degree;
  uint32_t count;
  uint32_t overwrite;
  uint32_t reserved;
};

static_assert(sizeof(HostedFoldArgs) == 48);
static_assert(sizeof(HostedRoundArgs) == 112);
static_assert(sizeof(HostedEndpointArgs) == 64);
static_assert(sizeof(HostedIndicatorArgs) == 35 * 8 + 24);
static_assert(sizeof(HostedCollectArgs) == 32);
static_assert(sizeof(BatchPrepJob) == 48);
static_assert(sizeof(BatchPrepArgs) == 16 + kBatchMaxJobs * 48);
static_assert(sizeof(BatchAddArgs) == 8 + kBatchMaxJobs * 8 + kBatchMaxJobs + 16);

// The tables a level read needs.
struct Image {
  const F128* inputs;
  const uint32_t* meta;
  const F128* levels;
  uint32_t level_at;
};

// Row `row` of level `level`: `[store, prefix, len, period, period_mask,
// lookup, indices, 0]`, where store 0 is the inputs and 1 the folded levels.
__device__ __forceinline__ F128 level_at(const Image& image, uint32_t level, uint64_t row) {
  const uint32_t* w = image.meta + image.level_at + kLevelWords * level;
  const F128* base = w[0] == 0 ? image.inputs : image.levels;
  if (row < w[2]) {
    if (w[5] != kNone) {
      const uint8_t index = reinterpret_cast<const uint8_t*>(image.meta)[w[6] + row];
      return image.inputs[w[5] + index];
    }
    return base[w[1] + row];
  }
  return base[w[3] + (row & w[4])];
}

// The column-local index of pair coordinate `x`: the bits at the view's
// varying positions, contiguous (`shift | count << 16`) or gathered.
__device__ __forceinline__ uint64_t gather(const uint32_t* view, uint64_t x) {
  if (view[2] != kNone) {
    const uint32_t shift = view[2] & 0xffff, count = view[2] >> 16;
    return (x >> shift) & ((uint64_t(1) << count) - 1);
  }
  uint64_t mask = uint64_t(view[0]) | uint64_t(view[1]) << 32, local = 0;
  for (unsigned k = 0; mask != 0; ++k, mask &= mask - 1) local |= ((x >> (__ffsll(mask) - 1)) & 1) << k;
  return local;
}

// The column of `view` at pair coordinate `x`: the product of its tensor factors,
// each `[level, low | bits << 16]` reading its own bits of the local index.
__device__ __forceinline__ F128 column_at(const Image& image, const uint32_t* view, uint64_t x,
                                          F128Mul mul) {
  const uint64_t local = gather(view, x);
  F128 value{1, 0};
  for (uint32_t k = 0; k < view[3] && k < kMaxFactors; ++k) {
    const uint32_t shape = view[5 + 2 * k];
    const uint64_t row = (local >> (shape & 0xffff)) & ((uint64_t(1) << (shape >> 16)) - 1);
    const F128 factor = level_at(image, view[4 + 2 * k], row);
    value = k == 0 ? factor : mul(value, factor);
  }
  return value;
}

__device__ __forceinline__ F128 fold_pair(F128 low, F128 high, F128 r, F128Mul mul) {
  return f128_add(low, mul(r, f128_add(low, high)));
}

// Each job `[src, dst, prefix, period]` of the range writes level `dst`: its
// prefix folds rows of `src` pairwise, reading `src`'s period past its prefix,
// and its period is `src`'s when that has one field and folds it otherwise.
// Grid rows stride over the jobs.
__global__ void fold_kernel(HostedFoldArgs a, F128Mul mul) {
  const Image image{a.inputs, a.meta, a.levels, a.level_at};
  const F128 r = *a.challenge;
  for (uint32_t j = blockIdx.y; j < a.jobs; j += gridDim.y) {
    const uint32_t* job = a.meta + a.jobs_at + uint64_t(4) * j;
    const uint32_t* src = a.meta + a.level_at + uint64_t(kLevelWords) * job[0];
    const uint32_t* dst = a.meta + a.level_at + uint64_t(kLevelWords) * job[1];
    const uint64_t prefix = job[2], period = job[3];
    for (uint64_t i = global_thread(); i < prefix + period; i += grid_stride()) {
      if (i < prefix) {
        a.levels[dst[1] + i] =
            fold_pair(level_at(image, job[0], 2 * i), level_at(image, job[0], 2 * i + 1), r, mul);
      } else {
        const uint64_t p = i - prefix;
        const F128* base = src[0] == 0 ? a.inputs : a.levels;
        const F128* from = base + src[3];
        a.levels[dst[3] + p] = src[4] == 0 ? from[0] : fold_pair(from[2 * p], from[2 * p + 1], r, mul);
      }
    }
  }
}

__device__ __forceinline__ void run_fold_jobs_block(const F128* inputs, const uint32_t* meta,
                                                    F128* levels, const F128* challenge,
                                                    uint32_t level_offset, uint32_t jobs_at,
                                                    uint32_t jobs, F128Mul mul) {
  const Image image{inputs, meta, levels, level_offset};
  const F128 r = *challenge;
  for (uint32_t j = 0u; j < jobs; ++j) {
    const uint32_t* job = meta + jobs_at + uint64_t(4) * j;
    const uint32_t* src = meta + level_offset + uint64_t(kLevelWords) * job[0];
    const uint32_t* dst = meta + level_offset + uint64_t(kLevelWords) * job[1];
    const uint64_t prefix = job[2], period = job[3];
    for (uint64_t i = threadIdx.x; i < prefix + period; i += blockDim.x) {
      if (i < prefix) {
        levels[dst[1] + i] =
            fold_pair(level_at(image, job[0], 2 * i), level_at(image, job[0], 2 * i + 1), r, mul);
      } else {
        const uint64_t p = i - prefix;
        const F128* base = src[0] == 0 ? inputs : levels;
        const F128* from = base + src[3];
        levels[dst[3] + p] =
            src[4] == 0 ? from[0] : fold_pair(from[2 * p], from[2 * p + 1], r, mul);
      }
    }
  }
}

// Evaluates every term at GF(2^128) points `0..width-1`, caching the first four
// pair columns in shared memory, optionally fuses the single-block fold, reduces
// across the grid, interpolates monomials, and writes the weighted wire message.
template <int W, int MinBlocks>
__global__ void __launch_bounds__(kBlockThreads, MinBlocks)
    round_kernel(HostedRoundArgs a, F128Mul mul) {
  __shared__ F128 smem_lo[kCachedCols][kBlockThreads];
  __shared__ F128 smem_d[kCachedCols][kBlockThreads];

  if (a.fold_jobs != 0u) {
    run_fold_jobs_block(a.inputs, a.meta, a.levels, a.challenge, a.level_at, a.fold_jobs_at,
                        a.fold_jobs, mul);
    __syncthreads();
  }

  const Image image{a.inputs, a.meta, a.levels, a.level_at};
  const uint32_t* views = a.meta + a.view_at;
  const uint32_t cached = a.num_cols < kCachedCols ? a.num_cols : kCachedCols;
  const unsigned tid = threadIdx.x;

  F128 eval[W];
#pragma unroll
  for (int k = 0; k < W; ++k) eval[k] = {0, 0};

  for (uint64_t i = global_thread(); i < a.pairs; i += grid_stride()) {
    for (uint32_t c = 0u; c < cached; ++c) {
      const uint32_t* view = views + kViewWords * c;
      const F128 lo = column_at(image, view, 2 * i, mul);
      const F128 d = (view[0] & 1u) == 0u ? F128{0, 0}
                                          : f128_add(lo, column_at(image, view, 2 * i + 1, mul));
      smem_lo[c][tid] = lo;
      smem_d[c][tid] = d;
    }

    const auto load_col = [&](uint32_t c, F128& lo, F128& d) {
      if (c < kCachedCols) {
        lo = smem_lo[c][tid];
        d = smem_d[c][tid];
      } else {
        const uint32_t* view = views + kViewWords * c;
        lo = column_at(image, view, 2 * i, mul);
        d = (view[0] & 1u) == 0u ? F128{0, 0}
                                 : f128_add(lo, column_at(image, view, 2 * i + 1, mul));
      }
    };

    for (uint32_t t = 0u; t < a.terms; ++t) {
      const uint32_t* term = a.meta + a.terms_at + 4 * t;
      const F128 coeff = a.inputs[term[0]];
      if ((coeff.lo | coeff.hi) == 0ull) continue;
      const uint32_t nf = term[2];
      if (nf == 0u) {
#pragma unroll
        for (int x = 0; x < W; ++x)
          if (x < int(a.width)) eval[x] = f128_add(eval[x], coeff);
        continue;
      }

      if constexpr (W <= 4) {
        F128 p[W];
#pragma unroll
        for (int x = 0; x < W; ++x) p[x] = coeff;
        bool nonzero = true;
        for (uint32_t f = 0u; f < nf; ++f) {
          F128 lo, d;
          load_col(a.meta[term[1] + f], lo, d);
          if ((lo.lo | lo.hi | d.lo | d.hi) == 0ull) {
            nonzero = false;
            break;
          }
          if ((d.lo | d.hi) == 0ull) {
#pragma unroll
            for (int x = 0; x < W; ++x)
              if (x < int(a.width)) p[x] = mul(p[x], lo);
          } else {
            const F128 s1 = bjc::bigint_ports::mul_zk<1>(d);
#pragma unroll
            for (int x = 0; x < W; ++x)
              if (x < int(a.width)) {
                const F128 fx = bjc::bigint_ports::eval_linear_small(lo, d, s1, F128{0, 0},
                                                                     F128{0, 0}, F128{0, 0},
                                                                     unsigned(x));
                p[x] = mul(p[x], fx);
              }
          }
        }
        if (nonzero) {
#pragma unroll
          for (int x = 0; x < W; ++x)
            if (x < int(a.width)) eval[x] = f128_add(eval[x], p[x]);
        }
      } else {
        for (uint32_t xb = 0u; xb < a.width; xb += 4u) {
          F128 p[4] = {coeff, coeff, coeff, coeff};
          bool nonzero = true;
          for (uint32_t f = 0u; f < nf; ++f) {
            F128 lo, d;
            load_col(a.meta[term[1] + f], lo, d);
            if ((lo.lo | lo.hi | d.lo | d.hi) == 0ull) {
              nonzero = false;
              break;
            }
            if ((d.lo | d.hi) == 0ull) {
#pragma unroll
              for (uint32_t q = 0u; q < 4u; ++q)
                if (xb + q < a.width) p[q] = mul(p[q], lo);
            } else {
#pragma unroll
              for (uint32_t q = 0u; q < 4u; ++q) {
                const uint32_t x = xb + q;
                if (x < a.width) {
                  const F128 fx = f128_add(lo, bjc::bigint_ports::mul_small(d, x));
                  p[q] = mul(p[q], fx);
                }
              }
            }
          }
          if (!nonzero) break;
#pragma unroll
          for (uint32_t q = 0u; q < 4u; ++q) {
            const uint32_t x = xb + q;
            if (x < a.width) eval[x] = f128_add(eval[x], p[q]);
          }
        }
      }
    }
  }

  bool is_last;
  if (gridDim.x == 1u) {
    block_reduce<W>(eval);
    is_last = tid == 0u;
  } else {
    is_last = grid_xor<W>(eval, Scratch{a.partials, &g_hosted_round_counter});
  }
  if (is_last) {
    if (a.width > 1u) {
      bjc::bigint_ports::interpolate_small_points(eval, a.width - 1u, mul);
    }
    const F128 coefficient = *a.coefficient;
    for (uint32_t j = 0u; j <= a.degree; ++j) {
      const uint32_t from = j == 0u ? 0u : (j == a.degree ? 1u : j + 1u);
      a.out[j] = from < a.width ? mul(eval[from], coefficient) : F128{0, 0};
    }
  }
}

// Optionally folds the final round's 1-element jobs, then writes endpoint columns at row 0.
__global__ void __launch_bounds__(kBlockThreads, 2)
    endpoint_kernel(HostedEndpointArgs a, F128Mul mul) {
  if (a.fold_jobs != 0u) {
    run_fold_jobs_block(a.inputs, a.meta, a.levels, a.challenge, a.level_at, a.fold_jobs_at,
                        a.fold_jobs, mul);
    __syncthreads();
  }
  const Image image{a.inputs, a.meta, a.levels, a.level_at};
  for (uint32_t i = threadIdx.x; i < a.len; i += blockDim.x) {
    const uint32_t* view = a.meta + a.view_at + kViewWords * a.meta[a.columns_at + i];
    a.out[i] = column_at(image, view, 0, mul);
  }
}

__global__ void __launch_bounds__(64, 2)
    batch_prep_round_kernel(const __grid_constant__ BatchPrepArgs a, F128Mul mul) {
  const uint32_t t = threadIdx.x;
  if (t >= a.count) return;
  const BatchPrepJob& job = a.jobs[t];
  if (job.kind <= 1u) {
    F128 weight = *job.coefficient;
    if (a.previous != nullptr) weight = wire::pad(mul, weight, *a.previous);
    *job.weight = weight;
    if (job.kind == 0u) {
      const F128 idle = mul(weight, F128{job.claim[0], job.claim[1]});
      job.base[0] = idle;
      job.base[1] = idle;
    }
  } else {
    const F128 bound = wire::bind(mul, job.base, job.prev_degree, *a.previous);
    job.base[0] = bound;
    job.base[1] = bound;
  }
}

__global__ void __launch_bounds__(kBlockThreads, 2)
    batch_add_round_kernel(const __grid_constant__ BatchAddArgs a) {
  const uint32_t k = threadIdx.x;
  if (k > a.degree) return;
  F128 acc = a.overwrite != 0u ? F128{0, 0} : a.out[k];
  for (uint32_t m = 0u; m < a.count; ++m) {
    const uint32_t sd = a.source_degrees[m];
    if (k == a.degree) {
      acc = f128_add(acc, a.sources[m][sd]);
    } else if (k < sd) {
      acc = f128_add(acc, a.sources[m][k]);
    }
  }
  a.out[k] = acc;
}

// Each group sums `eq(point, r)` over the records whose bank bits set each of
// its eight indicators, one partial per block and indicator. Grid rows stride
// over the groups; the loop is uniform per block, so every thread reaches each
// group's block reduction.
__global__ void __launch_bounds__(kBlockThreads) indicator_kernel(HostedIndicatorArgs a, F128Mul mul) {
  __shared__ F128 point[kMaxRounds];
#pragma unroll
  for (unsigned k = 0; k < kMaxRounds; ++k)
    if (threadIdx.x == k && k < a.rounds) point[k] = *a.point[k];
  __syncthreads();
  const uint64_t* bank = reinterpret_cast<const uint64_t*>(a.meta + a.bank_at);
  for (uint32_t group = blockIdx.y; group < a.groups; group += gridDim.y) {
    F128 acc[kGroup];
#pragma unroll
    for (unsigned k = 0; k < kGroup; ++k) acc[k] = {0, 0};
    for (uint64_t r = global_thread(); r < a.records; r += grid_stride()) {
      const uint64_t word = bank[r * a.words + group / kGroup];
      const unsigned bits = unsigned(word >> (kGroup * (group % kGroup))) & 0xff;
      if (bits == 0) continue;
      F128 weight{1, 0};
      for (uint32_t k = 0; k < a.rounds; ++k) {
        const F128 x = point[k];
        weight = mul(weight, (r >> k) & 1 ? x : F128{x.lo ^ 1, x.hi});
      }
#pragma unroll
      for (unsigned k = 0; k < kGroup; ++k)
        if ((bits >> k) & 1 && uint64_t(group) * kGroup + k < a.count) acc[k] = f128_add(acc[k], weight);
    }
    block_reduce<kGroup>(acc);
    if (threadIdx.x == 0) {
#pragma unroll
      for (unsigned k = 0; k < kGroup; ++k)
        a.partials[(uint64_t(group) * a.blocks + blockIdx.x) * kGroup + k] = acc[k];
    }
  }
}

// One block: indicator `first + i` sums its group's block partials into `out[i]`.
__global__ void collect_kernel(HostedCollectArgs a) {
  for (uint32_t i = threadIdx.x; i < a.len; i += blockDim.x) {
    const uint64_t c = uint64_t(a.first) + i, group = c / kGroup;
    F128 s{0, 0};
    for (uint32_t b = 0; b < a.blocks; ++b)
      s = f128_add(s, a.partials[(uint64_t(group) * a.blocks + b) * kGroup + c % kGroup]);
    a.out[i] = s;
  }
}

// Checked stride-32 port reply reduction (256 threads/block, paired with
// `cuda/device/hosted_records/compact_ports.cu`). The 16-wide generic path above is unchanged.
constexpr unsigned kPortStride = bjc::compact_ports::kCompactPortStride;
constexpr unsigned kPortLanes = kBlockThreads / kPortStride;

static_assert(kBlockThreads == 256);
static_assert(kPortLanes == 8);

struct HostedPortReplyArgs {
  const F128* partials;
  const F128* interpolation;
  const F128* coefficient;
  F128* out;
  F128* claim_poly;
  const F128* prev_challenge;
  uint32_t blocks, width, degree, prev_width;
  uint32_t skip_sample_one, reserved;
};

static_assert(sizeof(HostedPortReplyArgs) == 72);

// Reduces stride-32 sample partials, optionally reconstructs `p(1) = claim ^ p(0)` from the
// running unscaled member polynomial, interpolates in the polynomial basis, scales by the
// batching coefficient, and writes the scheduled wire order `[c0, c2..cd, c1]`.
__global__ void __launch_bounds__(kBlockThreads, 2)
    port_reply_kernel(HostedPortReplyArgs a, F128Mul mul) {
  __shared__ F128 sums[kPortStride][kPortLanes];
  __shared__ F128 raw[kPortStride];
  __shared__ F128 samples[kPortStride];
  __shared__ F128 claim_shared;
  const unsigned k = threadIdx.x & (kPortStride - 1);
  const unsigned lane = threadIdx.x >> 5;
  const uint32_t eval_width = (a.skip_sample_one != 0u && a.width >= 2u) ? (a.width - 1u) : a.width;
  F128 s{0, 0};
  if (k < eval_width) {
    for (uint32_t b = lane; b < a.blocks; b += kPortLanes)
      s = f128_add(s, a.partials[uint64_t(b) * kPortStride + k]);
  }
  sums[k][lane] = s;
  __syncthreads();
  if (threadIdx.x < kPortStride) {
    F128 total{0, 0};
#pragma unroll
    for (unsigned l = 0; l < kPortLanes; ++l) total = f128_add(total, sums[threadIdx.x][l]);
    raw[threadIdx.x] = total;
  }
  if (a.skip_sample_one != 0u && threadIdx.x == 0u) {
    F128 claim = a.claim_poly[0];
    if (a.prev_challenge != nullptr) {
      const F128 r = *a.prev_challenge;
      claim = a.claim_poly[a.prev_width - 1u];
      for (uint32_t idx = a.prev_width - 1u; idx > 0u; --idx) {
        claim = f128_add(mul(claim, r), a.claim_poly[idx - 1u]);
      }
    }
    claim_shared = claim;
  }
  __syncthreads();
  if (threadIdx.x < kPortStride) {
    if (a.skip_sample_one != 0u && a.width >= 2u) {
      if (threadIdx.x == 0u) {
        samples[0] = raw[0];
      } else if (threadIdx.x == 1u) {
        samples[1] = f128_add(claim_shared, raw[0]);
      } else if (threadIdx.x < a.width) {
        samples[threadIdx.x] = raw[threadIdx.x - 1u];
      } else {
        samples[threadIdx.x] = {0, 0};
      }
    } else {
      samples[threadIdx.x] = raw[threadIdx.x];
    }
  }
  __syncthreads();
  const F128 coefficient = *a.coefficient;
  for (uint32_t j = threadIdx.x; j <= a.degree; j += blockDim.x) {
    const uint32_t from = j == 0 ? 0 : (j == a.degree ? 1 : j + 1);
    F128 unscaled{0, 0};
    if (from < a.width) {
      for (uint32_t i = 0; i < a.width; ++i)
        unscaled = f128_add(unscaled, mul(samples[i], a.interpolation[i * kPortStride + from]));
    }
    if (a.skip_sample_one != 0u) {
      a.claim_poly[from] = unscaled;
    }
    a.out[j] = (from < a.width) ? mul(unscaled, coefficient) : F128{0, 0};
  }
}

}  // namespace hosted
}  // namespace bjg

using namespace bjg;
using namespace bjg::hosted;

extern "C" int bjg_hosted_records_fold(const HostedFoldArgs* a, void* stream) {
  const dim3 grid(grid_for(a->widest), grid_rows(a->jobs));
  fold_kernel<<<grid, kBlockThreads, 0, cudaStream_t(stream)>>>(*a, multiplier());
  return cudaGetLastError();
}

extern "C" int bjg_hosted_records_round(const HostedRoundArgs* a, void* stream) {
  if (a == nullptr || a->width == 0u || a->width > kMaxWidth || a->blocks == 0u ||
      a->out == nullptr || a->coefficient == nullptr ||
      (a->fold_jobs != 0u && (a->blocks != 1u || a->challenge == nullptr))) {
    return cudaErrorInvalidValue;
  }
  const cudaStream_t s = cudaStream_t(stream);
  if (a->width <= 4) {
    round_kernel<4, 2><<<a->blocks, kBlockThreads, 0, s>>>(*a, multiplier());
  } else if (a->width <= 8) {
    round_kernel<8, 2><<<a->blocks, kBlockThreads, 0, s>>>(*a, multiplier());
  } else {
    round_kernel<16, 1><<<a->blocks, kBlockThreads, 0, s>>>(*a, multiplier());
  }
  return cudaGetLastError();
}

extern "C" int bjg_hosted_records_endpoint(const HostedEndpointArgs* a, void* stream) {
  if (a == nullptr || (a->fold_jobs != 0u && a->challenge == nullptr)) {
    return cudaErrorInvalidValue;
  }
  endpoint_kernel<<<1, kBlockThreads, 0, cudaStream_t(stream)>>>(*a, multiplier());
  return cudaGetLastError();
}

extern "C" int bjg_batch_prep_round(const BatchPrepArgs* a, void* stream) {
  if (a == nullptr || a->count > kBatchMaxJobs) return cudaErrorInvalidValue;
  if (a->count == 0u) return cudaSuccess;
  batch_prep_round_kernel<<<1, 64, 0, cudaStream_t(stream)>>>(*a, multiplier());
  return cudaGetLastError();
}

extern "C" int bjg_batch_add_round(const BatchAddArgs* a, void* stream) {
  if (a == nullptr || a->count > kBatchMaxJobs || a->degree >= kBlockThreads || a->out == nullptr) {
    return cudaErrorInvalidValue;
  }
  if (a->count == 0u) return cudaSuccess;
  batch_add_round_kernel<<<1, kBlockThreads, 0, cudaStream_t(stream)>>>(*a);
  return cudaGetLastError();
}

extern "C" int bjg_hosted_records_indicators(const HostedIndicatorArgs* a, void* stream) {
  const dim3 grid(a->blocks, grid_rows(a->groups));
  indicator_kernel<<<grid, kBlockThreads, 0, cudaStream_t(stream)>>>(*a, multiplier());
  return cudaGetLastError();
}

extern "C" int bjg_hosted_records_collect(const HostedCollectArgs* a, void* stream) {
  collect_kernel<<<1, kBlockThreads, 0, cudaStream_t(stream)>>>(*a);
  return cudaGetLastError();
}

extern "C" int bjg_hosted_ports_reply(const HostedPortReplyArgs* a, void* stream) {
  if (a == nullptr || a->width == 0 || a->width > kPortStride || a->degree >= kPortStride ||
      a->width > a->degree + 1 || a->blocks == 0 || a->partials == nullptr ||
      a->interpolation == nullptr || a->coefficient == nullptr || a->out == nullptr ||
      a->skip_sample_one > 1u ||
      (a->skip_sample_one != 0u &&
       (a->claim_poly == nullptr ||
        (a->prev_challenge != nullptr && (a->prev_width == 0u || a->prev_width > kPortStride))))) {
    return cudaErrorInvalidValue;
  }
  port_reply_kernel<<<1, kBlockThreads, 0, cudaStream_t(stream)>>>(*a, multiplier());
  return cudaGetLastError();
}
