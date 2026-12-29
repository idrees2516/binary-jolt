// Universal batched equality-table builder for the Phase P2 batch engine.
// Builds split suffix tables (for Gruen sumchecks) and split point tables
// (with optional RAM protected-range weight `pw = gamma * mask(a_ram)`) in
// one kernel launch, with zero compile-time unit-constant `clmad`.
#include "common.cuh"

namespace bje {

struct EqJob {
  // Contiguous device coordinate array when `indirect == 0`, or the schedule
  // `data` buffer indexed by `draw_slots[i]` when `indirect == 1`.
  const F128* coords;
  F128* out;
  const F128* ranges;
  const F128* gamma;
  F128* pw_out;
  // `mode`: 0 = single split point table (`lo_bits`, `bits - lo_bits`);
  //         1 = concatenated suffix windows for rounds `0..bits` (window `k` covers `coords[k+1..bits]`).
  uint32_t bits;
  uint32_t lo_bits;
  uint32_t mode;
  uint32_t indirect;
  uint32_t range_count;
  uint32_t reserved;
  uint32_t draw_slots[kMaxPointBits];
};
static_assert(sizeof(EqJob) == 192);

__device__ __forceinline__ F128 load_coord(const EqJob& job, uint32_t idx) {
  const uint32_t pos = job.indirect ? job.draw_slots[idx] : idx;
  return load_nc(job.coords + pos);
}

// Computes `eq(coords[first..first+count], x)` for `count > 0` without multiplying by `{1, 0}`.
__device__ __forceinline__ F128 eval_eq_range(const F128* coords, uint32_t first, uint32_t count,
                                              uint64_t x) {
  F128 acc = eq_bit(coords[first], unsigned(x & 1u));
  for (uint32_t k = 1u; k < count; ++k) {
    acc = f128_mul(acc, eq_bit(coords[first + k], unsigned((x >> k) & 1u)));
  }
  return acc;
}

__global__ void __launch_bounds__(kBlockThreads, 4) bje_eq_build_kernel(EqJob job) {
  __shared__ F128 s_coords[kMaxPointBits];
  if (threadIdx.x < job.bits) s_coords[threadIdx.x] = load_coord(job, threadIdx.x);
  __syncthreads();

  const uint64_t gtid = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x;
  const uint64_t stride = uint64_t(gridDim.x) * blockDim.x;

  if (job.mode == 0u) {
    const uint64_t lo_len = uint64_t(1) << job.lo_bits;
    const uint32_t hi_bits = job.bits - job.lo_bits;
    const uint64_t total = lo_len + (uint64_t(1) << hi_bits);
    for (uint64_t idx = gtid; idx < total; idx += stride) {
      const bool hi = idx >= lo_len;
      const uint64_t x = hi ? (idx - lo_len) : idx;
      const uint32_t cnt = hi ? hi_bits : job.lo_bits;
      job.out[idx] = cnt ? eval_eq_range(s_coords, hi ? job.lo_bits : 0u, cnt, x) : F128{1, 0};
    }
    if (job.pw_out != nullptr && gtid == 0u) {
      F128 mask = {0, 0};
      for (uint32_t k = 0; k < job.range_count; ++k) {
        const F128 r = load_nc(job.ranges + k);
        mask = f128_add(mask, f128_add(less_than_point(s_coords, job.bits, r.hi),
                                       less_than_point(s_coords, job.bits, r.lo)));
      }
      if (job.range_count == 0u || (mask.lo | mask.hi) == 0ull) {
        *job.pw_out = {0, 0};
      } else if (mask.lo == 1ull && mask.hi == 0ull) {
        *job.pw_out = *job.gamma;
      } else {
        *job.pw_out = f128_mul(*job.gamma, mask);
      }
    }
    return;
  }

  uint64_t offset = 0;
  for (uint32_t r = 0; r < job.bits; ++r) {
    const uint32_t rem = job.bits - r - 1u;
    const uint32_t lb = rem / 2u;
    const uint32_t hb = rem - lb;
    const uint64_t lo_len = uint64_t(1) << lb;
    const uint64_t hi_len = uint64_t(1) << hb;
    const uint64_t win_len = lo_len + hi_len;
    for (uint64_t idx = gtid; idx < win_len; idx += stride) {
      const bool hi = idx >= lo_len;
      const uint64_t x = hi ? (idx - lo_len) : idx;
      const uint32_t cnt = hi ? hb : lb;
      job.out[offset + idx] =
          cnt ? eval_eq_range(s_coords, r + 1u + (hi ? lb : 0u), cnt, x) : F128{1, 0};
    }
    offset += win_len;
  }
}

}  // namespace bje

extern "C" int bje_eq_build(const bje::EqJob* job, void* stream) {
  if (!job || job->bits > bje::kMaxPointBits || !job->out) return int(cudaErrorInvalidValue);
  if (job->mode == 0u && job->lo_bits > job->bits) return int(cudaErrorInvalidValue);
  if (job->pw_out != nullptr && job->bits == 0u) return int(cudaErrorInvalidValue);
  uint64_t work = 1;
  if (job->mode == 0u) {
    work = (uint64_t(1) << job->lo_bits) + (uint64_t(1) << (job->bits - job->lo_bits));
  } else if (job->bits > 0u) {
    const uint32_t rem = job->bits - 1u;
    const uint32_t lb = rem / 2u;
    work = (uint64_t(1) << lb) + (uint64_t(1) << (rem - lb));
  }
  uint64_t blocks = (work + bje::kBlockThreads - 1u) / bje::kBlockThreads;
  if (blocks == 0u) blocks = 1u;
  if (blocks > bje::kMaxBlocks) blocks = bje::kMaxBlocks;
  bje::bje_eq_build_kernel<<<unsigned(blocks), bje::kBlockThreads, 0, cudaStream_t(stream)>>>(*job);
  return int(cudaGetLastError());
}
