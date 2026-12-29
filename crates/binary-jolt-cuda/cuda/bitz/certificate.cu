#include "scheduled_certificate.cuh"
#include "../device/launch.cuh"

using namespace bjc_certificate;

namespace {

__device__ __forceinline__ void reduce_and_reply(const ScheduledCertificate& a,
                                                 const F128 (&sum)[COEFFICIENTS], uint64_t zero) {
  bjg::F128 acc[COEFFICIENTS];
#pragma unroll
  for (unsigned k = 0; k < COEFFICIENTS; ++k) acc[k] = {sum[k].lo, sum[k].hi};
  bool is_last;
  if (gridDim.x == 1u) {
    bjg::block_reduce<COEFFICIENTS>(acc);
    is_last = threadIdx.x == 0u;
  } else {
    is_last = bjg::grid_xor<COEFFICIENTS>(acc, bjg::scratch_at(a.scratch, a.scratch_partials));
  }
  if (is_last) {
    for (unsigned k = 0; k <= a.degree; ++k) {
      scheduled_reply(a, k, F128{acc[k].lo, acc[k].hi}, zero);
    }
  }
}

__global__ void __launch_bounds__(bjg::kBlockThreads, 1)
    scheduled_round0_kernel(ScheduledCertificate a, uint64_t zero) {
  F128 sum[COEFFICIENTS]{};
  const uint64_t pairs = a.expression.n[0] / 2;
  for (uint64_t pair = bjg::global_thread(); pair < pairs; pair += bjg::grid_stride()) {
    scheduled_round0_pair(a, pair, sum);
  }
  reduce_and_reply(a, sum, zero);
}

__global__ void __launch_bounds__(bjg::kBlockThreads, 1)
    scheduled_round1_cached_kernel(ScheduledCertificate a, uint64_t zero) {
  F128 sum[COEFFICIENTS]{};
  const uint64_t pairs = a.expression.n[0] / 2;
  const uint64_t weight_off = weight_plan_offset(a.projection);
  const F128 ch = *a.challenge;
  for (uint64_t pair = bjg::global_thread(); pair < pairs; pair += bjg::grid_stride()) {
    scheduled_round1_cached_pair(a, pair, weight_off, ch, zero, sum);
  }
  reduce_and_reply(a, sum, zero);
}

__global__ void __launch_bounds__(bjg::kBlockThreads, 1)
    scheduled_round_bank_kernel(ScheduledCertificate a, uint64_t zero) {
  F128 sum[COEFFICIENTS]{};
  const uint64_t pairs = a.expression.n[0] / 2;
  const F128 ch = *a.challenge;
  for (uint64_t pair = bjg::global_thread(); pair < pairs; pair += bjg::grid_stride()) {
    scheduled_round_bank_pair(a, pair, ch, zero, sum);
  }
  reduce_and_reply(a, sum, zero);
}

__global__ void scheduled_outputs_kernel(ScheduledCertificate a, uint64_t zero) {
  scheduled_outputs(a, zero);
}

}  // namespace

extern "C" int bjg_record_check(const ScheduledCertificate* args, ScheduledOp op,
                                cudaStream_t stream) {
  if (args == nullptr || args->expression.columns < 3u) return int(cudaErrorInvalidValue);
  const bool need_cache_aux = args->expression.columns > 6u;
  if (op == ScheduledOp::Round) {
    if (args->scratch == nullptr || args->scratch_partials < COEFFICIENTS ||
        args->target == nullptr) {
      return int(cudaErrorInvalidValue);
    }
    const uint64_t pairs = args->expression.n[0] / 2;
    uint32_t blocks = bjg::reduction_grid(pairs, args->scratch_partials, COEFFICIENTS);
    if (args->blocks < blocks && args->blocks != 0u) blocks = args->blocks;
    if (args->challenge == nullptr) {
      if (need_cache_aux && args->cache_aux == nullptr) return int(cudaErrorInvalidValue);
      scheduled_round0_kernel<<<blocks, bjg::kBlockThreads, 0, stream>>>(*args, 0ull);
    } else if (args->source == nullptr) {
      if (need_cache_aux && args->cache_aux == nullptr) return int(cudaErrorInvalidValue);
      scheduled_round1_cached_kernel<<<blocks, bjg::kBlockThreads, 0, stream>>>(*args, 0ull);
    } else {
      scheduled_round_bank_kernel<<<blocks, bjg::kBlockThreads, 0, stream>>>(*args, 0ull);
    }
  } else {
    if (args->expression.n[0] != 1u && args->source == nullptr &&
        (args->target == nullptr || (need_cache_aux && args->cache_aux == nullptr))) {
      return int(cudaErrorInvalidValue);
    }
    scheduled_outputs_kernel<<<1, 1, 0, stream>>>(*args, 0ull);
  }
  return int(cudaGetLastError());
}
