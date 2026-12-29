// CUDA device kernels for resident Xbigint bridge, committed indicators, and Bytecode sumcheck.

#include "launch.cuh"
#include "bigint/ports.cuh"

namespace bjg {
namespace bigint_ports {

using ArgsPrefix = bjc::bigint_ports::BigintPrefixArgs;
using ArgsRam = bjc::bigint_ports::BigintRamClaimsArgs;
using ArgsCommittedInd = bjc::bigint_ports::BigintCommittedIndicatorArgs;
using ArgsProjInd = bjc::bigint_ports::BigintProjectIndicatorArgs;
using ArgsRound = bjc::bigint_ports::BigintSumcheckRoundArgs;
using ArgsOutputs = bjc::bigint_ports::BigintSumcheckOutputsArgs;

__device__ __forceinline__ F128 to_aligned(bjc::F128 v) { return F128{v.lo, v.hi}; }
__device__ __forceinline__ bjc::F128 to_wire(F128 v) { return bjc::F128{v.lo, v.hi}; }

static_assert(sizeof(unsigned long long) == sizeof(uint64_t), "64-bit atomicXor limb");
static_assert(bjg::kBlockThreads >= bjc::bigint_ports::kPrefixBitSumsLen,
              "prefix_bit_sums block must cover all output word bits");

__device__ __forceinline__ void atomic_xor_f128(bjc::F128* dst, bjc::F128 v) {
  if (v.lo != 0ull) {
    atomicXor(reinterpret_cast<unsigned long long*>(&dst->lo),
              static_cast<unsigned long long>(v.lo));
  }
  if (v.hi != 0ull) {
    atomicXor(reinterpret_cast<unsigned long long*>(&dst->hi),
              static_cast<unsigned long long>(v.hi));
  }
}

__device__ __forceinline__ bool device_faulted(uint32_t* fault) {
  return fault != nullptr && atomicAdd(fault, 0u) != 0u;
}

__device__ __forceinline__ void device_latch(uint32_t* fault) {
  if (fault != nullptr) atomicOr(fault, 1u);
}

__global__ void prefix_sums_kernel(ArgsPrefix a, uint64_t zero) {
  __shared__ bjc::F128 eq_bit[64];
  __shared__ unsigned init_bad;
  __shared__ unsigned loop_bad;
  if (threadIdx.x == 0) {
    init_bad = 0u;
    loop_bad = 0u;
    if (device_faulted(a.fault)) {
      init_bad = 1u;
    } else if (!bjc::bigint_ports::common_dims_valid(a.ports, a.words, a.record_bits, a.log_t,
                                                     a.address_bits, a.live) ||
               a.writer >= a.ports || !a.r_bit ||
               (a.live != 0 && (!a.headers || !a.old_words || !a.deltas || !a.prefix))) {
      device_latch(a.fault);
      init_bad = 1u;
    } else {
      bjc::bigint_ports::build_bit_eq(a.r_bit, eq_bit, zero);
    }
  }
  __syncthreads();
  if (init_bad != 0u) {
    if (threadIdx.x == 0) {
      a.out[0] = {0, 0};
      a.out[1] = {0, 0};
    }
    return;
  }

  bjc::F128 c_mem{0, 0};
  bjc::F128 c_delta{0, 0};
  bool bad = false;
  for (uint32_t g = threadIdx.x; g < a.live && !bad; g += blockDim.x) {
    bjc::bigint_ports::prefix_record_contribution(a, eq_bit, g, &c_mem, &c_delta, &bad, zero);
  }
  if (bad) atomicOr(&loop_bad, 1u);
  __syncthreads();
  if (loop_bad != 0u) {
    if (threadIdx.x == 0) {
      device_latch(a.fault);
      a.out[0] = {0, 0};
      a.out[1] = {0, 0};
    }
    return;
  }

  F128 acc[2] = {to_aligned(c_mem), to_aligned(c_delta)};
  block_reduce<2>(acc);
  if (threadIdx.x == 0) {
    a.out[0] = to_wire(acc[0]);
    a.out[1] = to_wire(acc[1]);
  }
}

__global__ void ram_claims_kernel(ArgsRam a, uint64_t zero) {
  __shared__ bjc::F128 eq_bit[64];
  __shared__ unsigned init_bad;
  __shared__ unsigned loop_bad;
  if (threadIdx.x == 0) {
    init_bad = 0u;
    loop_bad = 0u;
    if (device_faulted(a.fault)) {
      init_bad = 1u;
    } else if (!bjc::bigint_ports::common_dims_valid(a.ports, a.words, a.record_bits, a.log_t,
                                                     a.address_bits, a.live) ||
               a.writer >= a.ports || !a.r_bit || !a.a_ram || !a.r_4 || !a.r_5 ||
               (a.live != 0 && (!a.headers || !a.deltas || !a.prefix))) {
      device_latch(a.fault);
      init_bad = 1u;
    } else {
      bjc::bigint_ports::build_bit_eq(a.r_bit, eq_bit, zero);
    }
  }
  __syncthreads();
  if (init_bad != 0u) {
    if (threadIdx.x == 0) {
      for (int i = 0; i < 4; ++i) a.out[i] = {0, 0};
    }
    return;
  }

  bjc::F128 ra_unfolded{0, 0};
  bjc::F128 wa_r5{0, 0};
  bjc::F128 wa_r4{0, 0};
  bjc::F128 c_delta{0, 0};
  bool bad = false;
  for (uint32_t g = threadIdx.x; g < a.live && !bad; g += blockDim.x) {
    bjc::bigint_ports::ram_claims_record_contribution(a, eq_bit, g, &ra_unfolded, &wa_r5, &wa_r4,
                                                      &c_delta, &bad, zero);
  }
  if (bad) atomicOr(&loop_bad, 1u);
  __syncthreads();
  if (loop_bad != 0u) {
    if (threadIdx.x == 0) {
      device_latch(a.fault);
      for (int i = 0; i < 4; ++i) a.out[i] = {0, 0};
    }
    return;
  }

  F128 acc[4] = {to_aligned(ra_unfolded), to_aligned(wa_r5), to_aligned(wa_r4), to_aligned(c_delta)};
  block_reduce<4>(acc);
  if (threadIdx.x == 0) {
    for (int i = 0; i < 4; ++i) a.out[i] = to_wire(acc[i]);
  }
}

__global__ void committed_indicators_kernel(ArgsCommittedInd a, uint64_t zero) {
  const uint32_t col = blockIdx.x;
  if (col >= a.indicator_count) return;
  bjc::F128 sum{0, 0};
  bool bad = false;
  bool points_ok = a.record_bits <= bjc::bigint_ports::kMaxRecordBits;
  for (uint32_t b = 0; b < a.record_bits && points_ok; ++b) {
    if (a.point[b] == nullptr) points_ok = false;
  }
  if (a.records != 0 && a.committed_words != nullptr && a.blocks != nullptr && a.block_count != 0 &&
      points_ok) {
    for (uint32_t r = threadIdx.x; r < a.records && !bad; r += blockDim.x) {
      if (bjc::bigint_ports::read_committed_indicator(a.committed_words, a.committed_rows, a.blocks,
                                                      a.block_count, r, col, &bad)) {
        const bjc::F128 w =
            a.record_bits == 0
                ? bjc::F128{1, 0}
                : bjc::bigint_ports::eq_eval_indirect(a.point, a.record_bits, r, zero);
        sum = bjc::f128_add(sum, w);
      }
    }
  }
  F128 acc[1] = {to_aligned(sum)};
  block_reduce<1>(acc);
  if (threadIdx.x == 0) a.out[col] = to_wire(acc[0]);
}

__global__ void project_indicator_kernel(ArgsProjInd a, uint64_t zero) {
  const uint32_t col = blockIdx.y;
  if (col >= a.read_len + 3u) return;
  const uint32_t* meta = a.read_cols;
  const uint32_t lo_bits = meta[0];
  if (lo_bits > 15u) return;
  const uint32_t eq_lo_len = 1u << lo_bits;
  const uint32_t lo_mask = eq_lo_len - 1u;
  const uint32_t live = a.reserved;
  const bjc::F128* f128_base = a.read_weights;
  bjc::F128* dst = a.dest + uint64_t(col) * a.records;
  if (col == 0u) {
    const bjc::F128* eq_hi = f128_base + eq_lo_len;
    for (uint64_t r = global_thread(); r < a.records; r += grid_stride()) {
      dst[r] = bjc::f128_mul(f128_base[r & lo_mask], eq_hi[r >> lo_bits], zero);
    }
  } else if (col <= a.read_len) {
    const uint32_t idx = col - 1u;
    const uint32_t off = meta[3u + 2u * idx];
    const uint32_t len = meta[4u + 2u * idx];
    const bjc::F128 c0 = f128_base[meta[1] + idx];
    const uint32_t* ids = meta + 3u + 2u * a.read_len + off;
    const bjc::F128* ws = f128_base + meta[2] + off;
    for (uint64_t r = global_thread(); r < a.records; r += grid_stride()) {
      bool bad = false;
      bjc::F128 acc = c0;
      for (uint32_t k = 0; k < len && !bad; ++k) {
        if (bjc::bigint_ports::read_committed_indicator(a.committed_words, a.committed_rows,
                                                        a.blocks, a.block_count,
                                                        static_cast<uint32_t>(r), ids[k], &bad)) {
          acc = bjc::f128_add(acc, ws[k]);
        }
      }
      dst[r] = bad ? bjc::F128{0, 0} : acc;
    }
  } else if (col == a.read_len + 1u) {
    for (uint64_t r = global_thread(); r < a.records; r += grid_stride()) {
      dst[r] = (r < live) ? bjc::F128{1, 0} : bjc::F128{0, 0};
    }
  } else {
    const bjc::F128* w_lo = f128_base + eq_lo_len + (a.records >> lo_bits);
    const bjc::F128* w_hi = w_lo + eq_lo_len;
    for (uint64_t r = global_thread(); r < a.records; r += grid_stride()) {
      dst[r] = (r < live)
                   ? bjc::f128_add(a.constant,
                                   bjc::f128_mul(w_lo[r & lo_mask], w_hi[r >> lo_bits], zero))
                   : bjc::F128{0, 0};
    }
  }
}

constexpr uint32_t kMaxSumcheckRoundBlocks = 512;
constexpr uint32_t kCachedBankCols = 4;

template <int N>
__device__ __forceinline__ bool reduce_grid_fast(F128 (&v)[N], Scratch scratch) {
  if constexpr (N <= 4) {
    if (gridDim.x == 1u) {
      block_reduce<N>(v);
      return threadIdx.x == 0u;
    }
    return grid_xor<N>(v, scratch);
  }
  if (gridDim.x == 1u) {
    for (int base = 0; base < N; base += 4) {
      F128 t[4];
#pragma unroll
      for (int k = 0; k < 4; ++k) t[k] = (base + k < N) ? v[base + k] : F128{0, 0};
      block_reduce<4>(t);
      if (threadIdx.x == 0u) {
#pragma unroll
        for (int k = 0; k < 4; ++k)
          if (base + k < N) v[base + k] = t[k];
      }
    }
    return threadIdx.x == 0u;
  }
  __shared__ bool last;
  for (int base = 0; base < N; base += 4) {
    F128 t[4];
#pragma unroll
    for (int k = 0; k < 4; ++k) t[k] = (base + k < N) ? v[base + k] : F128{0, 0};
    block_reduce<4>(t);
    if (threadIdx.x == 0u) {
#pragma unroll
      for (int k = 0; k < 4; ++k)
        if (base + k < N) scratch.partials[blockIdx.x * N + base + k] = t[k];
    }
  }
  __syncthreads();
  if (threadIdx.x == 0u) {
    cuda::atomic_ref<unsigned, cuda::thread_scope_device> counter(*scratch.counter);
    last = counter.fetch_add(1u, cuda::memory_order_acq_rel) == gridDim.x - 1u;
  }
  __syncthreads();
  if (!last) return false;
  for (int base = 0; base < N; base += 4) {
    F128 s[4] = {{0, 0}, {0, 0}, {0, 0}, {0, 0}};
    for (unsigned b = threadIdx.x; b < gridDim.x; b += blockDim.x) {
#pragma unroll
      for (int k = 0; k < 4; ++k) {
        if (base + k < N) {
          ulonglong2 p = __ldcg(
              reinterpret_cast<const ulonglong2*>(&scratch.partials[b * N + base + k]));
          s[k] = f128_add(s[k], F128{p.x, p.y});
        }
      }
    }
    block_reduce<4>(s);
    if (threadIdx.x == 0u) {
#pragma unroll
      for (int k = 0; k < 4; ++k)
        if (base + k < N) v[base + k] = s[k];
    }
  }
  if (threadIdx.x == 0u) {
    cuda::atomic_ref<unsigned, cuda::thread_scope_device> counter(*scratch.counter);
    counter.store(0u, cuda::memory_order_relaxed);
    return true;
  }
  return false;
}

template <uint32_t MaxDeg, int MinBlocks>
__global__ void __launch_bounds__(kBlockThreads, MinBlocks)
    sumcheck_round_kernel(ArgsRound a, uint64_t zero) {
  __shared__ F128 smem_v0[kCachedBankCols][kBlockThreads];
  __shared__ F128 smem_sl[kCachedBankCols][kBlockThreads];

  const unsigned tid = threadIdx.x;
  const bool do_bind = a.challenge != nullptr;
  const bjc::F128 ch = do_bind ? *a.challenge : bjc::F128{0, 0};
  const bjc::F128* active_bank = do_bind ? a.dst : a.src;
  const uint32_t active_stride = do_bind ? a.dst_stride : a.src_stride;

  constexpr int kTotal = int(MaxDeg + 1u + 4u);
  F128 acc[kTotal];
#pragma unroll
  for (int p = 0; p < kTotal; ++p) acc[p] = {0, 0};

  for (uint64_t j = global_thread(); j < a.pairs; j += grid_stride()) {
    bjc::F128 eq_v0{0, 0}, eq_sl{0, 0};

    if (do_bind) {
      for (uint32_t c = 0u; c < a.num_cols; ++c) {
        const bjc::F128* s = a.src + uint64_t(c) * a.src_stride + 4ull * j;
        const bjc::F128 s0 = s[0], s1 = s[1], s2 = s[2], s3 = s[3];
        const bjc::F128 v0 = bjc::f128_add(s0, bjc::f128_mul(bjc::f128_add(s0, s1), ch, zero));
        const bjc::F128 v1 = bjc::f128_add(s2, bjc::f128_mul(bjc::f128_add(s2, s3), ch, zero));
        bjc::F128* d = a.dst + uint64_t(c) * a.dst_stride + 2ull * j;
        d[0] = v0;
        d[1] = v1;
        const bjc::F128 sl = bjc::f128_add(v0, v1);
        if (c == 0u) {
          eq_v0 = v0;
          eq_sl = sl;
        } else if (c <= kCachedBankCols) {
          smem_v0[c - 1u][tid] = to_aligned(v0);
          smem_sl[c - 1u][tid] = to_aligned(sl);
        }
      }
    } else {
      const auto cache_col = [&](uint32_t c, bjc::F128& v0, bjc::F128& sl) {
        const bjc::F128* s = a.src + uint64_t(c) * a.src_stride + 2ull * j;
        v0 = s[0];
        sl = bjc::f128_add(v0, s[1]);
      };
      if (a.num_cols > 0u) cache_col(0u, eq_v0, eq_sl);
      const uint32_t lim = a.num_cols - 1u < kCachedBankCols ? a.num_cols - 1u : kCachedBankCols;
      for (uint32_t c = 1u; c <= lim; ++c) {
        bjc::F128 v0, sl;
        cache_col(c, v0, sl);
        smem_v0[c - 1u][tid] = to_aligned(v0);
        smem_sl[c - 1u][tid] = to_aligned(sl);
      }
    }

    const auto load_col = [&](uint32_t c, bjc::F128& v0, bjc::F128& sl) {
      if (c == 0u) {
        v0 = eq_v0;
        sl = eq_sl;
      } else if (c <= kCachedBankCols) {
        v0 = to_wire(smem_v0[c - 1u][tid]);
        sl = to_wire(smem_sl[c - 1u][tid]);
      } else {
        const bjc::F128* s = active_bank + uint64_t(c) * active_stride + 2ull * j;
        v0 = s[0];
        sl = bjc::f128_add(v0, s[1]);
      }
    };

    bjc::F128 q0{0, 0}, q1{0, 0}, q2{0, 0};
    bool has_cert = false;

    for (uint32_t t = 0u; t < a.num_terms; ++t) {
      const bjc::bigint_ports::BigintProductTerm& term = a.terms[t];
      if (term.num_factors > bjc::bigint_ports::kMaxSumcheckFactors) continue;
      if (term.num_factors >= 1u && term.num_factors <= 3u && term.factors[0] == 0u) {
        has_cert = true;
        if (term.num_factors == 1u) {
          q0 = bjc::f128_add(q0, term.coeff);
          q1 = bjc::f128_add(q1, term.coeff);
          q2 = bjc::f128_add(q2, term.coeff);
        } else if (term.num_factors == 2u) {
          bjc::F128 a0, asl;
          load_col(term.factors[1], a0, asl);
          q0 = bjc::f128_add(q0, bjc::f128_mul(term.coeff, a0, zero));
          q1 = bjc::f128_add(q1, bjc::f128_mul(term.coeff, bjc::f128_add(a0, asl), zero));
          q2 = bjc::f128_add(
              q2, bjc::f128_mul(term.coeff, bjc::f128_add(a0, bjc::bigint_ports::mul_zk<1>(asl)),
                                zero));
        } else {
          bjc::F128 a0, asl, b0, bsl;
          load_col(term.factors[1], a0, asl);
          load_col(term.factors[2], b0, bsl);
          q0 = bjc::f128_add(q0, bjc::f128_mul(term.coeff, bjc::f128_mul(a0, b0, zero), zero));
          q1 = bjc::f128_add(
              q1, bjc::f128_mul(
                      term.coeff,
                      bjc::f128_mul(bjc::f128_add(a0, asl), bjc::f128_add(b0, bsl), zero), zero));
          q2 = bjc::f128_add(
              q2,
              bjc::f128_mul(
                  term.coeff,
                  bjc::f128_mul(bjc::f128_add(a0, bjc::bigint_ports::mul_zk<1>(asl)),
                                bjc::f128_add(b0, bjc::bigint_ports::mul_zk<1>(bsl)), zero),
                  zero));
        }
        continue;
      }

      if (term.num_factors == 0u) {
#pragma unroll
        for (uint32_t x = 0u; x <= MaxDeg; ++x) {
          if (x <= a.degree) acc[x] = f128_add(acc[x], to_aligned(term.coeff));
        }
        continue;
      }

      bjc::F128 f0_v0, f0_sl;
      load_col(term.factors[0], f0_v0, f0_sl);
      if ((f0_v0.lo | f0_v0.hi | f0_sl.lo | f0_sl.hi) == 0ull) continue;

      for (uint32_t xb = 0u; xb <= a.degree; xb += 4u) {
        bjc::F128 p[4];
#pragma unroll
        for (uint32_t q = 0u; q < 4u; ++q) {
          const uint32_t x = xb + q;
          p[q] = x <= a.degree
                     ? bjc::f128_mul(
                           term.coeff,
                           bjc::f128_add(f0_v0, bjc::bigint_ports::mul_small(f0_sl, x)), zero)
                     : bjc::F128{0, 0};
        }
        for (uint32_t k = 1u; k < term.num_factors; ++k) {
          bjc::F128 v0, sl;
          load_col(term.factors[k], v0, sl);
#pragma unroll
          for (uint32_t q = 0u; q < 4u; ++q) {
            const uint32_t x = xb + q;
            if (x <= a.degree) {
              const bjc::F128 fx = bjc::f128_add(v0, bjc::bigint_ports::mul_small(sl, x));
              p[q] = bjc::f128_mul(p[q], fx, zero);
            }
          }
        }
#pragma unroll
        for (uint32_t q = 0u; q < 4u; ++q) {
          const uint32_t x = xb + q;
          if (x <= a.degree) acc[x] = f128_add(acc[x], to_aligned(p[q]));
        }
      }
    }

    if (has_cert) {
      // q(X) has degree <= 2, so in characteristic 2 q(3) = q(0) ^ q(1) ^ q(2).
      const bjc::F128 q3 = bjc::f128_add(bjc::f128_add(q0, q1), q2);
      acc[MaxDeg + 1u] = f128_add(acc[MaxDeg + 1u], to_aligned(bjc::f128_mul(eq_v0, q0, zero)));
      acc[MaxDeg + 2u] = f128_add(
          acc[MaxDeg + 2u], to_aligned(bjc::f128_mul(bjc::f128_add(eq_v0, eq_sl), q1, zero)));
      const bjc::F128 eq2 = bjc::f128_add(eq_v0, bjc::bigint_ports::mul_zk<1>(eq_sl));
      acc[MaxDeg + 3u] = f128_add(acc[MaxDeg + 3u], to_aligned(bjc::f128_mul(eq2, q2, zero)));
      acc[MaxDeg + 4u] = f128_add(
          acc[MaxDeg + 4u], to_aligned(bjc::f128_mul(bjc::f128_add(eq2, eq_sl), q3, zero)));
    }
  }

  if (reduce_grid_fast<kTotal>(acc, scratch_at(a.scratch, a.scratch_partials))) {
    const F128Mul mul{zero};
    bjc::bigint_ports::interpolate_small_points(acc, a.degree, mul);
    bjc::bigint_ports::interpolate_small_points(acc + MaxDeg + 1u, 3u, mul);
    const uint32_t cert_deg = a.degree < 3u ? a.degree : 3u;
    for (uint32_t p = 0u; p <= cert_deg; ++p) {
      acc[p] = f128_add(acc[p], acc[MaxDeg + 1u + p]);
    }
    const F128 alpha = to_aligned(*a.coefficient);
    for (uint32_t j = 0u; j <= a.degree; ++j) {
      const uint32_t from = j == 0u ? 0u : (j == a.degree ? 1u : j + 1u);
      a.out[j] = to_wire(mul(acc[from], alpha));
    }
  }
}

__global__ void __launch_bounds__(kBlockThreads, 2)
    sumcheck_outputs_kernel(ArgsOutputs a, uint64_t zero) {
  const bjc::F128* bank = a.src;
  if (a.challenge != nullptr) {
    const bjc::F128 ch = *a.challenge;
    for (uint32_t c = threadIdx.x; c < a.num_cols; c += blockDim.x) {
      const bjc::F128 v0 = a.src[2ull * c];
      const bjc::F128 v1 = a.src[2ull * c + 1ull];
      a.dst[c] = bjc::f128_add(v0, bjc::f128_mul(bjc::f128_add(v0, v1), ch, zero));
    }
    __syncthreads();
    bank = a.dst;
  }
  for (uint32_t i = threadIdx.x; i < a.count; i += blockDim.x) {
    a.out[i] = bjc::bigint_ports::sumcheck_output_from_bank(a.certificate, a.certificate_len, bank,
                                                            a.count, i, zero);
  }
}

__global__ void payload_copy_kernel(bjc::bigint_ports::BigintPayloadCopyArgs a) {
  for (uint64_t idx = global_thread(); idx < a.len; idx += grid_stride()) {
    a.dst[idx] = a.src[idx];
  }
}

using ArgsPrefixBitSums = bjc::bigint_ports::BigintPrefixBitSumsArgs;

__global__ void prefix_bit_sums_kernel(const __grid_constant__ ArgsPrefixBitSums a) {
  const uint32_t job_idx = blockIdx.y;
  if (job_idx >= a.job_count) return;
  const bjc::bigint_ports::BigintPrefixBitSumsJob job = a.jobs[job_idx];
  const bool is_delta = (job.word_offset & bjc::bigint_ports::kPrefixBitSumsDeltaFlag) != 0u;
  const uint32_t offset = job.word_offset & ~bjc::bigint_ports::kPrefixBitSumsDeltaFlag;
  const uint64_t* words = is_delta ? a.delta_words : a.old_words;
  const uint32_t stride = is_delta ? a.delta_stride : a.old_stride;

  __shared__ unsigned long long smem_lo[bjc::bigint_ports::kPrefixBitSumsLen];
  __shared__ unsigned long long smem_hi[bjc::bigint_ports::kPrefixBitSumsLen];
  __shared__ bjc::F128 warp_w[bjg::kWarps][32];
  __shared__ unsigned block_bad;

  if (threadIdx.x == 0) {
    block_bad = 0u;
    if (device_faulted(a.fault)) {
      block_bad = 1u;
    } else if (a.live != 0u && (!words || !a.record_weights || offset >= stride)) {
      device_latch(a.fault);
      block_bad = 1u;
    }
  }
  if (threadIdx.x < bjc::bigint_ports::kPrefixBitSumsLen) {
    smem_lo[threadIdx.x] = 0ull;
    smem_hi[threadIdx.x] = 0ull;
  }
  __syncthreads();
  if (block_bad != 0u) return;

  const unsigned lane = threadIdx.x & 31u;
  const unsigned warp = threadIdx.x >> 5;
  bjc::F128 acc_lo{0, 0};
  bjc::F128 acc_hi{0, 0};
  const uint64_t step = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t g_base = uint64_t(blockIdx.x) * blockDim.x + uint64_t(warp) * 32ull;
       g_base < a.live; g_base += step) {
    const uint64_t g = g_base + lane;
    uint64_t word = 0ull;
    bjc::F128 w{0, 0};
    if (g < a.live) {
      w = a.record_weights[g];
      if ((w.lo | w.hi) != 0ull) word = words[g * stride + offset];
    }
    const uint32_t active = __ballot_sync(0xffffffffu, word != 0ull);
    if (active == 0u) continue;
    warp_w[warp][lane] = w;
    __syncwarp();
    const uint32_t wlo = uint32_t(word);
    const uint32_t whi = uint32_t(word >> 32);
    if (!__any_sync(0xffffffffu, whi != 0u)) {
      for (uint32_t m = active; m != 0u; m &= m - 1u) {
        const unsigned j = unsigned(__ffs(m) - 1);
        const uint32_t b0 = __shfl_sync(0xffffffffu, wlo, j);
        if ((b0 >> lane) & 1u) acc_lo = bjc::f128_add(acc_lo, warp_w[warp][j]);
      }
    } else {
      for (uint32_t m = active; m != 0u; m &= m - 1u) {
        const unsigned j = unsigned(__ffs(m) - 1);
        const uint32_t b0 = __shfl_sync(0xffffffffu, wlo, j);
        const uint32_t b1 = __shfl_sync(0xffffffffu, whi, j);
        const bjc::F128 wj = warp_w[warp][j];
        if ((b0 >> lane) & 1u) acc_lo = bjc::f128_add(acc_lo, wj);
        if ((b1 >> lane) & 1u) acc_hi = bjc::f128_add(acc_hi, wj);
      }
    }
    __syncwarp();
  }
  if (acc_lo.lo != 0ull) atomicXor(&smem_lo[lane], static_cast<unsigned long long>(acc_lo.lo));
  if (acc_lo.hi != 0ull) atomicXor(&smem_hi[lane], static_cast<unsigned long long>(acc_lo.hi));
  if (acc_hi.lo != 0ull) atomicXor(&smem_lo[lane + 32u], static_cast<unsigned long long>(acc_hi.lo));
  if (acc_hi.hi != 0ull) atomicXor(&smem_hi[lane + 32u], static_cast<unsigned long long>(acc_hi.hi));
  __syncthreads();
  if (threadIdx.x < bjc::bigint_ports::kPrefixBitSumsLen) {
    const bjc::F128 sum{static_cast<uint64_t>(smem_lo[threadIdx.x]),
                        static_cast<uint64_t>(smem_hi[threadIdx.x])};
    bjc::F128* dst = a.out + job.out_offset;
    if (gridDim.x == 1u) {
      dst[threadIdx.x] = sum;
    } else {
      atomic_xor_f128(&dst[threadIdx.x], sum);
    }
  }
}

}  // namespace bigint_ports
}  // namespace bjg

extern "C" int bjg_bigint_prefix_sums(const bjc::bigint_ports::BigintPrefixArgs* args,
                                      void* stream) {
  if (!args || !args->out) return int(cudaErrorInvalidValue);
  bjg::bigint_ports::prefix_sums_kernel<<<1, bjg::kBlockThreads, 0,
                                          static_cast<cudaStream_t>(stream)>>>(*args, 0ull);
  return int(cudaGetLastError());
}

extern "C" int bjg_bigint_ram_claims(const bjc::bigint_ports::BigintRamClaimsArgs* args,
                                     void* stream) {
  if (!args || !args->out) return int(cudaErrorInvalidValue);
  bjg::bigint_ports::ram_claims_kernel<<<1, bjg::kBlockThreads, 0,
                                         static_cast<cudaStream_t>(stream)>>>(*args, 0ull);
  return int(cudaGetLastError());
}

extern "C" int bjg_bigint_committed_indicators(
    const bjc::bigint_ports::BigintCommittedIndicatorArgs* args, void* stream) {
  if (!args || !args->out) return int(cudaErrorInvalidValue);
  if (args->indicator_count == 0) return int(cudaSuccess);
  bjg::bigint_ports::committed_indicators_kernel<<<args->indicator_count, bjg::kBlockThreads, 0,
                                                   static_cast<cudaStream_t>(stream)>>>(*args,
                                                                                        0ull);
  return int(cudaGetLastError());
}

extern "C" int bjg_bigint_project_indicator(
    const bjc::bigint_ports::BigintProjectIndicatorArgs* args, void* stream) {
  if (!args || !args->dest || !args->read_cols || !args->read_weights) {
    return int(cudaErrorInvalidValue);
  }
  if (args->records == 0) return int(cudaSuccess);
  const uint32_t num_cols = args->read_len + 3u;
  if (num_cols < 3u || num_cols > 65535u) return int(cudaErrorInvalidValue);
  const dim3 grid(bjg::grid_for(args->records), num_cols, 1u);
  bjg::bigint_ports::project_indicator_kernel<<<grid, bjg::kBlockThreads, 0,
                                                static_cast<cudaStream_t>(stream)>>>(*args, 0ull);
  return int(cudaGetLastError());
}

template <uint32_t MaxDeg, int MinBlocks>
int launch_sumcheck_round(const bjc::bigint_ports::BigintSumcheckRoundArgs* args,
                          cudaStream_t stream) {
  const uint32_t slots = MaxDeg + 5u;
  if (args->scratch_partials < slots) return int(cudaErrorInvalidValue);
  uint32_t blocks = bjg::reduction_grid(args->pairs, args->scratch_partials, slots);
  if (blocks > bjg::bigint_ports::kMaxSumcheckRoundBlocks) {
    blocks = bjg::bigint_ports::kMaxSumcheckRoundBlocks;
  }
  bjg::bigint_ports::sumcheck_round_kernel<MaxDeg, MinBlocks>
      <<<blocks, bjg::kBlockThreads, 0, stream>>>(*args, 0ull);
  return int(cudaGetLastError());
}

extern "C" int bjg_bigint_sumcheck_round(const bjc::bigint_ports::BigintSumcheckRoundArgs* args,
                                         void* stream) {
  if (!args || !args->src || !args->coefficient || !args->out || !args->scratch) {
    return int(cudaErrorInvalidValue);
  }
  if (args->challenge != nullptr && !args->dst) return int(cudaErrorInvalidValue);
  if (args->degree == 0 || args->degree > bjc::bigint_ports::kMaxSumcheckDegree ||
      args->num_cols == 0u) {
    return int(cudaErrorInvalidValue);
  }
  if (args->num_terms != 0u && !args->terms) return int(cudaErrorInvalidValue);
  const cudaStream_t s = static_cast<cudaStream_t>(stream);
  if (args->pairs == 0u || (args->num_terms == 0u && args->challenge == nullptr)) {
    return int(cudaMemsetAsync(args->out, 0, size_t(args->degree + 1u) * sizeof(bjc::F128), s));
  }
  if (args->degree <= 8u) return launch_sumcheck_round<8u, 2>(args, s);
  if (args->degree <= 16u) return launch_sumcheck_round<16u, 1>(args, s);
  return launch_sumcheck_round<bjc::bigint_ports::kMaxSumcheckDegree, 1>(args, s);
}

extern "C" int bjg_bigint_sumcheck_outputs(const bjc::bigint_ports::BigintSumcheckOutputsArgs* args,
                                           void* stream) {
  if (!args || !args->src || !args->out || !args->certificate) return int(cudaErrorInvalidValue);
  if (args->challenge != nullptr && !args->dst) return int(cudaErrorInvalidValue);
  if (args->count == 0) return int(cudaSuccess);
  bjg::bigint_ports::sumcheck_outputs_kernel<<<1, bjg::kBlockThreads, 0,
                                               static_cast<cudaStream_t>(stream)>>>(*args, 0ull);
  return int(cudaGetLastError());
}

extern "C" int bjg_bigint_scatter_payload(const bjc::bigint_ports::BigintPayloadCopyArgs* args,
                                          void* stream) {
  if (!args || !args->src || !args->dst) return int(cudaErrorInvalidValue);
  if (args->len == 0) return int(cudaSuccess);
  bjg::bigint_ports::payload_copy_kernel<<<bjg::grid_for(args->len), bjg::kBlockThreads, 0,
                                           static_cast<cudaStream_t>(stream)>>>(*args);
  return int(cudaGetLastError());
}

extern "C" int bjg_bigint_prefix_bit_sums(const bjc::bigint_ports::BigintPrefixBitSumsArgs* args,
                                          void* stream) {
  if (!args || !args->out) return int(cudaErrorInvalidValue);
  if (args->job_count > bjc::bigint_ports::kPrefixBitSumsMaxBatch) {
    return int(cudaErrorInvalidValue);
  }
  if (args->job_count == 0u || args->live == 0u) return int(cudaSuccess);
  const cudaStream_t s = static_cast<cudaStream_t>(stream);
  uint32_t blocks = bjg::grid_for(args->live);
  if (blocks > bjc::bigint_ports::kPrefixBitSumsMaxBlocks) {
    blocks = bjc::bigint_ports::kPrefixBitSumsMaxBlocks;
  }
  const dim3 grid(blocks, args->job_count, 1u);
  bjg::bigint_ports::prefix_bit_sums_kernel<<<grid, bjg::kBlockThreads, 0, s>>>(*args);
  return int(cudaGetLastError());
}
