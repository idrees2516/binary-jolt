// Unified RAM address path: fused compaction + 2-pass MSD radix sort (bits 2..=30;
// occupied and non-occupied, with native raw-history validation), phase
// weight/delta materialization in unused cycle banks, 1/2/3/4-bit packed parallel-store
// zero-atomic scans, and decoupled protected-store settlement. Included in `cuda/device/ram.cu`.
#pragma once

namespace bjg::ram_address {

using grouped_ram::AddressStage;
using grouped_ram::COMPACT_ROW;
using grouped_ram::RamArgs;
using grouped_ram::RawHistory;
using grouped_ram::TAGGED_ROW;

struct AddressArgs {
  AddressStage stage;
  F128* buf_w0;
  F128* buf_w1;
  F128* buf_inc;
  uint64_t cap_w0;
  uint64_t cap_w1;
  uint64_t cap_inc;
};

static_assert(sizeof(AddressArgs) == 1848 + 6 * 8);

enum : uint32_t {
  kFlagWeightsMat = 1u << 0,
  kFlagIncMat = 1u << 1,
  kFlagProtTable = 1u << 2,
};

__host__ __device__ __forceinline__ bool is_occupied(const RamArgs& a) {
  return a.ports.cycles != 0 || a.ports.read_count != 0;
}
__device__ __forceinline__ F128* f16(const RamArgs& a, int slot) {
  return reinterpret_cast<F128*>(a.p[slot]);
}
__device__ __forceinline__ uint64_t* u64(const RamArgs& a, int slot) {
  return reinterpret_cast<uint64_t*>(a.p[slot]);
}
__device__ __forceinline__ uint32_t* meta_ptr(const RamArgs& a) {
  return reinterpret_cast<uint32_t*>(a.p[3]);
}
__device__ __forceinline__ uint64_t live_entries(const RamArgs& a) {
  return uint64_t(meta_ptr(a)[0]);
}
__device__ __forceinline__ uint64_t live_blocks(const RamArgs& a) {
  return u64(a, 5)[1ull << (a.x[24] - a.x[0] - a.x[1])];
}
__device__ __forceinline__ uint64_t* records_mut(const RamArgs& a) {
  const uint32_t bits = a.x[24], phase = a.x[0], phase_end = phase + a.x[1];
  if (phase_end == bits) return u64(a, 0);
  if (bits <= 20 || phase >= 10) return u64(a, 2);
  return u64(a, 1);
}
__device__ __forceinline__ uint64_t rec_ref(uint64_t r) { return r & (TAGGED_ROW - 1); }
__device__ __forceinline__ uint64_t rec_addr(const RamArgs& a, uint64_t r) {
  return (r >> 32) & ((1ull << a.x[24]) - 1);
}
__device__ __forceinline__ bool rec_store(uint64_t r) { return (r >> 63) != 0; }
__device__ __forceinline__ uint64_t make_rec(const RamArgs& a, uint64_t c, uint64_t address,
                                             bool stored, bool tagged) {
  return c | (tagged ? TAGGED_ROW : 0) | ((address & ((1ull << a.x[24]) - 1)) << 32) |
         (uint64_t(stored) << 63);
}

__device__ __forceinline__ bool history_failed(const RawHistory& raw) {
  return raw.status && *reinterpret_cast<const uint64_t*>(raw.status);
}
__device__ __forceinline__ void reject(const RamArgs& a, const RawHistory& raw) {
  auto* fault = reinterpret_cast<unsigned long long*>(raw.status);
  if (atomicCAS(fault, 0ull, 1ull + a.x[21]) == 0) fault[1] = 4;
}

__device__ __forceinline__ uint64_t native_old_at(const RawHistory& raw, uint64_t c) {
  return reinterpret_cast<const uint64_t*>(raw.native_old)[c];
}
__device__ __forceinline__ uint64_t native_delta_at(const RawHistory& raw, uint64_t c) {
  return reinterpret_cast<const uint64_t*>(raw.native_inc)[c];
}
__device__ __forceinline__ uint64_t native_old_for(const RamArgs& a, const RawHistory& raw,
                                                   uint64_t r) {
  const uint64_t ref = rec_ref(r);
  if (!rec_store(r) && (r & TAGGED_ROW)) {
    const auto* reps = reinterpret_cast<const uint16_t*>(a.p[24]);
    return native_old_at(raw, (ref / 2048) * 4096 + reps[ref]);
  }
  return native_old_at(raw, ref);
}

__device__ __forceinline__ uint64_t load_native_rec(const RamArgs& a, const RawHistory& raw,
                                                    uint64_t c) {
  const uint64_t word = u64(a, 23)[c];
  if ((word & ~(1ull << 63)) >> a.x[24]) reject(a, raw);
  return make_rec(a, c, word, (word >> 63) != 0, false);
}

__device__ __forceinline__ F128 eq16(const RamArgs& a, int slot, uint32_t low, uint64_t index,
                                     const F128Mul& mul) {
  const F128* table = f16(a, slot);
  return mul(table[index & ((1ull << low) - 1)], table[(1ull << low) + (index >> low)]);
}
__device__ __forceinline__ F128 lower16(const RamArgs& a, uint64_t address, const F128Mul& mul) {
  return eq16(a, 10, a.x[6], address & ((1ull << a.x[0]) - 1), mul);
}
__device__ __forceinline__ F128 global16(const RamArgs& a, uint64_t address, const F128Mul& mul) {
  return eq16(a, 12, a.x[8], address & ((1ull << a.x[2]) - 1), mul);
}
__device__ __forceinline__ F128 delta16(const RamArgs& a, uint64_t r) {
  const bool port = is_occupied(a) && ((r & TAGGED_ROW) != 0);
  const F128* deltas = port ? reinterpret_cast<const F128*>(a.ports.deltas) : f16(a, 8);
  return deltas[rec_ref(r)];
}

__device__ __forceinline__ void atomic_xor_u64(uint64_t* out, uint64_t value) {
  if (value) atomicXor(reinterpret_cast<unsigned long long*>(out),
                       static_cast<unsigned long long>(value));
}
__device__ __forceinline__ void xor_f128(F128* out, F128 value) {
  atomic_xor_u64(&out->lo, value.lo);
  atomic_xor_u64(&out->hi, value.hi);
}

__device__ __forceinline__ unsigned above_mask(unsigned lane) {
  return ~((1u << lane) | ((1u << lane) - 1u));
}

__device__ __forceinline__ F128 lane_f128(F128 v, unsigned lane) {
  return {uint64_t(__shfl_sync(0xffffffffu, unsigned(v.lo), lane)) |
              (uint64_t(__shfl_sync(0xffffffffu, unsigned(v.lo >> 32), lane)) << 32),
          uint64_t(__shfl_sync(0xffffffffu, unsigned(v.hi), lane)) |
              (uint64_t(__shfl_sync(0xffffffffu, unsigned(v.hi >> 32), lane)) << 32)};
}
__device__ __forceinline__ uint64_t lane_u64(uint64_t v, unsigned src) {
  return uint64_t(__shfl_sync(0xffffffffu, unsigned(v), src)) |
         (uint64_t(__shfl_sync(0xffffffffu, unsigned(v >> 32), src)) << 32);
}
__device__ __forceinline__ F128 peer_f128(F128 w, unsigned peers) {
  const uint64_t lo = uint64_t(__reduce_xor_sync(peers, unsigned(w.lo))) |
                      (uint64_t(__reduce_xor_sync(peers, unsigned(w.lo >> 32))) << 32);
  const uint64_t hi = uint64_t(__reduce_xor_sync(peers, unsigned(w.hi))) |
                      (uint64_t(__reduce_xor_sync(peers, unsigned(w.hi >> 32))) << 32);
  return {lo, hi};
}

__device__ __forceinline__ F128 warp_suffix_16(F128 weight, bool active, unsigned store_lanes,
                                               unsigned peers, unsigned above) {
  constexpr unsigned full = 0xffffffffu;
  const unsigned lane = threadIdx.x & 31;
  F128 suffix = weight;
  const unsigned count = __reduce_max_sync(full, __popc(peers));
  if (count > 1) {
    if (!store_lanes) {
      if (active && (peers & (peers - 1))) suffix = peer_f128(weight, peers);
    } else {
      unsigned next_lane = (peers & above) ? unsigned(__ffs(peers & above)) - 1u : lane;
      unsigned has_next = (peers & above) != 0;
      for (unsigned offset = 1; offset < count; offset <<= 1) {
        const F128 tail = lane_f128(suffix, next_lane);
        const unsigned next_next = __shfl_sync(full, next_lane, next_lane);
        const unsigned next_present = __shfl_sync(full, has_next, next_lane);
        if (has_next) suffix = add(suffix, tail);
        next_lane = next_next;
        has_next &= next_present;
      }
    }
  }
  return suffix;
}

__device__ uint32_t block_exclusive_u32(uint32_t value, uint32_t& total) {
  __shared__ uint32_t warp_totals[kWarps];
  const unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
  uint32_t inclusive = value;
#pragma unroll
  for (unsigned offset = 1; offset < 32; offset <<= 1) {
    const uint32_t below = __shfl_up_sync(0xffffffffu, inclusive, offset);
    if (lane >= offset) inclusive += below;
  }
  if (lane == 31) warp_totals[warp] = inclusive;
  __syncthreads();
  uint32_t before = 0;
  total = 0;
#pragma unroll
  for (unsigned w = 0; w < kWarps; ++w) {
    if (w < warp) before += warp_totals[w];
    total += warp_totals[w];
  }
  __syncthreads();
  return before + inclusive - value;
}

__device__ __forceinline__ F128 load_base_w(const AddressArgs& ext, uint64_t i) {
  return i < ext.cap_w0 ? ext.buf_w0[i] : ext.buf_w1[i - ext.cap_w0];
}
__device__ __forceinline__ void store_base_w(const AddressArgs& ext, uint64_t i, F128 v) {
  if (i < ext.cap_w0) ext.buf_w0[i] = v;
  else ext.buf_w1[i - ext.cap_w0] = v;
}

__device__ __forceinline__ F128 row_cycle_w(const RamArgs& a, uint64_t rec, const F128Mul& mul) {
  const uint64_t c = rec_ref(rec);
  const bool stored = rec_store(rec);
  if (is_occupied(a)) {
    if (rec & TAGGED_ROW)
      return stored ? F128{0, 0} : reinterpret_cast<const F128*>(a.ports.reads)[c];
    return (!stored && (rec & COMPACT_ROW)) ? f16(a, 17)[c] : eq16(a, 9, a.x[5], c, mul);
  }
  return (!stored && (rec & TAGGED_ROW)) ? f16(a, 17)[c] : eq16(a, 9, a.x[5], c, mul);
}

__device__ __forceinline__ F128 load_row_weight(const AddressArgs& ext, const RamArgs& a,
                                                uint64_t row_idx, uint64_t rec, uint64_t addr,
                                                bool w_mat, unsigned r_shift, unsigned bit,
                                                F128 beq, const F128Mul& mul) {
  if (w_mat) {
    const F128 bw = load_base_w(ext, row_idx);
    return bit ? mul(bw, beq) : bw;
  }
  const F128 cw = row_cycle_w(a, rec, mul);
  return r_shift ? mul(cw, global16(a, addr, mul)) : cw;
}

__device__ __forceinline__ F128 load_row_delta(const AddressArgs& ext, const RamArgs& a,
                                               uint64_t rec, uint64_t addr, bool i_mat,
                                               unsigned r_shift, unsigned bit, F128 beq,
                                               const F128Mul& mul) {
  if (i_mat) {
    const F128 bi = ext.buf_inc[rec_ref(rec)];
    return bit ? mul(bi, beq) : bi;
  }
  const F128 inc = delta16(a, rec);
  return r_shift ? mul(inc, global16(a, addr, mul)) : inc;
}

__device__ __forceinline__ F128 bind_cells_16(const F128* cells, const F128* b, unsigned binds,
                                              const F128Mul& mul, bool lift_raw,
                                              const F128* weights) {
  auto cell = [&](unsigned i) -> F128 {
    const F128 c = cells[i];
    return lift_raw ? (c.lo ? lift(weights, c.lo) : F128{0, 0}) : c;
  };
  F128 v = cell(0);
  if (binds == 0) return v;
  v = bind(mul, v, cell(1), b[0]);
  if (binds == 1) return v;
  v = bind(mul, v, bind(mul, cell(2), cell(3), b[0]), b[1]);
  if (binds == 2) return v;
  const F128 hi0 = bind(mul, cell(4), cell(5), b[0]);
  const F128 hi1 = bind(mul, cell(6), cell(7), b[0]);
  return bind(mul, v, bind(mul, hi0, hi1, b[1]), b[2]);
}

__device__ __forceinline__ F128 protected_mask_16(const RamArgs& a, uint64_t key) {
  const F128* controls = f16(a, 10) + a.x[19];
  F128 sum = {0, 0};
  for (unsigned b = 0; b < a.x[20]; ++b) {
    const uint64_t high = controls[1 + 2 * b].lo;
    if (key < high) sum = add(sum, controls[0]);
    else if (key == high) sum = add(sum, controls[2 + 2 * b]);
  }
  return sum;
}

__device__ void protected_port_writes_16(const RamArgs& a, const F128Mul& mul, F128 (&pw)[4]) {
  if (!a.ports.q || !a.x[20]) return;
  const auto* occurrences = reinterpret_cast<const uint32_t*>(a.ports.occurrences);
  const auto* writers = reinterpret_cast<const uint32_t*>(a.ports.writers);
  const auto* deltas = reinterpret_cast<const F128*>(a.ports.deltas);
  const auto* q = reinterpret_cast<const F128*>(a.ports.q);
  const unsigned bound = a.x[2];
  const F128 q_low = add(F128{1, 0}, q[bound]);
  const uint32_t suffix_lo = (a.x[24] - bound - 1) / 2;
  for (uint64_t w = global_thread(); w < a.ports.writer_count; w += grid_stride()) {
    const uint64_t occurrence = 2ull * writers[w];
    const uint32_t cycle = occurrences[occurrence], address = occurrences[occurrence + 1];
    const F128 q_suffix = eq16(a, 10, suffix_lo, address >> (bound + 1), mul);
    const F128 weight = mul(eq16(a, 9, a.x[5], cycle, mul), global16(a, address, mul));
    const F128 scale = mul(deltas[w], mul(weight, q_suffix));
    const uint32_t suffix = address >> bound, base = suffix & ~1u;
    const F128 mask_low = protected_mask_16(a, base);
    const F128 mask_diff = add(mask_low, protected_mask_16(a, base + 1));
    const F128 coeffs[3] = {mul(q_low, mask_low), add(mask_low, mul(q_low, mask_diff)), mask_diff};
#pragma unroll
    for (unsigned i = 0; i < 3; ++i) {
      const F128 term = mul(scale, coeffs[i]);
      if (!(suffix & 1)) pw[i] = add(pw[i], term);
      pw[1 + i] = add(pw[1 + i], term);
    }
  }
}

template <unsigned Slots, unsigned Stride>
__device__ __forceinline__ void finish_scan_moments(const RamArgs& a, const F128Mul& mul,
                                                    const F128* all_sums, F128* out) {
  const unsigned tid = threadIdx.x;
  for (unsigned s = tid; s < Slots; s += blockDim.x) {
    F128 total = {0, 0};
#pragma unroll
    for (unsigned w = 0; w < kWarps; ++w) total = add(total, all_sums[w * Stride + s]);
    out[s] = total;
  }
  F128 pw[4] = {};
  protected_port_writes_16(a, mul, pw);
  block_reduce<4>(pw);
  if (tid == 0) {
#pragma unroll
    for (unsigned i = 0; i < 4; ++i) out[Slots + i] = pw[i];
  }
}

__device__ __forceinline__ unsigned slot2(unsigned own, unsigned d) {
  if (d == 0) return own == 3u ? 8u : own;
  if (d == 1) return own < 2u ? 3u : 4u;
  if (d == 2) return (own & 1u) ? 6u : 5u;
  return 7u;
}
__device__ __forceinline__ unsigned slot3(unsigned own, unsigned d) {
  const unsigned t0 = (d & 1u) ? 2u : (own & 1u);
  const unsigned t1 = (d & 2u) ? 2u : ((own >> 1) & 1u);
  const unsigned t2 = (d & 4u) ? 2u : ((own >> 2) & 1u);
  return t0 + 3u * t1 + 9u * t2;
}
__device__ __forceinline__ unsigned slot4(unsigned own, unsigned d) {
  const unsigned t0 = (d & 1u) ? 2u : (own & 1u);
  const unsigned t1 = (d & 2u) ? 2u : ((own >> 1) & 1u);
  const unsigned t2 = (d & 4u) ? 2u : ((own >> 2) & 1u);
  const unsigned t3 = (d & 8u) ? 2u : ((own >> 3) & 1u);
  return t0 + 3u * t1 + 9u * t2 + 27u * t3;
}

__device__ __forceinline__ void build_bit_eq(const RamAddressControlArgs& controls,
                                             const RamArgs& a, const F128Mul& mul, F128* bit_eq) {
  const unsigned bit = a.x[2] - a.x[0];
  if (bit == 0) return;
  __shared__ F128 s_ch[10];
  if (threadIdx.x < bit) s_ch[threadIdx.x] = *controls.draws[a.x[0] + threadIdx.x];
  __syncthreads();
  const unsigned count = 1u << bit;
  for (unsigned j = threadIdx.x; j < count; j += blockDim.x) {
    F128 v{1, 0};
    for (unsigned m = 0; m < bit; ++m) {
      const F128 r = s_ch[m];
      v = mul(v, ((j >> m) & 1u) ? r : add(F128{1, 0}, r));
    }
    bit_eq[j] = v;
  }
  __syncthreads();
}

__device__ __forceinline__ F128 later_warps_16(uint64_t owners, unsigned warp,
                                               const F128* weights) {
  if (warp >= 7u) return {0, 0};
  F128 sum = {0, 0};
  owners &= ~((256ull << (8 * warp)) - 1);
  while (owners) {
    const unsigned shift = 56 - (__clzll(owners) & ~7u);
    sum = add(sum, weights[owners >> shift]);
    owners &= (1ull << shift) - 1;
  }
  return sum;
}

__device__ __forceinline__ uint64_t find_port_cycle_u32(const uint32_t* directory, uint64_t cycle,
                                                        uint64_t lo, uint64_t hi) {
  while (lo < hi) {
    const uint64_t mid = lo + ((hi - lo) >> 1);
    if (directory[4 * mid] < cycle) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

__device__ __forceinline__ void emit_port_range(const RamArgs& a, const RawHistory& raw,
                                                const uint32_t* directory,
                                                const uint32_t* occurrences,
                                                const uint32_t* writers, uint64_t* stage_buf,
                                                uint64_t stage_base, uint64_t range_start,
                                                uint64_t range_end, uint64_t& g_cur, uint64_t g_end,
                                                unsigned& count, unsigned lane) {
  uint64_t j = range_start;
  while (g_cur < g_end) {
    const uint32_t* grp = directory + 4ull * g_cur;
    const uint32_t cyc = grp[0];
    if (cyc >= range_end) break;
    for (uint64_t c = j + lane; c < cyc; c += 32)
      stage_buf[stage_base + count + (c - j)] = load_native_rec(a, raw, c);
    count += unsigned(cyc - j);
    const uint32_t r0 = grp[1], r1 = grp[5];
    for (uint64_t r = uint64_t(r0) + lane; r < r1; r += 32)
      stage_buf[stage_base + count + (r - r0)] =
          make_rec(a, r, occurrences[2ull * r + 1], false, true);
    count += (r1 - r0);
    if (lane == 0) stage_buf[stage_base + count] = load_native_rec(a, raw, cyc);
    count += 1;
    const uint32_t w0 = grp[2], w1 = grp[6];
    for (uint64_t w = uint64_t(w0) + lane; w < w1; w += 32)
      stage_buf[stage_base + count + (w - w0)] =
          make_rec(a, w, occurrences[2ull * writers[w] + 1], true, true);
    count += (w1 - w0);
    j = uint64_t(cyc) + 1;
    g_cur += 1;
  }
  for (uint64_t c = j + lane; c < range_end; c += 32)
    stage_buf[stage_base + count + (c - j)] = load_native_rec(a, raw, c);
  count += unsigned(range_end - j);
}

// Pass 1 layout inside Checkpoints (u32):
//   [0 .. cycle_chunks + 1): chunk_counts / chunk_offsets
//   [cycle_chunks + 1 .. 2*cycle_chunks + 1): chunk_stores
//   [2*(cycle_chunks + 1) .. + top_buckets * cycle_chunks): hist[k * cycle_chunks + c]
//   [.. + top_buckets + 1): bucket_bases[0 ..= top_buckets]
__global__ void msd_entries_stage(const __grid_constant__ RamArgs a,
                                  const __grid_constant__ RawHistory raw, F128Mul mul,
                                  uint32_t top_shift, uint32_t top_buckets) {
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  uint32_t* ckpt_u32 = reinterpret_cast<uint32_t*>(a.p[6]);
  uint32_t* counts_out = ckpt_u32;
  uint32_t* stores_out = ckpt_u32 + (cycle_chunks + 1);
  uint32_t* hist_out = ckpt_u32 + 2 * (cycle_chunks + 1);
  extern __shared__ uint32_t sh_hist[];
  constexpr unsigned full = 0xffffffffu;
  const unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
  const unsigned below = (1u << lane) - 1;
  uint32_t* w_hist = top_buckets > 1 ? sh_hist + warp * top_buckets : nullptr;
  const bool occ = is_occupied(a);
  const bool do_compact = !occ || (a.x[22] != 0);
  const uint64_t compact_flag = occ ? COMPACT_ROW : TAGGED_ROW;
  const uint32_t* directory = reinterpret_cast<const uint32_t*>(a.ports.cycles);
  const auto* occurrences = reinterpret_cast<const uint32_t*>(a.ports.occurrences);
  const auto* writers = reinterpret_cast<const uint32_t*>(a.ports.writers);
  F128* weights = f16(a, 17);
  auto* reps = reinterpret_cast<uint16_t*>(a.p[24]);
  uint64_t* stage_buf = u64(a, 1);
  const uint64_t first_warp = uint64_t(blockIdx.x) * kWarps + warp;
  const uint64_t warps = uint64_t(gridDim.x) * kWarps;
  const uint32_t bucket_mask = top_buckets - 1u;

  for (uint64_t chunk = first_warp; chunk < cycle_chunks; chunk += warps) {
    const uint64_t first = chunk * 4096;
    const uint64_t chunk_end = first + 4096 < a.n[0] ? first + 4096 : a.n[0];
    uint64_t g_start = 0, g_end = 0, stage_base = first;
    if (occ) {
      const unsigned gs =
          lane == 0 ? unsigned(find_port_cycle_u32(directory, first, 0, a.ports.occupied_cycles))
                    : 0;
      g_start = __shfl_sync(full, gs, 0);
      const unsigned ge =
          lane == 0
              ? unsigned(find_port_cycle_u32(directory, chunk_end, g_start, a.ports.occupied_cycles))
              : 0;
      g_end = __shfl_sync(full, ge, 0);
      stage_base = first + uint64_t(directory[4ull * g_start + 1]) +
                   uint64_t(directory[4ull * g_start + 2]);
    }
    unsigned count = 0;
    uint64_t g_cur = g_start;

    if (!do_compact) {
      emit_port_range(a, raw, directory, occurrences, writers, stage_buf, stage_base, first,
                      chunk_end, g_cur, g_end, count, lane);
    } else {
      const uint64_t weight_base = first >> 1;
      unsigned weight_count = 0, open_slot = 0, open_len = 0;
      bool open = false;
      uint64_t open_first_c = 0, open_old = 0;
      F128 open_weight = {0, 0};

      auto close_open = [&]() {
        if (!open) return;
        if (open_len == 1) {
          if (lane == 0)
            stage_buf[stage_base + open_slot] = make_rec(a, open_first_c, 0, false, false);
        } else {
          if (lane == 0) {
            weights[weight_base + weight_count] = open_weight;
            if (raw.native_old) reps[weight_base + weight_count] = uint16_t(open_first_c - first);
            stage_buf[stage_base + open_slot] =
                make_rec(a, weight_base + weight_count, 0, false, false) | compact_flag;
          }
          weight_count += 1;
        }
        open = false;
        open_len = 0;
        open_weight = {0, 0};
      };

      for (uint64_t at = first; at < chunk_end; at += 32) {
        const uint64_t step_end = at + 32 < chunk_end ? at + 32 : chunk_end;
        if (occ && g_cur < g_end && directory[4ull * g_cur] < step_end) {
          close_open();
          emit_port_range(a, raw, directory, occurrences, writers, stage_buf, stage_base, at,
                          step_end, g_cur, g_end, count, lane);
          continue;
        }

        const uint64_t c = at + lane;
        const bool active = c < chunk_end;
        const uint64_t native = active ? load_native_rec(a, raw, c) : 0;
        const uint64_t address = rec_addr(a, native);
        const bool stored = active && rec_store(native);
        const bool idle = active && !stored && address == 0;
        const bool nonzero_read = active && !stored && address != 0;
        const unsigned active_mask = __ballot_sync(full, active);
        const unsigned stores = __ballot_sync(full, stored);
        const unsigned idles = __ballot_sync(full, idle);

        if (!stores && idles == active_mask) {
          if (raw.native_old) {
            const uint64_t old_v = active ? native_old_at(raw, c) : 0;
            const uint64_t ref_old = open ? open_old : lane_u64(old_v, 0);
            if (active && old_v != ref_old) reject(a, raw);
            if (!open) open_old = ref_old;
          }
          const F128 step_w = peer_f128(active ? eq16(a, 9, a.x[5], c, mul) : F128{0, 0}, full);
          const unsigned n_act = unsigned(__popc(idles));
          if (!open) {
            open = true;
            open_slot = count;
            count += 1;
            open_first_c = at;
            open_len = n_act;
            open_weight = step_w;
          } else {
            open_len += n_act;
            open_weight = add(open_weight, step_w);
          }
          continue;
        }

        const unsigned prior = stores & below;
        const unsigned interval = prior ? 32u - unsigned(__clz(prior)) : 0u;
        const unsigned tail_iv = stores ? 32u - unsigned(__clz(stores)) : 0u;
        const unsigned idle_peers = idle ? __match_any_sync(idles, interval) : 0u;
        const unsigned idle_cnt = idle ? unsigned(__popc(idle_peers)) : 0u;
        const F128 e_val = (idle || nonzero_read) ? eq16(a, 9, a.x[5], c, mul) : F128{0, 0};
        const F128 idle_sum = idle ? peer_f128(e_val, idle_peers) : F128{0, 0};

        const bool prior_open = open;
        const unsigned m0 = stores ? ((1u << (unsigned(__ffs(stores)) - 1u)) - 1u) : full;
        const unsigned idles0 = idles & m0;
        if (prior_open && idles0) {
          const unsigned l0 = unsigned(__ffs(idles0)) - 1u;
          open_len += __shfl_sync(full, idle_cnt, l0);
          open_weight = add(open_weight, lane_f128(idle_sum, l0));
        }
        if (prior_open && stores) close_open();

        const unsigned reads = __ballot_sync(full, nonzero_read);
        const unsigned read_peers =
            nonzero_read
                ? __match_any_sync(reads, static_cast<unsigned long long>((address << 5) | interval))
                : 0u;
        const bool merged_read = (read_peers & (read_peers - 1u)) != 0u;
        const bool read_leader = merged_read && !(read_peers & below);
        const bool read_single = nonzero_read && !merged_read;
        const F128 read_sum = merged_read ? peer_f128(e_val, read_peers) : F128{0, 0};

        uint64_t old_v = 0;
        if (raw.native_old) {
          old_v = active ? native_old_at(raw, c) : 0;
          const unsigned peer_src = merged_read ? (unsigned(__ffs(read_peers)) - 1u)
                                  : idle        ? (unsigned(__ffs(idle_peers)) - 1u)
                                                : lane;
          const uint64_t leader_old = lane_u64(old_v, peer_src);
          if (merged_read && old_v != leader_old) reject(a, raw);
          if (idle && old_v != ((interval == 0u && prior_open) ? open_old : leader_old))
            reject(a, raw);
        }

        const bool joined_prior = (interval == 0u) && prior_open;
        const bool idle_leader = idle && !(idle_peers & below) && !joined_prior;
        const bool opens_tail = idle_leader && (interval == tail_iv);
        const bool closed_idle_leader = idle_leader && !opens_tail;
        const bool closed_idle_merged =
            closed_idle_leader && ((idle_peers & (idle_peers - 1u)) != 0u);
        const bool closed_idle_single = closed_idle_leader && !closed_idle_merged;

        const bool emit = stored || read_single || read_leader || closed_idle_single ||
                          closed_idle_merged || opens_tail;
        const bool weighted = read_leader || closed_idle_merged;
        const unsigned emits = __ballot_sync(full, emit);
        const unsigned slot = count + unsigned(__popc(emits & below));
        const unsigned leaders = __ballot_sync(full, weighted);
        const unsigned wslot = weight_count + unsigned(__popc(leaders & below));

        if (stored || read_single || closed_idle_single) stage_buf[stage_base + slot] = native;
        if (read_leader) {
          weights[weight_base + wslot] = read_sum;
          if (raw.native_old) reps[weight_base + wslot] = uint16_t(c - first);
          stage_buf[stage_base + slot] =
              make_rec(a, weight_base + wslot, address, false, false) | compact_flag;
        }
        if (closed_idle_merged) {
          weights[weight_base + wslot] = idle_sum;
          if (raw.native_old) reps[weight_base + wslot] = uint16_t(c - first);
          stage_buf[stage_base + slot] =
              make_rec(a, weight_base + wslot, 0, false, false) | compact_flag;
        }

        const unsigned openers = __ballot_sync(full, opens_tail);
        if (openers) {
          const unsigned ol = unsigned(__ffs(openers)) - 1u;
          open = true;
          open_slot = __shfl_sync(full, slot, ol);
          open_first_c = lane_u64(c, ol);
          open_len = __shfl_sync(full, idle_cnt, ol);
          open_weight = lane_f128(idle_sum, ol);
          if (raw.native_old) open_old = lane_u64(old_v, ol);
        }

        count += unsigned(__popc(emits));
        weight_count += unsigned(__popc(leaders));
      }
      close_open();
    }
    __syncwarp();

    if (top_buckets > 1) {
      for (unsigned k = lane; k < top_buckets; k += 32) w_hist[k] = 0;
      __syncwarp();
    }
    unsigned chunk_stores = 0;
    for (unsigned j = 0; j < count; j += 32) {
      const bool act = j + lane < count;
      const uint64_t r = act ? stage_buf[stage_base + j + lane] : 0;
      chunk_stores += unsigned(__popc(__ballot_sync(full, act && rec_store(r))));
      if (top_buckets > 1) {
        const unsigned key = act ? (unsigned(rec_addr(a, r) >> top_shift) & bucket_mask) : ~0u;
        const unsigned peers = __match_any_sync(full, key);
        if (act && !(peers & below)) w_hist[key] += unsigned(__popc(peers));
        __syncwarp();
      }
    }
    if (top_buckets > 1) {
      for (unsigned k = lane; k < top_buckets; k += 32)
        hist_out[uint64_t(k) * cycle_chunks + chunk] = w_hist[k];
    }
    if (lane == 0) {
      counts_out[chunk] = count;
      stores_out[chunk] = chunk_stores;
      u64(a, 4)[chunk] = stage_base;
    }
  }
}

__global__ void msd_entries_prefix(RamArgs a, uint32_t top_buckets, uint32_t write_pass2_plan) {
  auto grid = cooperative_groups::this_grid();
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  uint32_t* ckpt_u32 = reinterpret_cast<uint32_t*>(a.p[6]);
  uint32_t* counts = ckpt_u32;
  uint32_t* stores = ckpt_u32 + (cycle_chunks + 1);
  uint32_t* hist = ckpt_u32 + 2 * (cycle_chunks + 1);
  uint32_t* bucket_totals = hist + uint64_t(top_buckets) * cycle_chunks;

  if (top_buckets > 1) {
    for (uint64_t k = blockIdx.x; k < top_buckets; k += gridDim.x) {
      uint32_t* row = hist + k * cycle_chunks;
      uint32_t sum = 0;
      for (uint64_t first = 0; first < cycle_chunks; first += blockDim.x) {
        const uint64_t chunk = first + threadIdx.x;
        const uint32_t count = chunk < cycle_chunks ? row[chunk] : 0;
        uint32_t total;
        const uint32_t before = block_exclusive_u32(count, total);
        if (chunk < cycle_chunks) row[chunk] = sum + before;
        sum += total;
      }
      if (threadIdx.x == 0) bucket_totals[k] = sum;
    }
  }
  grid.sync();
  if (blockIdx.x != 0) return;

  uint32_t live_sum = 0, store_sum = 0;
  for (uint64_t first = 0; first < cycle_chunks; first += blockDim.x) {
    const uint64_t chunk = first + threadIdx.x;
    const uint32_t c_val = chunk < cycle_chunks ? counts[chunk] : 0;
    uint32_t c_tot;
    const uint32_t c_before = block_exclusive_u32(c_val, c_tot);
    if (chunk < cycle_chunks) counts[chunk] = live_sum + c_before;
    live_sum += c_tot;

    const uint32_t s_val = chunk < cycle_chunks ? stores[chunk] : 0;
    uint32_t s_tot;
    (void)block_exclusive_u32(s_val, s_tot);
    store_sum += s_tot;
  }
  if (threadIdx.x == 0) {
    counts[cycle_chunks] = live_sum;
    meta_ptr(a)[0] = live_sum;
    meta_ptr(a)[1] = store_sum;
  }
  if (top_buckets <= 1) return;

  uint64_t* bounds_tail = u64(a, 6) + (2 * a.n[5] - (uint64_t(top_buckets) + 1));
  uint64_t* top_bases_out = u64(a, 4) + cycle_chunks;
  uint64_t* bcs_out = top_bases_out + (uint64_t(top_buckets) + 1);
  uint32_t b_sum = 0, m_sum = 0;
  for (unsigned first = 0; first < top_buckets; first += blockDim.x) {
    const unsigned k = first + threadIdx.x;
    const uint32_t b_cnt = k < top_buckets ? bucket_totals[k] : 0;
    uint32_t b_tot;
    const uint32_t b_before = block_exclusive_u32(b_cnt, b_tot);
    const uint32_t chunks_k = k < top_buckets ? ((b_cnt + 4095u) >> 12) : 0u;
    uint32_t m_tot;
    const uint32_t m_before = block_exclusive_u32(chunks_k, m_tot);
    if (k < top_buckets) {
      const uint32_t base = b_sum + b_before;
      bucket_totals[k] = base;
      if (write_pass2_plan) {
        top_bases_out[k] = uint64_t(base);
        bcs_out[k] = uint64_t(m_sum + m_before);
      } else {
        bounds_tail[k] = uint64_t(base);
      }
    }
    b_sum += b_tot;
    m_sum += m_tot;
  }
  if (threadIdx.x == 0) {
    bucket_totals[top_buckets] = b_sum;
    if (write_pass2_plan) {
      top_bases_out[top_buckets] = uint64_t(b_sum);
      bcs_out[top_buckets] = uint64_t(m_sum);
    } else {
      bounds_tail[top_buckets] = uint64_t(b_sum);
    }
  }
}

__global__ void msd_copy_records(RamArgs a) {
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  const uint32_t* offsets = reinterpret_cast<const uint32_t*>(a.p[6]);
  for (uint64_t chunk = blockIdx.x; chunk < cycle_chunks; chunk += gridDim.x) {
    const uint64_t src = u64(a, 4)[chunk];
    const uint32_t dst = offsets[chunk];
    const uint32_t cnt = offsets[chunk + 1] - dst;
    for (uint32_t j = threadIdx.x; j < cnt; j += blockDim.x)
      u64(a, 0)[dst + j] = u64(a, 1)[src + j];
  }
}

// Single-read scatter of RankA -> Records (chronological) and RankB (top-bucket sorted).
__global__ void __launch_bounds__(kBlockThreads)
    msd_scatter_pass1(RamArgs a, uint32_t top_shift, uint32_t top_buckets) {
  extern __shared__ uint32_t starts[];
  constexpr unsigned full = 0xffffffffu;
  const unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
  const unsigned below = (1u << lane) - 1;
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  const uint32_t* ckpt_u32 = reinterpret_cast<const uint32_t*>(a.p[6]);
  const uint32_t* offsets = ckpt_u32;
  const uint32_t* hist = ckpt_u32 + 2 * (cycle_chunks + 1);
  const uint32_t* bases = hist + uint64_t(top_buckets) * cycle_chunks;
  const uint32_t mask = top_buckets - 1u;
  const uint64_t* src_all = u64(a, 1);
  uint64_t* rec_out = u64(a, 0);
  uint64_t* rank_out = u64(a, 2);

  for (uint64_t chunk = blockIdx.x; chunk < cycle_chunks; chunk += gridDim.x) {
    const uint64_t src_base = u64(a, 4)[chunk];
    const uint32_t dst_base = offsets[chunk];
    const uint32_t cnt = offsets[chunk + 1] - dst_base;
    if (cnt == 0) continue;
    for (unsigned i = threadIdx.x; i < kWarps * top_buckets; i += blockDim.x) starts[i] = 0;
    __syncthreads();
    const uint32_t w_first = (cnt * warp) / kWarps;
    const uint32_t w_last = (cnt * (warp + 1)) / kWarps;
    const uint32_t w_len = w_last - w_first;
    uint64_t recs[16];

    if (cnt <= 4096) {
#pragma unroll
      for (unsigned step = 0; step < 16; ++step) {
        const uint32_t j = w_first + step * 32 + lane;
        const bool act = j < w_last;
        const uint64_t r = act ? src_all[src_base + j] : 0;
        recs[step] = r;
        if (act) rec_out[dst_base + j] = r;
        const unsigned key = act ? (unsigned(rec_addr(a, r) >> top_shift) & mask) : ~0u;
        const unsigned peers = __match_any_sync(full, key);
        if (act && !(peers & below)) starts[warp * top_buckets + key] += unsigned(__popc(peers));
        __syncwarp();
      }
    } else {
      for (uint32_t off = 0; off < w_len; off += 32) {
        const uint32_t j = w_first + off + lane;
        const bool act = j < w_last;
        const uint64_t r = act ? src_all[src_base + j] : 0;
        if (act) rec_out[dst_base + j] = r;
        const unsigned key = act ? (unsigned(rec_addr(a, r) >> top_shift) & mask) : ~0u;
        const unsigned peers = __match_any_sync(full, key);
        if (act && !(peers & below)) starts[warp * top_buckets + key] += unsigned(__popc(peers));
        __syncwarp();
      }
    }
    __syncthreads();

    for (unsigned k = threadIdx.x; k < top_buckets; k += blockDim.x) {
      uint32_t running = hist[uint64_t(k) * cycle_chunks + chunk] + bases[k];
      for (unsigned w = 0; w < kWarps; ++w) {
        const uint32_t c = starts[w * top_buckets + k];
        starts[w * top_buckets + k] = running;
        running += c;
      }
    }
    __syncthreads();

    auto scatter_one = [&](bool act, uint64_t r) {
      const unsigned key = act ? (unsigned(rec_addr(a, r) >> top_shift) & mask) : ~0u;
      const unsigned peers = __match_any_sync(full, key);
      if (act)
        rank_out[starts[warp * top_buckets + key] + unsigned(__popc(peers & below))] = r;
      __syncwarp();
      if (act && !(peers & below)) starts[warp * top_buckets + key] += unsigned(__popc(peers));
      __syncwarp();
    };
    if (cnt <= 4096) {
#pragma unroll
      for (unsigned step = 0; step < 16; ++step)
        scatter_one(w_first + step * 32 + lane < w_last, recs[step]);
    } else {
      for (uint32_t off = 0; off < w_len; off += 32) {
        const uint32_t j = w_first + off + lane;
        const bool act = j < w_last;
        scatter_one(act, act ? src_all[src_base + j] : 0);
      }
    }
    __syncthreads();
  }
}

__device__ __forceinline__ uint32_t find_top_bucket(const uint64_t* bcs, uint32_t top_buckets,
                                                    uint64_t m) {
  uint32_t lo = 0, hi = top_buckets;
  while (lo < hi) {
    const uint32_t mid = lo + ((hi - lo) >> 1);
    if (bcs[mid + 1] <= m) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

__device__ __forceinline__ void pass2_chunk_bounds(const RamArgs& a, uint32_t top_buckets,
                                                   uint64_t m, uint64_t& st, uint64_t& en,
                                                   uint32_t& t) {
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  const uint64_t* top_bases = u64(a, 4) + cycle_chunks;
  const uint64_t* bcs = top_bases + (uint64_t(top_buckets) + 1);
  t = find_top_bucket(bcs, top_buckets, m);
  st = top_bases[t] + (m - bcs[t]) * 4096;
  en = st + 4096 < top_bases[t + 1] ? st + 4096 : top_bases[t + 1];
}

__device__ __forceinline__ uint64_t pass2_total_m(const RamArgs& a, uint32_t top_buckets) {
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  const uint64_t* bcs = u64(a, 4) + cycle_chunks + (uint64_t(top_buckets) + 1);
  return bcs[top_buckets];
}

__global__ void msd_pass2_counts(RamArgs a, uint32_t top_buckets) {
  const uint64_t total_m = pass2_total_m(a, top_buckets);
  if (total_m == 0) return;

  __shared__ uint32_t hist[1024];
  __shared__ uint64_t s_range[2];
  const unsigned lane = threadIdx.x & 31;
  const unsigned below = (1u << lane) - 1;
  constexpr uint32_t buckets = 1024u, mask = 1023u, shift = 10u;
  uint32_t* p2_counts = reinterpret_cast<uint32_t*>(a.p[6]);
  const uint64_t* src = u64(a, 2);

  for (uint64_t m = blockIdx.x; m < total_m; m += gridDim.x) {
    if (threadIdx.x == 0) {
      uint32_t t;
      pass2_chunk_bounds(a, top_buckets, m, s_range[0], s_range[1], t);
    }
    for (unsigned k = threadIdx.x; k < buckets; k += blockDim.x) hist[k] = 0;
    __syncthreads();
    const uint64_t start = s_range[0], end = s_range[1];
    for (uint64_t i = start + threadIdx.x; i < end; i += blockDim.x) {
      const unsigned key = unsigned(rec_addr(a, src[i]) >> shift) & mask;
      const unsigned peers = __match_any_sync(__activemask(), key);
      if (!(peers & below)) atomicAdd(hist + key, unsigned(__popc(peers)));
    }
    __syncthreads();
    for (unsigned k = threadIdx.x; k < buckets; k += blockDim.x)
      p2_counts[uint64_t(k) * total_m + m] = hist[k];
    __syncthreads();
  }
}

__global__ void msd_pass2_prefix(RamArgs a, uint32_t top_buckets) {
  auto grid = cooperative_groups::this_grid();
  const uint64_t total_m = pass2_total_m(a, top_buckets);
  constexpr uint32_t buckets = 1024u;
  const uint64_t groups = uint64_t(top_buckets) * buckets;
  const uint64_t cycle_chunks = (a.n[0] + 4095) / 4096;
  const uint64_t* top_bases = u64(a, 4) + cycle_chunks;
  const uint64_t* bcs = top_bases + (uint64_t(top_buckets) + 1);
  uint32_t* p2_counts = reinterpret_cast<uint32_t*>(a.p[6]);
  uint32_t* group_bases = p2_counts + uint64_t(buckets) * total_m;
  uint64_t* bounds_tail = u64(a, 6) + (2 * a.n[5] - (groups + 1));

  for (unsigned mid = blockIdx.x; mid < buckets; mid += gridDim.x) {
    uint32_t* row = p2_counts + uint64_t(mid) * total_m;
    for (uint32_t t = 0; t < top_buckets; ++t) {
      const uint64_t c0 = bcs[t], c1 = bcs[t + 1];
      if (c0 == c1) {
        if (threadIdx.x == 0) group_bases[uint64_t(t) * buckets + mid] = 0;
        continue;
      }
      if (c1 == c0 + 1) {
        if (threadIdx.x == 0) {
          const uint32_t v = row[c0];
          row[c0] = 0;
          group_bases[uint64_t(t) * buckets + mid] = v;
        }
        continue;
      }
      uint32_t sum = 0;
      for (uint64_t first = c0; first < c1; first += blockDim.x) {
        const uint64_t c = first + threadIdx.x;
        const uint32_t val = c < c1 ? row[c] : 0;
        uint32_t total;
        const uint32_t before = block_exclusive_u32(val, total);
        if (c < c1) row[c] = sum + before;
        sum += total;
      }
      if (threadIdx.x == 0) group_bases[uint64_t(t) * buckets + mid] = sum;
    }
  }
  grid.sync();

  for (uint32_t t = blockIdx.x; t < top_buckets; t += gridDim.x) {
    const uint32_t t_base = uint32_t(top_bases[t]);
    uint32_t* g_row = group_bases + uint64_t(t) * buckets;
    uint64_t* b_row = bounds_tail + uint64_t(t) * buckets;
    uint32_t sum = 0;
    for (unsigned first = 0; first < buckets; first += blockDim.x) {
      const unsigned mid = first + threadIdx.x;
      const uint32_t val = mid < buckets ? g_row[mid] : 0;
      uint32_t total;
      const uint32_t before = block_exclusive_u32(val, total);
      if (mid < buckets) {
        const uint32_t pos = t_base + sum + before;
        g_row[mid] = pos;
        b_row[mid] = uint64_t(pos);
      }
      sum += total;
    }
    if (t + 1 == top_buckets && threadIdx.x == 0) bounds_tail[groups] = live_entries(a);
  }
}

// Per-warp uint16 counts (16 KB) + mid_base (4 KB) = 20 KB SMEM, single read of RankB -> RankA.
__global__ void __launch_bounds__(kBlockThreads, 2)
    msd_pass2_scatter(RamArgs a, uint32_t top_buckets) {
  const uint64_t total_m = pass2_total_m(a, top_buckets);
  if (total_m == 0) return;

  __shared__ uint16_t wcounts[kWarps][1024];
  __shared__ uint32_t mid_base[1024];
  __shared__ uint64_t s_desc[3];
  constexpr unsigned full = 0xffffffffu;
  const unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
  const unsigned below = (1u << lane) - 1;
  constexpr uint32_t buckets = 1024u, mask = 1023u, shift = 10u;
  const uint32_t* p2_counts = reinterpret_cast<const uint32_t*>(a.p[6]);
  const uint32_t* group_bases = p2_counts + uint64_t(buckets) * total_m;
  const uint64_t* src = u64(a, 2);
  uint64_t* dst = u64(a, 1);

  for (uint64_t m = blockIdx.x; m < total_m; m += gridDim.x) {
    if (threadIdx.x == 0) {
      uint32_t t;
      pass2_chunk_bounds(a, top_buckets, m, s_desc[0], s_desc[1], t);
      s_desc[2] = uint64_t(t);
    }
    auto* wc_u64 = reinterpret_cast<uint64_t*>(wcounts);
    for (unsigned i = threadIdx.x; i < 2048; i += blockDim.x) wc_u64[i] = 0;
    __syncthreads();

    const uint64_t start = s_desc[0], end = s_desc[1];
    const uint32_t t = uint32_t(s_desc[2]);
    const uint64_t w_first = start + uint64_t(warp) * 512;
    uint64_t recs[16];
#pragma unroll
    for (unsigned step = 0; step < 16; ++step) {
      const uint64_t idx = w_first + step * 32 + lane;
      const bool act = idx < end;
      const uint64_t r = act ? src[idx] : 0;
      recs[step] = r;
      const unsigned key = act ? (unsigned(rec_addr(a, r) >> shift) & mask) : ~0u;
      const unsigned peers = __match_any_sync(full, key);
      if (act && !(peers & below)) wcounts[warp][key] += uint16_t(__popc(peers));
      __syncwarp();
    }
    __syncthreads();

    const uint32_t* g_row = group_bases + uint64_t(t) * buckets;
    for (unsigned mid = threadIdx.x; mid < buckets; mid += blockDim.x) {
      mid_base[mid] = g_row[mid] + p2_counts[uint64_t(mid) * total_m + m];
      uint16_t run = 0;
#pragma unroll
      for (unsigned w = 0; w < kWarps; ++w) {
        const uint16_t c = wcounts[w][mid];
        wcounts[w][mid] = run;
        run += c;
      }
    }
    __syncthreads();

#pragma unroll
    for (unsigned step = 0; step < 16; ++step) {
      const uint64_t idx = w_first + step * 32 + lane;
      const bool act = idx < end;
      const uint64_t r = recs[step];
      const unsigned key = act ? (unsigned(rec_addr(a, r) >> shift) & mask) : ~0u;
      const unsigned peers = __match_any_sync(full, key);
      if (act) {
        const uint32_t pos =
            mid_base[key] + uint32_t(wcounts[warp][key]) + unsigned(__popc(peers & below));
        dst[pos] = r;
      }
      __syncwarp();
      if (act && !(peers & below)) wcounts[warp][key] += uint16_t(__popc(peers));
      __syncwarp();
    }
    __syncthreads();
  }
}

__global__ void phase_blocks_fast(AddressArgs ext, F128Mul mul) {
  auto grid = cooperative_groups::this_grid();
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  const auto& controls = ext.stage.controls;

  const uint64_t groups = 1ull << (a.x[24] - a.x[0] - a.x[1]);
  const uint64_t live = live_entries(a);
  const uint64_t* records = records_mut(a);
  uint64_t* bound = (groups > 1 && a.x[0] == 0)
                        ? (u64(a, 6) + (2 * a.n[5] - (groups + 1)))
                        : u64(a, 6);

  if (groups == 1) {
    if (blockIdx.x == 0 && threadIdx.x == 0) {
      bound[0] = 0;
      bound[1] = live;
    }
  } else if (a.x[0] != 0) {
    const unsigned shift = a.x[0] + a.x[1];
    for (uint64_t g = global_thread(); g <= groups; g += grid_stride()) {
      uint64_t lo = 0, hi = live;
      while (lo < hi) {
        const uint64_t mid = lo + ((hi - lo) >> 1);
        if ((rec_addr(a, records[mid]) >> shift) < g) lo = mid + 1;
        else hi = mid;
      }
      bound[g] = lo;
    }
  }
  grid.sync();

  if (blockIdx.x == 0) {
    uint32_t sum = 0;
    for (uint64_t first = 0; first < groups; first += blockDim.x) {
      const uint64_t g = first + threadIdx.x;
      const uint32_t count = g < groups ? uint32_t((bound[g + 1] - bound[g] + 4095) / 4096) : 0;
      uint32_t total;
      const uint32_t before = block_exclusive_u32(count, total);
      if (g < groups) u64(a, 5)[g] = uint64_t(sum + before);
      sum += total;
    }
    if (threadIdx.x == 0) {
      u64(a, 5)[groups] = uint64_t(sum);
      uint32_t* meta = meta_ptr(a);
      meta[2] = 0;
      const bool raw_phase0 = (raw.native_old != 0) && (a.x[0] == 0);
      const uint64_t total_stores = uint64_t(meta[1]);
      const uint64_t prot_entries = (a.x[20] != 0 && a.x[0] > 0) ? (groups << a.x[1]) : 0;
      const bool w_mat = !raw_phase0 && (live <= ext.cap_w0 + ext.cap_w1);
      const bool i_mat =
          w_mat && (total_stores < (1ull << 31)) && (total_stores + prot_entries <= ext.cap_inc);
      const bool p_tab = (prot_entries > 0) && i_mat;
      meta[3] = (w_mat ? kFlagWeightsMat : 0u) | (i_mat ? kFlagIncMat : 0u) |
                (p_tab ? kFlagProtTable : 0u);
    }
  }
  grid.sync();

  const uint64_t* offset = u64(a, 5);
  const uint64_t rows = bound[groups];
  for (uint64_t b = global_thread(); b < a.n[2]; b += grid_stride()) {
    uint64_t start = rows, end = rows, group = 0;
    if (b < offset[groups]) {
      uint64_t lo = 0, hi = groups;
      while (lo < hi) {
        const uint64_t mid = lo + ((hi - lo) >> 1);
        if (offset[mid + 1] <= b) lo = mid + 1;
        else hi = mid;
      }
      group = lo;
      start = bound[group] + (b - offset[group]) * 4096;
      end = start + 4096 < bound[group + 1] ? start + 4096 : bound[group + 1];
    }
    u64(a, 4)[3 * b] = start;
    u64(a, 4)[3 * b + 1] = end;
    u64(a, 4)[3 * b + 2] = group;
  }

  if (meta_ptr(a)[3] & kFlagProtTable) {
    const uint64_t prot_entries = groups << a.x[1];
    F128* prot_phase = ext.buf_inc + uint64_t(meta_ptr(a)[1]);
    for (uint64_t i = global_thread(); i < prot_entries; i += grid_stride()) prot_phase[i] = {0, 0};
  }
  if (controls.phase_eq)
    ram_address_eq(mul, [&](unsigned bit) { return *controls.draws[bit]; }, controls.phase,
                   controls.phase_eq);
}

// Single pass over the phase's sorted records: builds checkpoint deltas,
// materializes coalesced `base_w[i] = cycle_w * lower(addr)` and
// `base_inc[slot] = inc * lower(addr)`, and (for Phase 1+) accumulates `prot_phase`.
__global__ void __launch_bounds__(kBlockThreads, 3)
    deltas_materialize(const __grid_constant__ AddressArgs ext, F128Mul mul) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;

  __shared__ F128 sums[1024];
  constexpr unsigned full = 0xffffffffu;
  const unsigned tid = threadIdx.x, lane = tid & 31;
  const unsigned below = (1u << lane) - 1;
  const unsigned width = 1u << a.x[1];
  const uint64_t live = live_blocks(a);
  uint64_t* records = records_mut(a);
  uint32_t* meta = meta_ptr(a);
  const uint32_t flags = meta[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool p_tab = (flags & kFlagProtTable) != 0;
  const bool occ = is_occupied(a);
  const bool raw_phase0 = (raw.native_old != 0) && (a.x[0] == 0);
  F128* prot_phase = p_tab ? (ext.buf_inc + uint64_t(meta[1])) : nullptr;

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    const uint64_t g = u64(a, 4)[3 * b + 2];
    const bool is_first = b == u64(a, 5)[g];
    const bool has_next = b + 1 < u64(a, 5)[g + 1];
    if (is_first) {
      for (unsigned cell = tid; cell < width; cell += blockDim.x)
        f16(a, 6)[b * 1024 + cell] = {0, 0};
    }
    if (!has_next && !w_mat && !i_mat && !p_tab) continue;
    if (has_next) {
      for (unsigned cell = tid; cell < width; cell += blockDim.x) sums[cell] = {0, 0};
      __syncthreads();
    }
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    for (uint64_t at = start; at < end; at += blockDim.x) {
      const uint64_t i = at + tid;
      const bool active = i < end;
      const uint64_t rec = active ? records[i] : 0;
      const uint64_t addr = active ? rec_addr(a, rec) : 0;
      const bool stored = active && rec_store(rec);
      const bool port = occ && ((rec & TAGGED_ROW) != 0);
      const F128 low_eq = (active && a.x[0]) ? lower16(a, addr, mul) : F128{1, 0};

      F128 base_w = {0, 0};
      if (active && (w_mat || (p_tab && stored && !port))) {
        const F128 cyc_w = row_cycle_w(a, rec, mul);
        base_w = a.x[0] ? mul(cyc_w, low_eq) : cyc_w;
        if (w_mat) store_base_w(ext, i, base_w);
      }

      const unsigned store_ballot = __ballot_sync(full, stored);
      if (store_ballot) {
        uint32_t store_slot = 0;
        if (i_mat) {
          uint32_t base_slot = 0;
          if (lane == 0) base_slot = atomicAdd(&meta[2], unsigned(__popc(store_ballot)));
          base_slot = __shfl_sync(full, base_slot, 0);
          store_slot = base_slot + unsigned(__popc(store_ballot & below));
        }
        const F128 inc = stored
                             ? (raw_phase0 ? F128{native_delta_at(raw, rec_ref(rec)), 0}
                                           : delta16(a, rec))
                             : F128{0, 0};
        const F128 base_inc = (stored && a.x[0]) ? mul(inc, low_eq) : inc;
        if (stored && i_mat) {
          ext.buf_inc[store_slot] = base_inc;
          records[i] = (rec & ~0x7fffffffULL) | uint64_t(store_slot);
        }
        const unsigned cell = unsigned(addr >> a.x[0]) & (width - 1u);
        if (has_next) {
          const unsigned peers = stored ? __match_any_sync(store_ballot, cell) : 0u;
          const F128 total = stored ? peer_f128(base_inc, peers) : F128{0, 0};
          if (stored && !(peers & below) && (total.lo | total.hi)) xor_f128(sums + cell, total);
        }
        if (p_tab) {
          const bool prot_nat = stored && !port;
          const unsigned pm = __ballot_sync(full, prot_nat);
          if (pm) {
            const F128 pt = prot_nat ? mul(inc, base_w) : F128{0, 0};
            const unsigned pp = prot_nat ? __match_any_sync(pm, cell) : 0u;
            const F128 ps = prot_nat ? peer_f128(pt, pp) : F128{0, 0};
            if (prot_nat && !(pp & below) && (ps.lo | ps.hi))
              xor_f128(prot_phase + g * width + cell, ps);
          }
        }
      }
    }
    if (has_next) {
      __syncthreads();
      for (unsigned cell = tid; cell < width; cell += blockDim.x)
        f16(a, 6)[(b + 1) * 1024 + cell] = sums[cell];
      __syncthreads();
    }
  }
}

__device__ __forceinline__ void seed_into_16(const RamArgs& a, uint64_t cell, F128 value) {
  if (cell != ~0ull && (value.lo | value.hi))
    xor_f128(f16(a, 6) + u64(a, 5)[cell >> a.x[1]] * 1024 + (cell & ((1u << a.x[1]) - 1)), value);
}

__device__ void seeds_fast(const RamArgs& a, const F128Mul& mul, bool raw_phase0) {
  __shared__ F128 sw[64];
  if (threadIdx.x < 64) sw[threadIdx.x] = f16(a, 13)[threadIdx.x];
  __syncthreads();
  const unsigned width_mask = (1u << a.x[1]) - 1u;

  if (a.x[0] == 0) {
    for (uint64_t i = global_thread(); i < a.n[4]; i += grid_stride()) {
      const F128 pair = f16(a, 7)[i];
      const uint64_t address = pair.lo, word = pair.hi;
      if (!word) continue;
      const uint64_t g = address >> a.x[1];
      const uint64_t first_b = u64(a, 5)[g];
      if (first_b != u64(a, 5)[g + 1])
        f16(a, 6)[first_b * 1024 + (address & width_mask)] =
            raw_phase0 ? F128{word, 0} : lift(sw, word);
    }
    return;
  }

  const unsigned lane = threadIdx.x & 31;
  const uint64_t warps = uint64_t(gridDim.x) * kWarps;
  const uint64_t warp = uint64_t(blockIdx.x) * kWarps + (threadIdx.x >> 5);
  const uint64_t span = ((a.n[4] + warps - 1) / warps + 31) & ~31ull;
  uint64_t open = ~0ull;
  F128 carry = {0, 0};
  for (uint64_t at = warp * span; at < (warp + 1) * span && at < a.n[4]; at += 32) {
    const uint64_t i = at + lane;
    uint64_t cell = ~0ull;
    F128 value = {0, 0};
    if (i < a.n[4]) {
      const F128 pair = f16(a, 7)[i];
      const uint64_t address = pair.lo, word = pair.hi;
      const uint64_t g = address >> (a.x[0] + a.x[1]);
      cell = address >> a.x[0];
      if (word && u64(a, 5)[g] != u64(a, 5)[g + 1])
        value = mul(lift(sw, word), lower16(a, address, mul));
    }
    for (unsigned offset = 1; offset < 32; offset <<= 1) {
      const unsigned from = lane >= offset ? lane - offset : lane;
      const F128 before = lane_f128(value, from);
      const uint64_t key = lane_u64(cell, from);
      if (lane >= offset && key == cell) value = add(value, before);
    }
    if (cell == open) value = add(value, carry);
    const uint64_t next = __shfl_down_sync(0xffffffffu, cell, 1);
    if (lane == 0 && cell != open) seed_into_16(a, open, carry);
    if (lane < 31 && next != cell) seed_into_16(a, cell, value);
    open = lane_u64(cell, 31);
    carry = lane_f128(value, 31);
  }
  if (lane == 0) seed_into_16(a, open, carry);
}

__device__ void prefix_up_fast(const RamArgs& a, uint64_t stride) {
  const unsigned width = 1u << a.x[1];
  const uint64_t entries = live_blocks(a) / stride, tiles = (entries + 31) / 32;
  const uint64_t* blocks = u64(a, 4);
  const uint64_t* offsets = u64(a, 5);
  F128* ckpt = f16(a, 6);
  for (uint64_t item = global_thread(); item < tiles * width; item += grid_stride()) {
    const uint64_t tile = item >> a.x[1];
    const unsigned cell = unsigned(item & (width - 1));
    F128 sum = {0, 0};
    for (unsigned first = 0; first < 32; first += 8) {
      F128 value[8];
      uint64_t head[8];
      bool single[8];
#pragma unroll
      for (unsigned k = 0; k < 8; ++k) {
        const uint64_t j = tile * 32 + first + k, b = stride * (j + 1) - 1;
        if (j < entries) {
          const uint64_t g = blocks[3 * b + 2];
          const uint64_t g0 = offsets[g];
          head[k] = g0;
          single[k] = (stride == 1) && (offsets[g + 1] == g0 + 1);
          value[k] = single[k] ? F128{0, 0} : ckpt[b * 1024 + cell];
        } else {
          head[k] = 0;
          single[k] = true;
          value[k] = {0, 0};
        }
      }
#pragma unroll
      for (unsigned k = 0; k < 8; ++k) {
        const uint64_t j = tile * 32 + first + k, b = stride * (j + 1) - 1;
        if (j >= entries) break;
        if (single[k]) {
          sum = {0, 0};
        } else if (first + k == 0 || head[k] + stride > b) {
          sum = value[k];
        } else {
          sum = add(sum, value[k]);
          ckpt[b * 1024 + cell] = sum;
        }
      }
    }
  }
}

__device__ void prefix_down_fast(const RamArgs& a, uint64_t stride) {
  const unsigned width = 1u << a.x[1];
  const uint64_t entries = live_blocks(a) / stride;
  const uint64_t* blocks = u64(a, 4);
  const uint64_t* offsets = u64(a, 5);
  F128* ckpt = f16(a, 6);
  for (uint64_t item = global_thread(); item < entries * width; item += grid_stride()) {
    const uint64_t j = item >> a.x[1], b = stride * (j + 1) - 1, start = stride * (j & ~31ull);
    const unsigned cell = unsigned(item & (width - 1));
    if (j >= 32 && (j & 31) != 31 && offsets[blocks[3 * b + 2]] < start)
      ckpt[b * 1024 + cell] = add(ckpt[b * 1024 + cell], ckpt[(start - 1) * 1024 + cell]);
  }
}

__global__ void phase_checkpoints_fast(RamArgs a, RawHistory raw, F128Mul mul) {
  auto grid = cooperative_groups::this_grid();
  seeds_fast(a, mul, raw.native_old != 0 && a.x[0] == 0);
  grid.sync();
  uint64_t stride = 1;
  do {
    prefix_up_fast(a, stride);
    grid.sync();
    stride *= 32;
  } while (stride < a.n[2]);
  for (stride /= 32; stride > 1;) {
    stride /= 32;
    prefix_down_fast(a, stride);
    grid.sync();
  }
}

// Forward chronological raw-word validation (launched only when `raw.native_old != 0 && bound == 0`).
__global__ void validate_history_fast(const __grid_constant__ RamArgs a,
                                      const __grid_constant__ RawHistory raw) {
  if (__syncthreads_or(history_failed(raw))) return;
  __shared__ uint64_t carry[1024];
  __shared__ uint32_t bucket_warps[64];
  __shared__ uint8_t warp_flags[kWarps];
  constexpr unsigned full = 0xffffffffu;
  const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
  const unsigned below = (1u << lane) - 1, above = above_mask(lane);
  const unsigned width = 1u << a.x[1];
  const uint64_t live = live_blocks(a);
  const uint64_t* records = records_mut(a);

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    for (unsigned cell = tid; cell < width; cell += blockDim.x)
      carry[cell] = f16(a, 6)[b * 1024 + cell].lo;
    for (unsigned i = tid; i < 64; i += blockDim.x) bucket_warps[i] = 0;
    __syncthreads();
    bool mismatch = false;
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    for (uint64_t at = start; at < end; at += blockDim.x) {
      const bool active = at + tid < end;
      const uint64_t r = active ? records[at + tid] : 0;
      const unsigned cell = unsigned(rec_addr(a, r)) & (width - 1u);
      const uint64_t delta = (active && rec_store(r)) ? native_delta_at(raw, rec_ref(r)) : 0;
      const uint64_t expected_old = active ? native_old_for(a, raw, r) : 0;
      if (!__syncthreads_or(delta != 0)) {
        if (active) mismatch |= (carry[cell] != expected_old);
        continue;
      }
      const bool has_delta = __any_sync(full, delta != 0);
      unsigned peers = 0;
      uint64_t prefix = delta;
      if (has_delta) {
        const unsigned mask = __ballot_sync(full, active);
        peers = __match_any_sync(full, active ? cell : ~0u) & mask;
        unsigned previous = (peers & below) ? 31u - unsigned(__clz(peers & below)) : lane;
        unsigned present = previous != lane;
        const unsigned count = __reduce_max_sync(full, __popc(peers));
        for (unsigned span = 1; span < count; span <<= 1) {
          const uint64_t part = lane_u64(prefix, previous);
          const unsigned parent = __shfl_sync(full, previous, previous);
          const unsigned more = __shfl_sync(full, present, previous);
          if (present) prefix ^= part;
          previous = parent;
          present &= more;
        }
      }
      const bool is_writer = has_delta && active && !(peers & above) && prefix != 0;
      if (is_writer && warp + 1 < kWarps) {
        const unsigned bk = cell & 255u;
        atomicOr(&bucket_warps[bk >> 2], 1u << ((bk & 3u) * 8u + warp));
      }
      __syncthreads();
      bool conflict = false;
      if (active) {
        const unsigned bk = cell & 255u;
        const unsigned wbits = (bucket_warps[bk >> 2] >> ((bk & 3u) * 8u)) & 0xffu;
        conflict = (wbits & ((1u << warp) - 1u)) != 0;
        if (!conflict) mismatch |= ((carry[cell] ^ prefix ^ delta) != expected_old);
      }
      const bool warp_conflict = __any_sync(full, conflict);
      if (lane == 0) warp_flags[warp] = warp_conflict ? 1 : 0;
      __syncthreads();
      unsigned cmask = 0;
#pragma unroll
      for (unsigned w = 0; w < kWarps; ++w)
        if (warp_flags[w]) cmask |= (1u << w);
      if (cmask == 0) {
        if (is_writer) atomic_xor_u64(&carry[cell], prefix);
      } else {
        unsigned lo = 0, rem = cmask;
        while (rem) {
          const unsigned cw = unsigned(__ffs(rem)) - 1u;
          rem &= rem - 1u;
          if (warp >= lo && warp < cw && is_writer) atomic_xor_u64(&carry[cell], prefix);
          __syncthreads();
          if (warp == cw && conflict) mismatch |= ((carry[cell] ^ prefix ^ delta) != expected_old);
          __syncthreads();
          lo = cw;
        }
        if (warp >= lo && is_writer) atomic_xor_u64(&carry[cell], prefix);
      }
      for (unsigned i = tid; i < 64; i += blockDim.x) bucket_warps[i] = 0;
      __syncthreads();
    }
    if (__syncthreads_or(mismatch) && tid == 0) reject(a, raw);
  }
}

// Non-atomic warp reduction of active `(slot, prod)` pairs into `warp_sums`.
__device__ __forceinline__ void accumulate_warp_slots(F128* warp_sums, unsigned slot,
                                                      unsigned max_slots, F128 prod,
                                                      unsigned below) {
  constexpr unsigned full = 0xffffffffu;
  const unsigned pm = __ballot_sync(full, slot < max_slots);
  if (pm) {
    const unsigned sp = slot < max_slots ? __match_any_sync(pm, slot) : 0u;
    const F128 s_val = slot < max_slots ? peer_f128(prod, sp) : F128{0, 0};
    if (slot < max_slots && !(sp & below)) warp_sums[slot] = add(warp_sums[slot], s_val);
  }
}

// 3-bit CTA-wide scan for `projected in {256, 512, 1024}` (`bit == 0, recent == 0`).
__global__ void __launch_bounds__(kBlockThreads, 2)
    scan_cta3(const __grid_constant__ AddressArgs ext, F128Mul mul, unsigned projected) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  if (__syncthreads_or(history_failed(raw))) return;

  constexpr unsigned full = 0xffffffffu;
  const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
  const unsigned below = (1u << lane) - 1, above = above_mask(lane);
  const unsigned s_idx = lane >> 3, k_lane = lane & 7u;

  extern __shared__ F128 smem[];
  F128* later = smem;
  uint64_t* starts = reinterpret_cast<uint64_t*>(later + projected);
  F128* tails = reinterpret_cast<F128*>(starts + projected);
  F128* all_sums = tails + kBlockThreads;
  F128* warp_sums = all_sums + warp * 27;
  if (lane < 27) warp_sums[lane] = {0, 0};
  __syncwarp();

  F128Accumulator cross_all;
  const uint32_t flags = meta_ptr(a)[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool lift_raw = (raw.native_old != 0) && (a.x[2] == 0);
  const uint64_t live = live_blocks(a);
  const uint64_t* records = records_mut(a);
  const unsigned r_shift = a.x[2];
  const unsigned proj_mask = projected - 1u;

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    for (unsigned cell = tid; cell < projected; cell += blockDim.x) {
      later[cell] = {0, 0};
      starts[cell] = 0;
    }
    __syncthreads();
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    const uint64_t steps = (end - start + kBlockThreads - 1) / kBlockThreads;
    const auto rec_at = [&](uint64_t st) {
      const uint64_t row = start + kBlockThreads * st + tid;
      return row < end ? records[row] : 0;
    };
    uint64_t ahead = steps ? rec_at(steps - 1) : 0;

    for (uint64_t step = steps; step-- > 0;) {
      const uint64_t rec = ahead;
      if (step > 0) ahead = rec_at(step - 1);
      const uint64_t row_idx = start + kBlockThreads * step + tid;
      const bool active = row_idx < end;
      const uint64_t addr = active ? rec_addr(a, rec) : 0;
      const unsigned target = unsigned(addr >> r_shift) & proj_mask;
      const unsigned own = target & 7u, base = target - own;
      const bool is_store = active && rec_store(rec);
      const F128 weight =
          active ? load_row_weight(ext, a, row_idx, rec, addr, w_mat, r_shift, 0, {1, 0}, mul)
                 : F128{0, 0};

      const unsigned store_lanes = __ballot_sync(full, is_store);
      const unsigned rows = __ballot_sync(full, active);
      const unsigned peers = __match_any_sync(full, active ? target : ~0u) & rows;
      const F128 suffix = warp_suffix_16(weight, active, store_lanes, peers, above);
      const bool is_leader = active && !(peers & below);

      if (!__syncthreads_or(is_store)) {
        if (is_leader) xor_f128(later + target, suffix);
        continue;
      }

      uint8_t* owner = reinterpret_cast<uint8_t*>(starts + target) + warp;
      if (is_leader && warp) {
        *owner = uint8_t(tid);
        tails[tid] = suffix;
      }

      F128 delta = {0, 0};
      uint32_t first_lo = 0xffffffffu, first_hi = 0xffffffffu;
      if (store_lanes) {
        if (is_store) delta = load_row_delta(ext, a, rec, addr, i_mat, r_shift, 0, {1, 0}, mul);
        const unsigned neighbours = __match_any_sync(full, active ? base : ~0u) & rows & above;
#pragma unroll
        for (unsigned k = 0; k < 8; ++k) {
          const unsigned owners = __ballot_sync(full, active && own == k) & neighbours;
          if (owners) {
            const uint32_t f = unsigned(__ffs(owners)) - 1u;
            if (k < 4) first_lo = (first_lo & ~(0xffu << (8 * k))) | (f << (8 * k));
            else first_hi = (first_hi & ~(0xffu << (8 * (k - 4)))) | (f << (8 * (k - 4)));
          }
        }
      }
      __syncthreads();

      unsigned rem = __ballot_sync(full, is_store && ((delta.lo | delta.hi) != 0));
      while (rem) {
        unsigned src = 32u, tmp = rem;
#pragma unroll
        for (unsigned j = 0; j < 4; ++j) {
          const unsigned bl = tmp ? unsigned(__ffs(tmp)) - 1u : 32u;
          if (tmp) tmp &= tmp - 1u;
          if (s_idx == j) src = bl;
        }
        rem = tmp;
        const bool has_s = src < 32u;
        const unsigned safe_src = has_s ? src : 0u;
        const unsigned st_target = __shfl_sync(full, target, safe_src);
        const F128 st_delta = lane_f128(delta, safe_src);
        const uint32_t s_lo = __shfl_sync(full, first_lo, safe_src);
        const uint32_t s_hi = __shfl_sync(full, first_hi, safe_src);
        const uint32_t first_word = k_lane < 4 ? s_lo : s_hi;
        const unsigned owner_lane = (first_word >> (8u * (k_lane & 3u))) & 0xffu;
        const F128 tail = lane_f128(suffix, owner_lane < 32u ? owner_lane : lane);
        F128 prod = {0, 0};
        unsigned slot = 31u;
        if (has_s) {
          const unsigned st_own = st_target & 7u;
          const unsigned cell = (st_target & ~7u) + k_lane;
          const F128 extra = later_warps_16(starts[cell], warp, tails);
          const F128 after_k =
              add(owner_lane < 32u ? tail : F128{0, 0}, add(later[cell], extra));
          if (after_k.lo | after_k.hi) {
            const unsigned d = st_own ^ k_lane;
            if (d == 7u) cross_all.add(st_delta, after_k, mul.zero);
            else {
              prod = mul(st_delta, after_k);
              slot = slot3(st_own, d);
            }
          }
        }
        accumulate_warp_slots(warp_sums, slot, 27u, prod, below);
        __syncwarp();
      }
      __syncthreads();
      if (is_leader) {
        if (warp) *owner = 0;
        xor_f128(later + target, suffix);
      }
    }
    __syncthreads();

    const F128* checkpoint = f16(a, 6) + b * 1024;
    const unsigned sub_base = lane & ~7u;
    for (unsigned first = 0; first < projected; first += kBlockThreads) {
      const unsigned y = first + tid;
      const F128 lat_me = later[y];
      const unsigned grp_nz = (__ballot_sync(full, (lat_me.lo | lat_me.hi) != 0) >> sub_base) & 0xffu;
      F128 val = grp_nz ? checkpoint[y] : F128{0, 0};
      if (lift_raw && val.lo) val = lift(f16(a, 13), val.lo);
      const bool has_val = (val.lo | val.hi) != 0;
#pragma unroll
      for (unsigned d = 0; d < 8; ++d) {
        const F128 lat_k = lane_f128(lat_me, sub_base + (k_lane ^ d));
        F128 prod = {0, 0};
        unsigned slot = 31u;
        if (has_val && (lat_k.lo | lat_k.hi)) {
          if (d == 7u) cross_all.add(val, lat_k, mul.zero);
          else {
            prod = mul(val, lat_k);
            slot = slot3(k_lane, d);
          }
        }
        if (d < 7u) {
          accumulate_warp_slots(warp_sums, slot, 27u, prod, below);
          __syncwarp();
        }
      }
    }
    __syncthreads();
  }

  F128 cross_v = cross_all.reduce();
#pragma unroll
  for (unsigned offset = 16; offset; offset >>= 1) cross_v = add(cross_v, shuffle_xor(cross_v, offset));
  if (lane == 0) warp_sums[26] = add(warp_sums[26], cross_v);
  __syncthreads();
  finish_scan_moments<27, 27>(a, mul, all_sums, f16(a, 14) + uint64_t(blockIdx.x) * 32);
}

// 3-bit warp-striped scan (`projected in {8, 16, 32, 64, 128}`).
__global__ void __launch_bounds__(kBlockThreads, 2)
    scan_stripes3_fast(const __grid_constant__ AddressArgs ext, F128Mul mul, unsigned projected) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  if (__syncthreads_or(history_failed(raw))) return;

  __shared__ F128 bit_eq[128];
  build_bit_eq(ext.stage.controls, a, mul, bit_eq);

  constexpr unsigned full = 0xffffffffu;
  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const unsigned below = (1u << lane) - 1, above = above_mask(lane);
  const unsigned s_idx = lane >> 3, k_lane = lane & 7u;
  const unsigned span = kWarps * projected;

  extern __shared__ F128 scratch[];
  F128* later = scratch + warp * projected;
  F128* changes = later + span;
  F128* all_sums = scratch + 2 * span;
  F128* warp_sums = all_sums + warp * 27;
  if (lane < 27) warp_sums[lane] = {0, 0};
  __syncwarp();

  F128Accumulator cross_all;
  const uint32_t flags = meta_ptr(a)[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool lift_raw = (raw.native_old != 0) && (a.x[2] == a.x[7]);
  const uint64_t live = live_blocks(a);
  const uint64_t* records = records_mut(a);
  const unsigned phase_start = a.x[0], r_shift = a.x[2];
  const unsigned bit = r_shift - phase_start;
  const unsigned bit_mask = (1u << bit) - 1u;
  const unsigned proj_mask = projected - 1u;

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    const unsigned rows = unsigned(end - start);
    const unsigned first = (rows * warp) / kWarps, last = (rows * (warp + 1)) / kWarps;
    for (unsigned y = lane; y < projected; y += 32) {
      later[y] = {0, 0};
      changes[y] = {0, 0};
    }
    __syncwarp();

    for (unsigned step = (last - first + 31) / 32; step-- > 0;) {
      const unsigned pos = first + step * 32 + lane;
      const bool active = pos < last;
      const uint64_t row_idx = start + pos;
      const uint64_t rec = active ? records[row_idx] : 0;
      const uint64_t addr = active ? rec_addr(a, rec) : 0;
      const unsigned target = unsigned(addr >> r_shift) & proj_mask;
      const unsigned own = target & 7u, base = target - own;
      const bool store = active && rec_store(rec);
      const F128 beq = (active && bit) ? bit_eq[(addr >> phase_start) & bit_mask] : F128{1, 0};
      const F128 weight =
          active ? load_row_weight(ext, a, row_idx, rec, addr, w_mat, r_shift, bit, beq, mul)
                 : F128{0, 0};

      const unsigned stores = __ballot_sync(full, store);
      const unsigned rows_m = __ballot_sync(full, active);
      const unsigned peers = __match_any_sync(full, active ? target : ~0u) & rows_m;
      const bool leader = active && !(peers & below);
      const F128 suffix = warp_suffix_16(weight, active, stores, peers, above);

      if (stores) {
        const F128 delta =
            store ? load_row_delta(ext, a, rec, addr, i_mat, r_shift, bit, beq, mul) : F128{0, 0};
        const unsigned neighbours = __match_any_sync(full, active ? base : ~0u) & rows_m & above;
        uint32_t first_lo = 0xffffffffu, first_hi = 0xffffffffu;
#pragma unroll
        for (unsigned k = 0; k < 8; ++k) {
          const unsigned owners = __ballot_sync(full, active && own == k) & neighbours;
          if (owners) {
            const uint32_t f = unsigned(__ffs(owners)) - 1u;
            if (k < 4) first_lo = (first_lo & ~(0xffu << (8 * k))) | (f << (8 * k));
            else first_hi = (first_hi & ~(0xffu << (8 * (k - 4)))) | (f << (8 * (k - 4)));
          }
        }
        unsigned rem = __ballot_sync(full, store && ((delta.lo | delta.hi) != 0));
        while (rem) {
          unsigned src = 32u, tmp = rem;
#pragma unroll
          for (unsigned j = 0; j < 4; ++j) {
            const unsigned bl = tmp ? unsigned(__ffs(tmp)) - 1u : 32u;
            if (tmp) tmp &= tmp - 1u;
            if (s_idx == j) src = bl;
          }
          rem = tmp;
          const bool has_s = src < 32u;
          const unsigned safe_src = has_s ? src : 0u;
          const unsigned st_target = __shfl_sync(full, target, safe_src);
          const F128 st_delta = lane_f128(delta, safe_src);
          const uint32_t s_lo = __shfl_sync(full, first_lo, safe_src);
          const uint32_t s_hi = __shfl_sync(full, first_hi, safe_src);
          const uint32_t first_word = k_lane < 4 ? s_lo : s_hi;
          const unsigned owner_lane = (first_word >> (8u * (k_lane & 3u))) & 0xffu;
          const F128 tail = lane_f128(suffix, owner_lane < 32u ? owner_lane : lane);
          F128 prod = {0, 0};
          unsigned slot = 31u;
          if (has_s) {
            const unsigned st_own = st_target & 7u;
            const unsigned cell = (st_target & ~7u) + k_lane;
            const F128 after_k = add(later[cell], owner_lane < 32u ? tail : F128{0, 0});
            if (after_k.lo | after_k.hi) {
              const unsigned d = st_own ^ k_lane;
              if (d == 7u) cross_all.add(st_delta, after_k, mul.zero);
              else {
                prod = mul(st_delta, after_k);
                slot = slot3(st_own, d);
              }
            }
          }
          accumulate_warp_slots(warp_sums, slot, 27u, prod, below);
          __syncwarp();
        }
        if (peers & stores) {
          const F128 change = peer_f128(delta, peers);
          if (leader) changes[target] = add(changes[target], change);
        }
        __syncwarp();
      }
      if (leader) later[target] = add(later[target], suffix);
      __syncwarp();
    }

    F128* checkpoint = f16(a, 6) + b * 1024;
    const unsigned binds = a.x[7];
    if (binds) {
      F128 value = {0, 0};
      if (tid < projected)
        value = bind_cells_16(checkpoint + (tid << binds), f16(a, 11), binds, mul, lift_raw,
                              f16(a, 13));
      __syncthreads();
      if (tid < projected) checkpoint[tid] = value;
    }
    __syncthreads();

    const unsigned sub_base = lane & ~7u;
    for (unsigned y_base = 0; y_base < projected; y_base += 32) {
      const unsigned y = y_base + lane;
      const bool act_y = y < projected;
      F128 initial = act_y ? checkpoint[y] : F128{0, 0};
      if (!binds && lift_raw && initial.lo) initial = lift(f16(a, 13), initial.lo);
      if (act_y) {
        for (unsigned w = 0; w < warp; ++w)
          initial = add(initial, scratch[span + w * projected + y]);
      }
      const F128 lat_me = act_y ? later[y] : F128{0, 0};
      const bool has_init = act_y && ((initial.lo | initial.hi) != 0);
#pragma unroll
      for (unsigned d = 0; d < 8; ++d) {
        const F128 lat_k = lane_f128(lat_me, sub_base + (k_lane ^ d));
        F128 prod = {0, 0};
        unsigned slot = 31u;
        if (has_init && (lat_k.lo | lat_k.hi)) {
          if (d == 7u) cross_all.add(initial, lat_k, mul.zero);
          else {
            prod = mul(initial, lat_k);
            slot = slot3(k_lane, d);
          }
        }
        if (d < 7u) {
          accumulate_warp_slots(warp_sums, slot, 27u, prod, below);
          __syncwarp();
        }
      }
    }
    __syncthreads();
  }

  F128 cross_v = cross_all.reduce();
#pragma unroll
  for (unsigned offset = 16; offset; offset >>= 1) cross_v = add(cross_v, shuffle_xor(cross_v, offset));
  if (lane == 0) warp_sums[26] = add(warp_sums[26], cross_v);
  __syncthreads();
  finish_scan_moments<27, 27>(a, mul, all_sums, f16(a, 14) + uint64_t(blockIdx.x) * 32);
}

// 4-bit warp-striped scan (`projected == 16`, 81 quadrilinear moments at stride 96 in Partials).
__global__ void __launch_bounds__(kBlockThreads, 3)
    scan_stripes4_fast(const __grid_constant__ AddressArgs ext, F128Mul mul) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  if (__syncthreads_or(history_failed(raw))) return;

  __shared__ F128 bit_eq[64];
  __shared__ F128 s_later[kWarps][16];
  __shared__ F128 s_changes[kWarps][16];
  __shared__ uint32_t s_wmask[kWarps][16];
  __shared__ F128 s_sums[kWarps][81];
  __shared__ F128 s_ckpt[16];
  build_bit_eq(ext.stage.controls, a, mul, bit_eq);

  constexpr unsigned full = 0xffffffffu;
  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const unsigned below = (1u << lane) - 1, above = above_mask(lane);
  const unsigned s_idx = lane >> 4, k_lane = lane & 15u;
  F128* later = s_later[warp];
  F128* changes = s_changes[warp];
  uint32_t* wmask = s_wmask[warp];
  F128* warp_sums = s_sums[warp];
  for (unsigned s = lane; s < 81; s += 32) warp_sums[s] = {0, 0};
  __syncwarp();

  F128Accumulator cross_all;
  const uint32_t flags = meta_ptr(a)[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool lift_raw = (raw.native_old != 0) && (a.x[2] == a.x[7]);
  const uint64_t live = live_blocks(a);
  const uint64_t* records = records_mut(a);
  const unsigned phase_start = a.x[0], r_shift = a.x[2];
  const unsigned bit = r_shift - phase_start;
  const unsigned bit_mask = (1u << bit) - 1u;

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    const unsigned rows = unsigned(end - start);
    const unsigned first = (rows * warp) / kWarps, last = (rows * (warp + 1)) / kWarps;
    if (lane < 16) {
      later[lane] = {0, 0};
      changes[lane] = {0, 0};
    }
    __syncwarp();

    for (unsigned step = (last - first + 31) / 32; step-- > 0;) {
      const unsigned pos = first + step * 32 + lane;
      const bool active = pos < last;
      const uint64_t row_idx = start + pos;
      const uint64_t rec = active ? records[row_idx] : 0;
      const uint64_t addr = active ? rec_addr(a, rec) : 0;
      const unsigned target = unsigned(addr >> r_shift) & 15u;
      const bool store = active && rec_store(rec);
      const F128 beq = (active && bit) ? bit_eq[(addr >> phase_start) & bit_mask] : F128{1, 0};
      const F128 weight =
          active ? load_row_weight(ext, a, row_idx, rec, addr, w_mat, r_shift, bit, beq, mul)
                 : F128{0, 0};

      const unsigned stores = __ballot_sync(full, store);
      const unsigned rows_m = __ballot_sync(full, active);
      const unsigned peers = __match_any_sync(full, active ? target : ~0u) & rows_m;
      const bool leader = active && !(peers & below);
      const F128 suffix = warp_suffix_16(weight, active, stores, peers, above);

      if (stores) {
        const F128 delta =
            store ? load_row_delta(ext, a, rec, addr, i_mat, r_shift, bit, beq, mul) : F128{0, 0};
        if (lane < 16) wmask[lane] = 0;
        __syncwarp();
        if (leader) wmask[target] = peers;
        __syncwarp();

        unsigned rem = __ballot_sync(full, store && ((delta.lo | delta.hi) != 0));
        while (rem) {
          const unsigned s0 = unsigned(__ffs(rem)) - 1u;
          rem &= rem - 1u;
          const unsigned s1 = rem ? unsigned(__ffs(rem)) - 1u : 32u;
          if (rem) rem &= rem - 1u;
          const unsigned src = s_idx == 0 ? s0 : s1;
          const bool has_s = src < 32u;
          const unsigned safe_src = has_s ? src : 0u;
          const unsigned st_own = __shfl_sync(full, target, safe_src);
          const F128 st_delta = lane_f128(delta, safe_src);
          const unsigned m = wmask[k_lane] & above_mask(safe_src);
          const unsigned owner_lane = m ? unsigned(__ffs(m)) - 1u : 32u;
          const F128 tail = lane_f128(suffix, owner_lane < 32u ? owner_lane : lane);
          F128 prod = {0, 0};
          unsigned slot = 127u;
          if (has_s) {
            const F128 after_k = add(later[k_lane], owner_lane < 32u ? tail : F128{0, 0});
            if (after_k.lo | after_k.hi) {
              const unsigned d = st_own ^ k_lane;
              if (d == 15u) cross_all.add(st_delta, after_k, mul.zero);
              else {
                prod = mul(st_delta, after_k);
                slot = slot4(st_own, d);
              }
            }
          }
          accumulate_warp_slots(warp_sums, slot, 81u, prod, below);
          __syncwarp();
        }
        if (peers & stores) {
          const F128 change = peer_f128(delta, peers);
          if (leader) changes[target] = add(changes[target], change);
        }
        __syncwarp();
      }
      if (leader) later[target] = add(later[target], suffix);
      __syncwarp();
    }

    const F128* checkpoint = f16(a, 6) + b * 1024;
    const unsigned binds = a.x[7];
    if (tid < 16)
      s_ckpt[tid] = bind_cells_16(checkpoint + (tid << binds), f16(a, 11), binds, mul, lift_raw,
                                  f16(a, 13));
    __syncthreads();

    F128 initial = {0, 0};
    if (lane < 16) {
      initial = s_ckpt[lane];
      for (unsigned w = 0; w < warp; ++w) initial = add(initial, s_changes[w][lane]);
    }
    initial = lane_f128(initial, k_lane);
    const F128 lat_me = later[k_lane];
    const bool has_init = (initial.lo | initial.hi) != 0;
#pragma unroll
    for (unsigned d0 = 0; d0 < 8; ++d0) {
      const unsigned d = (s_idx << 3) | d0;
      const F128 lat_k = lane_f128(lat_me, k_lane ^ d);
      F128 prod = {0, 0};
      unsigned slot = 127u;
      if (has_init && (lat_k.lo | lat_k.hi)) {
        if (d == 15u) cross_all.add(initial, lat_k, mul.zero);
        else {
          prod = mul(initial, lat_k);
          slot = slot4(k_lane, d);
        }
      }
      accumulate_warp_slots(warp_sums, slot, 81u, prod, below);
      __syncwarp();
    }
    __syncthreads();
  }

  F128 cross_v = cross_all.reduce();
#pragma unroll
  for (unsigned offset = 16; offset; offset >>= 1) cross_v = add(cross_v, shuffle_xor(cross_v, offset));
  if (lane == 0) warp_sums[80] = add(warp_sums[80], cross_v);
  __syncthreads();
  finish_scan_moments<81, 81>(a, mul, &s_sums[0][0], f16(a, 14) + uint64_t(blockIdx.x) * 96);
}

// 2-bit warp-striped scan (`projected <= 64`, 9 bilinear moments).
__global__ void __launch_bounds__(kBlockThreads, 3)
    scan_stripes2_fast(const __grid_constant__ AddressArgs ext, F128Mul mul, unsigned projected) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  if (__syncthreads_or(history_failed(raw))) return;

  constexpr unsigned full = 0xffffffffu;
  constexpr unsigned corners = 4u, batch_max = 8u;
  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const unsigned below = (1u << lane) - 1, above = above_mask(lane);
  const unsigned s_idx = lane >> 2, k_lane = lane & 3u;
  const unsigned span = kWarps * projected;
  const unsigned phase_start = a.x[0], r_shift = a.x[2];
  const unsigned bit = r_shift - phase_start;
  const unsigned bit_mask = (1u << bit) - 1u;
  const unsigned proj_mask = projected - 1u;

  extern __shared__ F128 scratch[];
  F128* later = scratch + warp * projected;
  F128* changes = later + span;
  F128* bit_eq = scratch + 2 * span;
  uint32_t* wmask = reinterpret_cast<uint32_t*>(bit_eq + (1u << bit)) + warp * projected;
  build_bit_eq(ext.stage.controls, a, mul, bit_eq);

  __shared__ F128 s_sums2[kWarps][9];
  if (lane < 9) s_sums2[warp][lane] = {0, 0};
  __syncwarp();
  F128Accumulator opp_acc;

  const uint32_t flags = meta_ptr(a)[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool lift_raw = (raw.native_old != 0) && (a.x[2] == a.x[7]);
  const uint64_t live = live_blocks(a);
  const uint64_t* records = records_mut(a);

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    const unsigned rows = unsigned(end - start);
    const unsigned first = (rows * warp) / kWarps, last = (rows * (warp + 1)) / kWarps;
    for (unsigned y = lane; y < projected; y += 32) {
      later[y] = {0, 0};
      changes[y] = {0, 0};
    }
    __syncwarp();

    for (unsigned step = (last - first + 31) / 32; step-- > 0;) {
      const unsigned pos = first + step * 32 + lane;
      const bool active = pos < last;
      const uint64_t row_idx = start + pos;
      const uint64_t rec = active ? records[row_idx] : 0;
      const uint64_t addr = active ? rec_addr(a, rec) : 0;
      const unsigned target = unsigned(addr >> r_shift) & proj_mask;
      const bool store = active && rec_store(rec);
      const F128 beq = (active && bit) ? bit_eq[(addr >> phase_start) & bit_mask] : F128{1, 0};
      const F128 weight =
          active ? load_row_weight(ext, a, row_idx, rec, addr, w_mat, r_shift, bit, beq, mul)
                 : F128{0, 0};

      const unsigned stores = __ballot_sync(full, store);
      const unsigned rows_m = __ballot_sync(full, active);
      const unsigned peers = __match_any_sync(full, active ? target : ~0u) & rows_m;
      const bool leader = active && !(peers & below);
      const F128 suffix = warp_suffix_16(weight, active, stores, peers, above);

      if (stores) {
        const F128 delta =
            store ? load_row_delta(ext, a, rec, addr, i_mat, r_shift, bit, beq, mul) : F128{0, 0};
        for (unsigned y = lane; y < projected; y += 32) wmask[y] = 0;
        __syncwarp();
        if (leader) wmask[target] = peers;
        __syncwarp();

        unsigned rem = __ballot_sync(full, store && ((delta.lo | delta.hi) != 0));
        while (rem) {
          unsigned src = 32u, tmp = rem;
#pragma unroll
          for (unsigned j = 0; j < batch_max; ++j) {
            const unsigned bl = tmp ? unsigned(__ffs(tmp)) - 1u : 32u;
            if (tmp) tmp &= tmp - 1u;
            if (s_idx == j) src = bl;
          }
          rem = tmp;
          const bool has_s = src < 32u;
          const unsigned safe_src = has_s ? src : 0u;
          const unsigned st_target = __shfl_sync(full, target, safe_src);
          const F128 st_delta = lane_f128(delta, safe_src);
          const unsigned cell = (st_target & ~3u) + k_lane;
          const unsigned m = has_s ? (wmask[cell] & above_mask(safe_src)) : 0u;
          const unsigned owner_lane = m ? unsigned(__ffs(m)) - 1u : 32u;
          const F128 tail = lane_f128(suffix, owner_lane < 32u ? owner_lane : lane);
          F128 prod = {0, 0};
          unsigned slot = 15u;
          if (has_s) {
            const unsigned st_own = st_target & 3u;
            const F128 after_k = add(later[cell], owner_lane < 32u ? tail : F128{0, 0});
            if (after_k.lo | after_k.hi) {
              const unsigned d = st_own ^ k_lane;
              if (d == 3u) {
                opp_acc.add(st_delta, after_k, mul.zero);
              } else {
                prod = mul(st_delta, after_k);
                slot = slot2(st_own, d);
              }
            }
          }
          accumulate_warp_slots(s_sums2[warp], slot, 9u, prod, below);
          __syncwarp();
        }
        if (peers & stores) {
          const F128 change = peer_f128(delta, peers);
          if (leader) changes[target] = add(changes[target], change);
        }
        __syncwarp();
      }
      if (leader) later[target] = add(later[target], suffix);
      __syncwarp();
    }

    F128* checkpoint = f16(a, 6) + b * 1024;
    const unsigned binds = a.x[7];
    if (binds) {
      F128 value = {0, 0};
      if (tid < projected)
        value = bind_cells_16(checkpoint + (tid << binds), f16(a, 11), binds, mul, lift_raw,
                              f16(a, 13));
      __syncthreads();
      if (tid < projected) checkpoint[tid] = value;
    }
    __syncthreads();

    const unsigned sub_base = lane & ~3u;
    for (unsigned y_base = 0; y_base < projected; y_base += 32) {
      const unsigned y = y_base + lane;
      const bool act_y = y < projected;
      F128 initial = act_y ? checkpoint[y] : F128{0, 0};
      if (!binds && lift_raw && initial.lo) initial = lift(f16(a, 13), initial.lo);
      if (act_y) {
        for (unsigned w = 0; w < warp; ++w)
          initial = add(initial, scratch[span + w * projected + y]);
      }
      const F128 lat_me = act_y ? later[y] : F128{0, 0};
      const bool has_init = act_y && ((initial.lo | initial.hi) != 0);
#pragma unroll
      for (unsigned d = 0; d < corners; ++d) {
        const F128 lat_k = lane_f128(lat_me, sub_base + (k_lane ^ d));
        F128 prod = {0, 0};
        unsigned slot = 15u;
        if (has_init && (lat_k.lo | lat_k.hi)) {
          if (d == 3u) {
            opp_acc.add(initial, lat_k, mul.zero);
          } else {
            prod = mul(initial, lat_k);
            slot = slot2(k_lane, d);
          }
        }
        if (d < 3u) {
          accumulate_warp_slots(s_sums2[warp], slot, 9u, prod, below);
          __syncwarp();
        }
      }
    }
    __syncthreads();
  }

  F128 opp_v = opp_acc.reduce();
#pragma unroll
  for (unsigned offset = 16; offset; offset >>= 1) opp_v = add(opp_v, shuffle_xor(opp_v, offset));
  if (lane == 0) s_sums2[warp][7] = add(s_sums2[warp][7], opp_v);
  __syncthreads();
  finish_scan_moments<9, 9>(a, mul, &s_sums2[0][0], f16(a, 14) + uint64_t(blockIdx.x) * 32);
}

__device__ __forceinline__ F128 shfl_down_f128(F128 v, unsigned offset) {
  return {uint64_t(__shfl_down_sync(0xffffffffu, unsigned(v.lo), offset)) |
              (uint64_t(__shfl_down_sync(0xffffffffu, unsigned(v.lo >> 32), offset)) << 32),
          uint64_t(__shfl_down_sync(0xffffffffu, unsigned(v.hi), offset)) |
              (uint64_t(__shfl_down_sync(0xffffffffu, unsigned(v.hi >> 32), offset)) << 32)};
}

// 1-bit final-phase scan (`projected == 2`, `bit == 0`, `phase > 0`, 3 moments `[d0, d1, ex]`).
__global__ void __launch_bounds__(kBlockThreads, 2)
    scan_stripes1_fast(const __grid_constant__ AddressArgs ext, F128Mul mul) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  if (__syncthreads_or(history_failed(raw))) return;

  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const unsigned r_shift = a.x[2];
  const uint32_t* meta = meta_ptr(a);
  const uint32_t flags = meta[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool p_tab = (flags & kFlagProtTable) != 0;
  const bool occ = is_occupied(a);
  const bool prot_fallback = (a.x[20] != 0) && !p_tab;

  __shared__ F128 s_changes[kWarps][2];
  __shared__ F128 s_sums1[kWarps][3];
  F128 d0 = {0, 0}, d1 = {0, 0}, ex = {0, 0};
  F128 p0 = {0, 0}, p1 = {0, 0};
  auto accum_pair = [&](F128 v0, F128 v1, F128 u0, F128 u1) {
    if ((v0.lo | v0.hi) && (u0.lo | u0.hi)) d0 = add(d0, mul(v0, u0));
    if ((v1.lo | v1.hi) && (u1.lo | u1.hi)) d1 = add(d1, mul(v1, u1));
    if ((v0.lo | v0.hi) && (u1.lo | u1.hi)) ex = add(ex, mul(v0, u1));
    if ((v1.lo | v1.hi) && (u0.lo | u0.hi)) ex = add(ex, mul(v1, u0));
  };

  const uint64_t live = live_blocks(a);
  const uint64_t* records = records_mut(a);

  for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
    const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
    const unsigned rows = unsigned(end - start);
    const unsigned first = (rows * warp) / kWarps, last = (rows * (warp + 1)) / kWarps;
    F128 later0 = {0, 0}, later1 = {0, 0};
    F128 ch0 = {0, 0}, ch1 = {0, 0};

    for (unsigned step = (last - first + 31) / 32; step-- > 0;) {
      const unsigned pos = first + step * 32 + lane;
      const bool active = pos < last;
      const uint64_t row_idx = start + pos;
      const uint64_t rec = active ? records[row_idx] : 0;
      const uint64_t addr = active ? rec_addr(a, rec) : 0;
      const unsigned target = unsigned(addr >> r_shift) & 1u;
      const bool store = active && rec_store(rec);
      const F128 weight =
          active ? load_row_weight(ext, a, row_idx, rec, addr, w_mat, r_shift, 0, {1, 0}, mul)
                 : F128{0, 0};

      const F128 w0 = (active && target == 0) ? weight : F128{0, 0};
      const F128 w1 = (active && target == 1) ? weight : F128{0, 0};
      F128 s0 = w0, s1 = w1;
#pragma unroll
      for (unsigned off = 1; off < 32; off <<= 1) {
        const F128 hi0 = shfl_down_f128(s0, off);
        const F128 hi1 = shfl_down_f128(s1, off);
        if (lane + off < 32) {
          s0 = add(s0, hi0);
          s1 = add(s1, hi1);
        }
      }

      if (store) {
        const F128 delta = load_row_delta(ext, a, rec, addr, i_mat, r_shift, 0, {1, 0}, mul);
        if (delta.lo | delta.hi) {
          const F128 after0 = add(later0, add(s0, w0));
          const F128 after1 = add(later1, add(s1, w1));
          if (target == 0) {
            if (after0.lo | after0.hi) d0 = add(d0, mul(delta, after0));
            if (after1.lo | after1.hi) ex = add(ex, mul(delta, after1));
          } else {
            if (after1.lo | after1.hi) d1 = add(d1, mul(delta, after1));
            if (after0.lo | after0.hi) ex = add(ex, mul(delta, after0));
          }
        }
        if (target == 0) ch0 = add(ch0, delta);
        else ch1 = add(ch1, delta);
        if (prot_fallback && !(occ && (rec & TAGGED_ROW))) {
          const F128 pt = mul(delta16(a, rec), weight);
          if (target == 0) p0 = add(p0, pt);
          else p1 = add(p1, pt);
        }
      }

      later0 = add(later0, lane_f128(s0, 0));
      later1 = add(later1, lane_f128(s1, 0));
    }

#pragma unroll
    for (unsigned off = 16; off; off >>= 1) {
      ch0 = add(ch0, shuffle_xor(ch0, off));
      ch1 = add(ch1, shuffle_xor(ch1, off));
    }
    if (lane == 0) {
      s_changes[warp][0] = ch0;
      s_changes[warp][1] = ch1;
    }
    __syncthreads();

    if (lane == 0) {
      const F128* checkpoint = f16(a, 6) + b * 1024;
      F128 init0 = checkpoint[0], init1 = checkpoint[1];
      for (unsigned w = 0; w < warp; ++w) {
        init0 = add(init0, s_changes[w][0]);
        init1 = add(init1, s_changes[w][1]);
      }
      accum_pair(init0, init1, later0, later1);
    }
    __syncthreads();
  }

  if (a.x[20] != 0) {
    const F128 pm0 = protected_mask_16(a, 0);
    const F128 pm1 = protected_mask_16(a, 1);
    if (prot_fallback) accum_pair(p0, p1, pm0, pm1);
    if (p_tab && blockIdx.x == 0 && tid == 0) {
      const F128* prot_phase = ext.buf_inc + uint64_t(meta[1]);
      accum_pair(prot_phase[0], prot_phase[1], pm0, pm1);
    }
  }

#pragma unroll
  for (unsigned off = 16; off; off >>= 1) {
    d0 = add(d0, shuffle_xor(d0, off));
    d1 = add(d1, shuffle_xor(d1, off));
    ex = add(ex, shuffle_xor(ex, off));
  }
  if (lane == 0) {
    s_sums1[warp][0] = d0;
    s_sums1[warp][1] = d1;
    s_sums1[warp][2] = ex;
  }
  __syncthreads();
  finish_scan_moments<3, 3>(a, mul, &s_sums1[0][0], f16(a, 14) + uint64_t(blockIdx.x) * 32);
}

__device__ __forceinline__ void add_prot_slot(F128* s_sums, unsigned pack_bits, unsigned own,
                                              unsigned d, F128 product) {
  if (pack_bits == 4u) xor_f128(s_sums + slot4(own, d), product);
  else if (pack_bits == 3u) xor_f128(s_sums + slot3(own, d), product);
  else xor_f128(s_sums + slot2(own, d), product);
}

// Decoupled native protected-store settlement (runs only when `a.x[20] > 0`).
__global__ void protected_stores_fast(const __grid_constant__ AddressArgs ext, F128Mul mul,
                                      unsigned projected, unsigned pack_bits) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  if (__syncthreads_or(history_failed(raw))) return;

  const uint32_t* meta = meta_ptr(a);
  const uint32_t flags = meta[3];
  const bool w_mat = (flags & kFlagWeightsMat) != 0;
  const bool i_mat = (flags & kFlagIncMat) != 0;
  const bool p_tab = (flags & kFlagProtTable) != 0;
  const uint64_t groups = 1ull << (a.x[24] - a.x[0] - a.x[1]);
  if (p_tab && blockIdx.x >= groups) return;

  __shared__ F128 s_sums[81];
  __shared__ F128 s_buf[1024];
  const unsigned tid = threadIdx.x;
  const unsigned slots = pack_bits == 4u ? 81u : pack_bits == 3u ? 27u : 9u;
  const unsigned corners = 1u << pack_bits;
  if (tid < slots) s_sums[tid] = {0, 0};
  __syncthreads();

  auto settle_buf = [&](uint64_t group_key) {
    for (unsigned target = tid; target < projected; target += blockDim.x) {
      const F128 change = s_buf[target];
      if (change.lo | change.hi) {
        const unsigned own = target & (corners - 1u);
        const uint64_t base = group_key + target - own;
        for (unsigned d = 0; d < corners; ++d) {
          const F128 pm = protected_mask_16(a, base + (own ^ d));
          if (pm.lo | pm.hi) add_prot_slot(s_sums, pack_bits, own, d, mul(change, pm));
        }
      }
    }
  };

  if (p_tab) {
    const unsigned phase_cells = 1u << a.x[1];
    const unsigned binds = a.x[7];
    const bool keep_bound = projected > corners;
    F128* prot_phase = ext.buf_inc + uint64_t(meta[1]);
    for (uint64_t g = blockIdx.x; g < groups; g += gridDim.x) {
      F128* g_prot = prot_phase + g * phase_cells;
      for (unsigned target = tid; target < projected; target += blockDim.x) {
        s_buf[target] =
            binds ? bind_cells_16(g_prot + (target << binds), f16(a, 11), binds, mul, false,
                                  nullptr)
                  : g_prot[target];
      }
      __syncthreads();
      if (binds && keep_bound) {
        for (unsigned target = tid; target < projected; target += blockDim.x)
          g_prot[target] = s_buf[target];
      }
      settle_buf(g * projected);
      __syncthreads();
    }
  } else {
    extern __shared__ F128 bit_eq[];
    build_bit_eq(ext.stage.controls, a, mul, bit_eq);
    const uint64_t live = live_blocks(a);
    const uint64_t* records = records_mut(a);
    const unsigned phase_start = a.x[0], r_shift = a.x[2];
    const unsigned bit = r_shift - phase_start;
    const unsigned bit_mask = (1u << bit) - 1u;
    const unsigned proj_mask = projected - 1u;
    const F128* ctrl = f16(a, 10) + a.x[19];
    const bool occ = is_occupied(a);

    for (uint64_t b = blockIdx.x; b < live; b += gridDim.x) {
      const uint64_t g = u64(a, 4)[3 * b + 2];
      const uint64_t group_key = g * projected;
      bool active_group = false;
      const F128 pm0 = protected_mask_16(a, group_key);
      if (pm0.lo | pm0.hi) {
        active_group = true;
      } else {
        const uint64_t group_end = group_key + projected;
        for (unsigned k = 0; k < a.x[20]; ++k) {
          const uint64_t high = ctrl[1 + 2 * k].lo;
          if (high >= group_key && high < group_end) {
            active_group = true;
            break;
          }
        }
      }
      if (!active_group) continue;

      for (unsigned cell = tid; cell < projected; cell += blockDim.x) s_buf[cell] = {0, 0};
      __syncthreads();
      const uint64_t start = u64(a, 4)[3 * b], end = u64(a, 4)[3 * b + 1];
      for (uint64_t i = start + tid; i < end; i += blockDim.x) {
        const uint64_t rec = records[i];
        if (!rec_store(rec) || (occ && (rec & TAGGED_ROW))) continue;
        const uint64_t addr = rec_addr(a, rec);
        const unsigned target = unsigned(addr >> r_shift) & proj_mask;
        const F128 inc = (phase_start == 0 && i_mat) ? ext.buf_inc[rec_ref(rec)] : delta16(a, rec);
        const F128 beq = bit ? bit_eq[(addr >> phase_start) & bit_mask] : F128{1, 0};
        const F128 weight = load_row_weight(ext, a, i, rec, addr, w_mat, r_shift, bit, beq, mul);
        const F128 term = mul(inc, weight);
        if (term.lo | term.hi) xor_f128(s_buf + target, term);
      }
      __syncthreads();
      settle_buf(group_key);
      __syncthreads();
    }
  }

  __syncthreads();
  if (tid < slots) {
    const F128 v = s_sums[tid];
    if (v.lo | v.hi) xor_f128(f16(a, 14) + tid, v);
  }
}

__global__ void port_writes_only_fast(const __grid_constant__ RamArgs a,
                                      const __grid_constant__ RawHistory raw, F128Mul mul) {
  if (__syncthreads_or(history_failed(raw))) return;
  F128 pw[4] = {};
  protected_port_writes_16(a, mul, pw);
  block_reduce<4>(pw);
  if (threadIdx.x == 0) {
    F128* out = f16(a, 14) + uint64_t(blockIdx.x) * 32;
#pragma unroll
    for (unsigned i = 0; i < 4; ++i) out[i] = pw[i];
  }
}

static int run_pass2(const RamArgs& a, unsigned grid, uint32_t top_buckets, cudaStream_t stream) {
  msd_pass2_counts<<<grid, kBlockThreads, 0, stream>>>(a, top_buckets);
  if (cudaError_t e = cudaGetLastError(); e != cudaSuccess) return int(e);
  if (int e = resident_ram(stream, msd_pass2_prefix, 1024u, a, top_buckets)) return e;
  msd_pass2_scatter<<<grid, kBlockThreads, 0, stream>>>(a, top_buckets);
  return int(cudaGetLastError());
}

static int launch_address(const AddressArgs& ext, uint32_t kind, cudaStream_t stream) {
  const auto& a = ext.stage.args;
  const auto& raw = ext.stage.raw;
  const auto& controls = ext.stage.controls;
  const uint32_t bits = a.x[24], phase = a.x[0], width = a.x[1], bound = a.x[2];
  const bool occ = is_occupied(a);
  const bool has_indexed = raw.families.count != 0 || raw.families.groups != 0 ||
                           raw.families.fault != nullptr || raw.records != 0 ||
                           raw.directory != nullptr || raw.occurrences != nullptr ||
                           raw.writers != nullptr;
  const bool missing_scratch = !ext.buf_w0 || !ext.buf_w1 || !ext.buf_inc || ext.cap_w0 == 0 ||
                               ext.cap_w1 == 0 || ext.cap_inc == 0;
  if (has_indexed || missing_scratch || a.x[31] != 0 || !raw.status ||
      bool(raw.native_old) != bool(raw.native_inc) || (occ && raw.native_old != 0) ||
      a.x[22] > 1 || (a.x[22] && (!occ || !a.p[17])) || bits < 2 || bits > 30 || phase >= bits ||
      width < 1 || (width == 1 && (phase == 0 || phase + 1 != bits)) || width > 10 ||
      width > bits - phase ||
      bound < phase || bound >= phase + width || a.x[9] == 0 || a.x[9] > kMaxBlocks ||
      a.x[9] > a.n[6] / 32 || a.x[7] > 3 || a.x[7] > bound - phase ||
      controls.address_bits != bits || controls.phase != phase || controls.round != bound ||
      controls.recent != a.x[7] || reinterpret_cast<uint64_t>(controls.q) != a.ports.q)
    return int(cudaErrorInvalidValue);

  const F128Mul m = multiplier();
  const unsigned grid = a.x[9];

  if (kind == 0) {
    if (bound != 0) return int(cudaErrorInvalidValue);
    const uint32_t top_shift = bits > 20 ? 20u : (bits > 10 ? 10u : 0u);
    const uint32_t top_buckets = top_shift ? (1u << (bits - top_shift)) : 1u;
    const size_t hist_smem = top_buckets > 1 ? size_t(kWarps) * top_buckets * sizeof(uint32_t) : 0;
    msd_entries_stage<<<grid, kBlockThreads, hist_smem, stream>>>(a, raw, m, top_shift,
                                                                  top_buckets);
    if (cudaError_t e = cudaGetLastError(); e != cudaSuccess) return int(e);
    const uint32_t write_pass2 = bits > 20 ? 1u : 0u;
    if (int e = resident_ram(stream, msd_entries_prefix, top_buckets, a, top_buckets, write_pass2))
      return e;
    if (bits <= 10) {
      msd_copy_records<<<grid, kBlockThreads, 0, stream>>>(a);
      return int(cudaGetLastError());
    }
    msd_scatter_pass1<<<grid, kBlockThreads, hist_smem, stream>>>(a, top_shift, top_buckets);
    if (cudaError_t e = cudaGetLastError(); e != cudaSuccess) return int(e);
    if (bits > 20) return run_pass2(a, grid, top_buckets, stream);
    return int(cudaSuccess);
  }

  if (kind == 1) {
    if (bound != phase || !controls.phase_eq ||
        reinterpret_cast<uint64_t>(controls.phase_eq) != a.p[10])
      return int(cudaErrorInvalidValue);
    for (unsigned bit = 0; bit < controls.phase; ++bit)
      if (!controls.draws[bit]) return int(cudaErrorInvalidValue);
    if (int e = resident_ram(stream, phase_blocks_fast, grid, ext, m)) return e;
    deltas_materialize<<<grid, kBlockThreads, 0, stream>>>(ext, m);
    if (cudaError_t e = cudaGetLastError(); e != cudaSuccess) return int(e);
    return resident_ram(stream, phase_checkpoints_fast, grid, a, raw, m);
  }

  if (kind == 2) {
    const unsigned pack_bits = a.x[3] + 1u;
    const unsigned projected = 1u << (phase + width - bound);
    const unsigned bit = bound - phase;
    if (pack_bits < 1u || pack_bits > 4u || bound + pack_bits > phase + width)
      return int(cudaErrorInvalidValue);
    if (raw.native_old && bound == 0) {
      validate_history_fast<<<grid, kBlockThreads, 0, stream>>>(a, raw);
      if (cudaError_t e = cudaGetLastError(); e != cudaSuccess) return int(e);
    }
    if (pack_bits == 1u) {
      if (projected != 2u || bit != 0 || phase == 0 || phase + 1 != bits || a.x[7] != 0)
        return int(cudaErrorInvalidValue);
      scan_stripes1_fast<<<grid, kBlockThreads, 0, stream>>>(ext, m);
      return int(cudaGetLastError());
    }
    if (pack_bits == 4u) {
      if (projected != 16u || bit > 6u || grid < 3u) return int(cudaErrorInvalidValue);
      const unsigned grid4 = (32u * grid) / 96u;
      scan_stripes4_fast<<<grid4, kBlockThreads, 0, stream>>>(ext, m);
    } else if (pack_bits == 3u && projected >= 256u) {
      if (bit != 0 || a.x[7] != 0) return int(cudaErrorInvalidValue);
      const size_t smem = size_t(projected) * (sizeof(F128) + sizeof(uint64_t)) +
                          size_t(kBlockThreads) * sizeof(F128) +
                          size_t(kWarps) * 27 * sizeof(F128);
      scan_cta3<<<grid, kBlockThreads, smem, stream>>>(ext, m, projected);
    } else if (pack_bits == 3u) {
      if (projected > 128u || projected < 8u || bit > 7u) return int(cudaErrorInvalidValue);
      const size_t smem = size_t(kWarps) * (2 * size_t(projected) + 27) * sizeof(F128);
      scan_stripes3_fast<<<grid, kBlockThreads, smem, stream>>>(ext, m, projected);
    } else {
      if (projected > 64u || projected < 4u || bit > 8u) return int(cudaErrorInvalidValue);
      const size_t smem = (2 * size_t(kWarps) * projected + (size_t(1) << bit)) * sizeof(F128) +
                          size_t(kWarps) * projected * sizeof(uint32_t);
      scan_stripes2_fast<<<grid, kBlockThreads, smem, stream>>>(ext, m, projected);
    }
    if (cudaError_t e = cudaGetLastError(); e != cudaSuccess) return int(e);

    if (a.x[20] != 0) {
      const size_t prot_smem = (size_t(1) << bit) * sizeof(F128);
      protected_stores_fast<<<grid, kBlockThreads, prot_smem, stream>>>(ext, m, projected,
                                                                        pack_bits);
      return int(cudaGetLastError());
    }
    return int(cudaSuccess);
  }

  if (kind == 3) {
    if (!occ || a.x[3] != 0 || a.x[7] != 0) return int(cudaErrorInvalidValue);
    port_writes_only_fast<<<grid, kBlockThreads, 0, stream>>>(a, raw, m);
    return int(cudaGetLastError());
  }

  return int(cudaErrorInvalidValue);
}

}  // namespace bjg::ram_address

extern "C" int bjg_ram_address(const bjg::ram_address::AddressArgs* ext, uint32_t kind,
                               void* stream) {
  if (!ext) return int(cudaErrorInvalidValue);
  return bjg::ram_address::launch_address(*ext, kind, cudaStream_t(stream));
}
