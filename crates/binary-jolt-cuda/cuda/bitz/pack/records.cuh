#pragma once
#include "device_trace_records_generated.cuh"

static constexpr unsigned M_RECORD_TILE = 256;
static constexpr unsigned M_RECORD_CLASSES = 13;

struct MRecordsLaunch {
  U class_table;
  U indices;
  U rs1;
  U rs2;
  U rd_pre;
  U inc;
  U slab;
  U tiles;
  U status;
  U failure_latch;
  U trace_rows;
  U active_rows;
  U lanes;
  U slab_bytes;
  U class_table_len;
  U refs_offset;
  U advice_offset;
  U total_records;
  U catalog_map;
  uint32_t phase;
  uint32_t failure_bit;
  U logical_offsets[M_RECORD_CLASSES];
  U pointer_offsets[M_RECORD_CLASSES];
  U spans[M_RECORD_CLASSES];
};
static_assert(sizeof(MRecordsLaunch) == 472, "MRecordsLaunch ABI");

DEVICE_TRACE_FN void m_record_error(const MRecordsLaunch& a, U code) {
  atomicOr(reinterpret_cast<unsigned long long*>(a.status), code);
  if (a.failure_latch) atomicOr(reinterpret_cast<uint32_t*>(a.failure_latch), a.failure_bit);
}

DEVICE_TRACE_FN unsigned m_record_class(const MRecordsLaunch& a, U row) {
  U index = U(reinterpret_cast<const uint32_t*>(a.indices)[row]);
  if (index >= a.class_table_len) {
    m_record_error(a, 1);
    return M_RECORD_CLASSES;
  }
  unsigned kind = reinterpret_cast<const uint8_t*>(a.class_table)[index];
  if (kind > M_RECORD_CLASSES) {
    m_record_error(a, 2);
    return M_RECORD_CLASSES;
  }
  return kind ? kind - 1 : M_RECORD_CLASSES;
}

DEVICE_TRACE_FN void m_record_prefix(const MRecordsLaunch& a, unsigned kind) {
  U* tiles = reinterpret_cast<U*>(a.tiles);
  U total = 0;
  for (U tile = 0; tile < a.lanes; ++tile) {
    U count = tiles[M_RECORD_CLASSES * tile + kind];
    tiles[M_RECORD_CLASSES * tile + kind] = total;
    if (count > a.active_rows - total) {
      m_record_error(a, 4);
      count = 0;
    }
    total += count;
  }
  if (total != uint32_t(a.spans[kind])) m_record_error(a, 32);
  unsigned catalog = unsigned((a.catalog_map >> (4 * kind)) & 15);
  if (catalog >= M_RECORD_CLASSES) {
    m_record_error(a, 8);
  } else {
    reinterpret_cast<U*>(a.status)[1 + catalog] = total;
  }
}

DEVICE_TRACE_FN void m_record_write(const MRecordsLaunch& a, U row, unsigned kind, U ordinal) {
  U span = a.spans[kind];
  U count = uint32_t(span);
  U first = span >> 32;
  U logical = a.logical_offsets[kind];
  U pointers = a.pointer_offsets[kind];
  unsigned stride = device_trace_record_stride(kind);
  if (ordinal >= count || first + ordinal >= a.total_records || logical > a.slab_bytes ||
      pointers > a.slab_bytes || count > (a.slab_bytes - logical) / stride ||
      count > (a.slab_bytes - pointers) / sizeof(uint32_t)) {
    m_record_error(a, 16);
    return;
  }
  U rs1 = reinterpret_cast<const U*>(a.rs1)[row];
  U rs2 = reinterpret_cast<const U*>(a.rs2)[row];
  U rd_pre = reinterpret_cast<const U*>(a.rd_pre)[row];
  U rd = rd_pre ^ reinterpret_cast<const U*>(a.inc)[row];
  auto record = binary_jolt_m::encode(kind, rs1, rs2);
  uint8_t* out = reinterpret_cast<uint8_t*>(a.slab);
  device_trace_record_pack(kind, rs1, rs2, rd, record, out + logical + ordinal * stride);
  reinterpret_cast<uint32_t*>(out + pointers)[ordinal] = uint32_t(row);
  reinterpret_cast<uint32_t*>(out + a.refs_offset)[row] = uint32_t(first + ordinal + 1);
  reinterpret_cast<U*>(out + a.advice_offset)[first + ordinal] = record.advice;
  if (ordinal == 0) {
    U end = logical + count * stride;
    for (U byte = end; byte < pointers; ++byte) out[byte] = 0;
    end = pointers + count * sizeof(uint32_t);
    U padded = (end + 15) & ~U(15);
    if (padded > a.slab_bytes) padded = a.slab_bytes;
    for (U byte = end; byte < padded; ++byte) out[byte] = 0;
  }
}

DEVICE_TRACE_FN void m_record_absent(const MRecordsLaunch& a, U row) {
  reinterpret_cast<uint32_t*>(reinterpret_cast<uint8_t*>(a.slab) + a.refs_offset)[row] = 0;
}

DEVICE_TRACE_FN void m_record_clear_advice_padding(const MRecordsLaunch& a) {
  uint8_t* out = reinterpret_cast<uint8_t*>(a.slab);
  for (U byte = a.refs_offset + a.trace_rows * sizeof(uint32_t); byte < a.advice_offset; ++byte) {
    out[byte] = 0;
  }
}

__global__ void m_records_census(MRecordsLaunch a) {
  __shared__ unsigned counts[M_RECORD_CLASSES];
  unsigned thread = threadIdx.x;
  if (thread < M_RECORD_CLASSES) counts[thread] = 0;
  __syncthreads();
  U row = U(blockIdx.x) * M_RECORD_TILE + thread;
  if (row < a.active_rows) {
    unsigned kind = m_record_class(a, row);
    if (kind < M_RECORD_CLASSES) atomicAdd(counts + kind, 1);
  }
  __syncthreads();
  if (thread < M_RECORD_CLASSES) {
    reinterpret_cast<U*>(a.tiles)[M_RECORD_CLASSES * U(blockIdx.x) + thread] = counts[thread];
  }
}

// One block per class. Each thread sums a contiguous run of tiles, the block
// scans the run sums, and each thread then writes its run's exclusive offsets.
// Counts are nonnegative, so some running total exceeds `active_rows` exactly
// when the class total does, which is the serial prefix's error condition.
static constexpr unsigned M_RECORD_SCAN_THREADS = 1024;
__global__ void __launch_bounds__(M_RECORD_SCAN_THREADS)
m_records_prefix(MRecordsLaunch a) {
  __shared__ U warp_totals[M_RECORD_SCAN_THREADS / 32];
  const unsigned kind = blockIdx.x, thread = threadIdx.x, lane = thread & 31, warp = thread >> 5;
  U* tiles = reinterpret_cast<U*>(a.tiles);
  const U run = (a.lanes + blockDim.x - 1) / blockDim.x;
  const U begin = U(thread) * run < a.lanes ? U(thread) * run : a.lanes;
  const U end = a.lanes - begin < run ? a.lanes : begin + run;
  U sum = 0;
  for (U tile = begin; tile < end; ++tile) sum += tiles[M_RECORD_CLASSES * tile + kind];
  U inclusive = sum;
  for (unsigned offset = 1; offset < 32; offset <<= 1) {
    U value = __shfl_up_sync(0xffffffff, inclusive, offset);
    if (lane >= offset) inclusive += value;
  }
  if (lane == 31) warp_totals[warp] = inclusive;
  __syncthreads();
  if (warp == 0) {
    U total = warp_totals[lane], scanned = total;
    for (unsigned offset = 1; offset < 32; offset <<= 1) {
      U value = __shfl_up_sync(0xffffffff, scanned, offset);
      if (lane >= offset) scanned += value;
    }
    warp_totals[lane] = scanned - total;
  }
  __syncthreads();
  U total = warp_totals[warp] + inclusive - sum;
  for (U tile = begin; tile < end; ++tile) {
    U count = tiles[M_RECORD_CLASSES * tile + kind];
    tiles[M_RECORD_CLASSES * tile + kind] = total;
    total += count;
  }
  if (thread != blockDim.x - 1) return;
  if (total > a.active_rows) m_record_error(a, 4);
  if (total != uint32_t(a.spans[kind])) m_record_error(a, 32);
  unsigned catalog = unsigned((a.catalog_map >> (4 * kind)) & 15);
  if (catalog >= M_RECORD_CLASSES) {
    m_record_error(a, 8);
  } else {
    reinterpret_cast<U*>(a.status)[1 + catalog] = total;
  }
}

__global__ void m_records_scatter(MRecordsLaunch a) {
  __shared__ unsigned counts[8 * M_RECORD_CLASSES];
  unsigned thread = threadIdx.x, lane = thread & 31, warp = thread >> 5;
  U row = U(blockIdx.x) * M_RECORD_TILE + thread;
  unsigned kind = row < a.active_rows ? m_record_class(a, row) : M_RECORD_CLASSES;
  unsigned same = 0;
  for (unsigned candidate = 0; candidate < M_RECORD_CLASSES; ++candidate) {
    unsigned votes = __ballot_sync(0xffffffff, kind == candidate);
    if (lane == 0) counts[M_RECORD_CLASSES * warp + candidate] = __popc(votes);
    if (kind == candidate) same = votes;
  }
  __syncthreads();
  if (kind < M_RECORD_CLASSES) {
    U rank = __popc(same & ((unsigned(1) << lane) - 1));
    for (unsigned preceding = 0; preceding < warp; ++preceding) {
      rank += counts[M_RECORD_CLASSES * preceding + kind];
    }
    U ordinal = reinterpret_cast<const U*>(a.tiles)[M_RECORD_CLASSES * U(blockIdx.x) + kind] + rank;
    m_record_write(a, row, kind, ordinal);
  } else if (row < a.trace_rows) {
    m_record_absent(a, row);
  }
  if (row == 0) m_record_clear_advice_padding(a);
}

extern "C" int binary_jolt_m_records_launch(const MRecordsLaunch* a, void* stream) {
  auto cuda_stream = reinterpret_cast<cudaStream_t>(stream);
  if (a->phase == 0) {
    auto error = cudaMemsetAsync(reinterpret_cast<void*>(a->status), 0,
                                 (1 + M_RECORD_CLASSES) * sizeof(U), cuda_stream);
    if (error != cudaSuccess) return int(error);
    m_records_census<<<unsigned(a->lanes), M_RECORD_TILE, 0, cuda_stream>>>(*a);
  } else if (a->phase == 1) {
    m_records_prefix<<<M_RECORD_CLASSES, M_RECORD_SCAN_THREADS, 0, cuda_stream>>>(*a);
  } else if (a->phase == 2) {
    m_records_scatter<<<unsigned((a->trace_rows + M_RECORD_TILE - 1) / M_RECORD_TILE),
                        M_RECORD_TILE, 0, cuda_stream>>>(*a);
  } else {
    return int(cudaErrorInvalidValue);
  }
  return int(cudaGetLastError());
}
