#pragma once

#include "reduce.cuh"

namespace bjg {

constexpr uint32_t kHostedEndpointBlocks = 128;
constexpr uint32_t kHostedMaxRounds = 31;
constexpr uint32_t kHostedDecoded = 5;
constexpr uint32_t kHostedLift = 1 << 8;
constexpr uint32_t kHostedEmbed = 1 << 9;
constexpr uint32_t kHostedBucketed = 1 << 10;
constexpr uint32_t kHostedBucketLog = 8;

enum class HostedProjection : uint32_t {
  Word = 1,
  Bit = 2,
  Affine = 3,
  Fetched = 4,
  Position = 5,
  OneHot = 6,
  SparseWord = 7,
  Weighted = 8,
  SourceEndpoint = 9,
  DenseWeight = 10,
  UnitWeights = 11,
  CoverageMask = 12,
  SplitEq = 13,
  Zero = 14,
  WeightEndpoint = 15,
  StraddleCode = 16,
  StraddleAddress = 17,
  ConstOne = 18,
  Projected = 20,
  ProjectedGather = 21,
};

enum class HostedRelation : uint32_t {
  Link = 0,
  // Degree-2 quadratic straddle and port links sharing factored split-eq weights.
  Straddle = 1,
  PortLink = 2,
  Carryless = 3,
  Projected = 4,
};

struct RcHostedTrace {
  uint64_t words[kMaxWords];
  uint64_t index, rows, cycles, prefix, fetched;
};

struct RcHostedRound {
  RcHostedTrace trace;
  uint64_t input, work, read, write, read_stride, write_stride, out, coefficient;
  uint64_t draws[kHostedDecoded], pairs;
  uint32_t columns, decoded, bound, blocks, degree;
  HostedRelation relation;
};

struct RcHostedEndpoint {
  RcHostedTrace trace;
  uint64_t input, work, cache, equality, bank, stride;
  uint64_t draws[kHostedMaxRounds];
  uint32_t log_t, wire_fields, cached;
  HostedRelation relation;
};

struct RcHostedCopy {
  uint64_t work, out;
  uint32_t count, first, offset, total;
};

static_assert(sizeof(RcHostedRound) == sizeof(RcHostedTrace) + (9 + kHostedDecoded) * 8 + 6 * 4);
static_assert(sizeof(RcHostedEndpoint) == sizeof(RcHostedTrace) + (6 + kHostedMaxRounds) * 8 + 4 * 4);
static_assert(sizeof(RcHostedCopy) == 2 * 8 + 4 * 4);

__device__ __forceinline__ uint64_t rc_hosted_word(const RcHostedTrace& trace, uint32_t word, uint64_t cycle) {
  return reinterpret_cast<const uint64_t*>(trace.words[word])[cycle];
}

__device__ __forceinline__ const uint64_t* rc_hosted_row_raw(uint64_t rows, uint64_t cycles,
                                                             uint32_t col, uint64_t cycle) {
  return reinterpret_cast<const uint64_t*>(rows) + ((col / 256) * cycles + cycle) * 4;
}

__device__ __forceinline__ uint64_t rc_hosted_bit(const RcHostedTrace& trace, uint32_t col, uint64_t cycle) {
  return (rc_hosted_row_raw(trace.rows, trace.cycles, col, cycle)[(col % 256) / 64] >> (col % 64)) & 1;
}

__device__ __forceinline__ uint64_t rc_hosted_stored_raw(uint64_t rows, uint64_t cycles, uint32_t col,
                                                         uint32_t width, uint64_t cycle) {
  const uint64_t* row = rc_hosted_row_raw(rows, cycles, col, cycle);
  const uint32_t word = (col % 256) / 64, offset = col % 64;
  const uint64_t lo = row[word] >> offset;
  const uint64_t hi = offset + width > 64 ? row[word + 1] << (64 - offset) : 0;
  return (lo | hi) & ((uint64_t(1) << width) - 1);
}

__device__ __forceinline__ uint32_t rc_hosted_index(uint64_t image, F128 descriptor, uint32_t at) {
  return reinterpret_cast<const uint32_t*>(image)[4ull * uint32_t(descriptor.hi) + at];
}

template <bool Carryless> __device__ __forceinline__
F128 rc_hosted_weight(uint64_t image, F128 descriptor, uint32_t at, F128Mul mul) {
  if constexpr (!Carryless) return load(image, uint32_t(descriptor.hi >> 32) + at);
  const uint64_t base = descriptor.hi >> 32;
  // Both the packed flavour and the equality factors use the compact record rank.
  const F128 meta = load(image, base);
  const uint32_t bits = uint32_t(meta.lo);
  const uint64_t split = uint64_t(1) << bits;
  const F128 packed = load(image, (meta.lo >> 32) + (at >> 6));
  const uint64_t half = (at & 32) ? packed.hi : packed.lo;
  const uint32_t flavour = (half >> (2 * (at & 31))) & 3;
  const F128 coefficient = load(image, base + 1 + flavour);
  if (is_zero(coefficient)) return coefficient;
  const F128 eq = mul(load(image, meta.hi + (at & (split - 1))),
                      load(image, meta.hi + split + (at >> bits)));
  return mul(coefficient, eq);
}

template <bool Weighted> __device__ __forceinline__
uint64_t rc_hosted_cycle(uint64_t image, F128 desc, uint32_t at) {
  return Weighted ? rc_hosted_index(image, desc, at) : load(image, desc.hi + at).lo;
}

struct RcHostedRange {
  uint32_t first, end;
};

// A decoded pair lies wholly inside one bucket: its width is an aligned power
// of two, at most 2 << kHostedDecoded.
static_assert(kHostedDecoded + 1 <= kHostedBucketLog);

template <bool Weighted> __device__ __forceinline__
RcHostedRange rc_hosted_range(uint64_t image, F128 desc, uint64_t cycle) {
  const uint32_t count = uint32_t(desc.lo >> 32);
  uint32_t begin = 0, limit = count;
  if (desc.lo & kHostedBucketed) {
    const uint64_t offset = Weighted ? uint32_t(desc.hi) + (uint64_t(count) + 3) / 4 : desc.hi + count;
    const auto* buckets = reinterpret_cast<const uint32_t*>(image) + 4 * offset;
    const uint64_t bucket = cycle >> kHostedBucketLog;
    begin = buckets[bucket];
    limit = buckets[bucket + 1];
  } else if (!count || rc_hosted_cycle<Weighted>(image, desc, count - 1) < cycle) {
    return {count, count};
  }
  uint32_t end = limit;
  while (begin < end) {
    const uint32_t mid = begin + (end - begin) / 2;
    const uint64_t index = rc_hosted_cycle<Weighted>(image, desc, mid);
    if (index < cycle) begin = mid + 1;
    else end = mid;
  }
  return {begin, limit};
}

__device__ __forceinline__ bool rc_hosted_is_native_trace(HostedProjection kind) {
  switch (kind) {
    case HostedProjection::Word:
    case HostedProjection::Bit:
    case HostedProjection::Affine:
    case HostedProjection::Fetched:
    case HostedProjection::Position:
    case HostedProjection::OneHot:
    case HostedProjection::StraddleCode:
    case HostedProjection::StraddleAddress:
      return true;
    default:
      return false;
  }
}

__device__ __forceinline__ F128 rc_hosted_embed(uint64_t image, F128 descriptor, uint64_t word,
                                                const F128* s_nibble = nullptr) {
  if (descriptor.lo & kHostedEmbed) return F128{word & 1, 0};
  if (!(descriptor.lo & kHostedLift)) return F128{word, 0};
  if (word == 0) return F128{0, 0};
  if (s_nibble != nullptr) return rc_lift_nibble(s_nibble, word);
  F128 out = {0, 0};
  for (int b = 0; b < 8 && word != 0; ++b, word >>= 8) {
    out = f128_add(out, load(image, 3 + 256 * b + (word & 255)));
  }
  return out;
}

__device__ __forceinline__ F128 rc_hosted_project_slow_impl(uint64_t trace_index,
                                                            uint64_t trace_rows,
                                                            uint64_t trace_cycles, uint64_t image,
                                                            F128 descriptor, uint64_t cycle,
                                                            F128Mul mul, const F128* s_nibble) {
  const uint32_t param = uint32_t(descriptor.lo >> 32);
  uint64_t word = 0;
  switch (static_cast<HostedProjection>(descriptor.lo & 255)) {
    case HostedProjection::Position:
    case HostedProjection::OneHot: {
      uint64_t stored = rc_hosted_stored_raw(trace_rows, trace_cycles, param, uint32_t(descriptor.hi), cycle);
      if (static_cast<HostedProjection>(descriptor.lo & 255) == HostedProjection::OneHot) {
        word = (stored << 1) | (1 ^ (__popcll(stored) & 1));
      } else {
        while (stored) {
          word ^= uint64_t(__ffsll(stored));
          stored &= stored - 1;
        }
      }
      break;
    }
    case HostedProjection::SparseWord: {
      const RcHostedRange range = rc_hosted_range<false>(image, descriptor, cycle);
      if (range.first < range.end) {
        const F128 entry = load(image, descriptor.hi + range.first);
        if (entry.lo == cycle) word = entry.hi;
      }
      break;
    }
    case HostedProjection::CoverageMask: {
      const F128 packed = load(image, descriptor.hi + (cycle >> 4));
      const uint64_t half = (cycle & 8) ? packed.hi : packed.lo;
      word = (half >> (8 * (cycle & 7) + param)) & 1;
      break;
    }
    case HostedProjection::SplitEq: {
      const uint64_t split = uint64_t(1) << param;
      return mul(load(image, descriptor.hi + (cycle & (split - 1))),
                 load(image, descriptor.hi + split + (cycle >> param)));
    }
    case HostedProjection::StraddleCode: {
      const uint32_t row = reinterpret_cast<const uint32_t*>(trace_index)[cycle];
      if (row < load(image, 2).hi) {
        word = reinterpret_cast<const uint8_t*>(image + 16 * descriptor.hi)[row];
      }
      break;
    }
    case HostedProjection::StraddleAddress: {
      const auto* spec = reinterpret_cast<const uint32_t*>(image + 16 * descriptor.hi);
      auto decode_chunk = [&](uint32_t chunk) {
        const uint32_t col = chunk & 0xffffu, bits = chunk >> 16;
        uint64_t stored = rc_hosted_stored_raw(trace_rows, trace_cycles, col, (1u << bits) - 1, cycle);
        uint64_t value = 0;
        while (stored) {
          value ^= uint64_t(__ffsll(stored));
          stored &= stored - 1;
        }
        return value;
      };
      const uint64_t pos = decode_chunk(spec[0]);
      const uint32_t count = spec[1];
      uint64_t index = 0;
      uint32_t shift = 0;
      for (uint32_t c = 0; c < count; ++c) {
        const uint32_t chunk = spec[2 + c];
        index |= decode_chunk(chunk) << shift;
        shift += chunk >> 16;
      }
      word = (index << 3) ^ (pos & 7);
      break;
    }
    default:
      return F128{0, 0};
  }
  return rc_hosted_embed(image, descriptor, word, s_nibble);
}

__device__ __noinline__ F128 rc_hosted_project_slow(const uint64_t* s_trace, uint64_t image,
                                                    F128 descriptor, uint64_t cycle, F128Mul mul,
                                                    const F128* s_nibble) {
  return rc_hosted_project_slow_impl(s_trace[0], s_trace[1], s_trace[2], image, descriptor, cycle,
                                     mul, s_nibble);
}

template <bool InlineSlow = false>
__device__ __forceinline__ F128 rc_hosted_project(const RcHostedTrace& trace, uint64_t image,
                                                  F128 descriptor, uint64_t cycle, F128Mul mul,
                                                  const F128* s_nibble = nullptr,
                                                  const uint64_t* s_trace = nullptr) {
  const uint32_t param = uint32_t(descriptor.lo >> 32);
  uint64_t word = 0;
  switch (static_cast<HostedProjection>(descriptor.lo & 255)) {
    case HostedProjection::Word:
      word = rc_hosted_word(trace, param, cycle);
      break;
    case HostedProjection::Bit:
      word = rc_hosted_bit(trace, param, cycle);
      break;
    case HostedProjection::Affine: {
      const uint32_t read = uint32_t(descriptor.hi >> 1);
      const uint64_t value = (descriptor.hi & 1)
          ? uint64_t(0) - rc_hosted_bit(trace, read, cycle) : rc_hosted_word(trace, read, cycle);
      word = rc_hosted_word(trace, param, cycle) ^ value;
      break;
    }
    case HostedProjection::Fetched: {
      const uint32_t row = reinterpret_cast<const uint32_t*>(trace.index)[cycle];
      if (row < load(image, 2).hi) {
        const F128 source = load(trace.fetched, row);
        word = param == 0 ? source.lo : (source.hi >> (param - 1)) & 1;
      }
      break;
    }
    case HostedProjection::ConstOne:
      word = 1;
      break;
    case HostedProjection::Weighted:
    case HostedProjection::SourceEndpoint:
    case HostedProjection::WeightEndpoint:
    case HostedProjection::DenseWeight:
    case HostedProjection::Projected:
    case HostedProjection::ProjectedGather:
    case HostedProjection::UnitWeights:
    case HostedProjection::Zero:
      return F128{0, 0};
    default:
      if constexpr (InlineSlow) {
        return rc_hosted_project_slow_impl(trace.index, trace.rows, trace.cycles, image, descriptor,
                                           cycle, mul, s_nibble);
      } else {
        return rc_hosted_project_slow(s_trace, image, descriptor, cycle, mul, s_nibble);
      }
  }
  return rc_hosted_embed(image, descriptor, word, s_nibble);
}

template <bool Weighted, bool Carryless = false> __device__ __forceinline__
void rc_hosted_sparse_pair(uint64_t image, F128 desc, RcHostedRange range,
                           uint64_t first, uint64_t width, const F128* equality,
                           F128& lo, F128& hi, F128Mul mul, const F128* s_nibble = nullptr) {
  for (uint32_t i = range.first; i < range.end; ++i) {
    const F128 record = Weighted ? F128{rc_hosted_index(image, desc, i), 0} : load(image, desc.hi + i);
    const uint64_t offset = record.lo - first;
    if (offset >= 2 * width) break;
    const F128 value = Weighted ? rc_hosted_weight<Carryless>(image, desc, i, mul)
                                : rc_hosted_embed(image, desc, record.hi, s_nibble);
    F128& half = offset < width ? lo : hi;
    const F128 term = width == 1 ? value : mul(equality[offset & (width - 1)], value);
    half = f128_add(half, term);
  }
}

template <bool Carryless> __device__ __forceinline__
void rc_hosted_project_pair(const RcHostedRound& a, F128 desc,
                            uint64_t first, uint64_t width, const F128* equality,
                            F128& lo, F128& hi, F128Mul mul,
                            const F128* s_nibble, const uint64_t* s_trace) {
  lo = hi = F128{0, 0};
  const auto kind = static_cast<HostedProjection>(desc.lo & 255);
  if (kind == HostedProjection::Zero) return;
  if (kind == HostedProjection::ConstOne) {
    lo = hi = F128{1, 0};
    return;
  }
  if (kind == HostedProjection::Weighted) {
    const RcHostedRange range = rc_hosted_range<true>(a.input, desc, first);
    rc_hosted_sparse_pair<true, Carryless>(a.input, desc, range, first, width, equality, lo, hi, mul);
    return;
  }
  if (kind == HostedProjection::SparseWord) {
    const RcHostedRange range = rc_hosted_range<false>(a.input, desc, first);
    rc_hosted_sparse_pair<false>(a.input, desc, range, first, width, equality, lo, hi, mul, s_nibble);
    return;
  }
  auto cell = [&](uint64_t cycle) {
    if (kind == HostedProjection::DenseWeight) return load(a.input, desc.hi + cycle);
    return rc_hosted_project(a.trace, a.input, desc, cycle, mul, s_nibble, s_trace);
  };
  if (width == 1) {
    lo = cell(first);
    hi = cell(first + 1);
    return;
  }
  const bool embedded = (desc.lo & kHostedEmbed) != 0;
  for (uint64_t i = 0; i < width; ++i) {
    const F128 low = cell(first + i), high = cell(first + width + i);
    if (embedded) {
      if (low.lo) lo = f128_add(lo, equality[i]);
      if (high.lo) hi = f128_add(hi, equality[i]);
    } else {
      if (!is_zero(low)) lo = f128_add(lo, mul(equality[i], low));
      if (!is_zero(high)) hi = f128_add(hi, mul(equality[i], high));
    }
  }
}

__device__ __forceinline__ void rc_hosted_subwarp_reduce(F128& lo, F128& hi, uint32_t width) {
  if (width == 32) {
    lo = bjc::warp_reduce_xor(lo);
    hi = bjc::warp_reduce_xor(hi);
    return;
  }
  for (uint32_t off = width >> 1; off > 0; off >>= 1) {
    lo = f128_add(lo, shuffle_xor(lo, int(off)));
    hi = f128_add(hi, shuffle_xor(hi, int(off)));
  }
}

// Warp-coalesced pair projection: `width` consecutive lanes own one pair (`first .. first + 2*width`),
// so each warp reads a contiguous 64-cycle tile for any `width` in {1, 2, 4, 8, 16, 32}.
template <bool Carryless, bool AllowWidth32 = true> __device__ __forceinline__
void rc_hosted_project_pair_warp(const RcHostedRound& a, F128 desc,
                                 uint64_t first, uint32_t width, const F128* equality,
                                 F128 eq_k, bool need, F128& lo, F128& hi, F128Mul mul,
                                 const F128* s_nibble, const uint64_t* s_trace) {
  lo = hi = F128{0, 0};
  const auto kind = static_cast<HostedProjection>(desc.lo & 255);
  if (kind == HostedProjection::Zero) return;
  if (kind == HostedProjection::ConstOne) {
    if (need) lo = hi = F128{1, 0};
    return;
  }
  const uint32_t lane = threadIdx.x & 31u;
  const uint32_t k = lane & (width - 1u);
  const uint32_t sub_leader = lane & ~(width - 1u);
  if (kind == HostedProjection::Weighted || kind == HostedProjection::SparseWord) {
    const bool weighted = kind == HostedProjection::Weighted;
    uint32_t r_first = 0, r_end = 0;
    if (need && k == 0) {
      const RcHostedRange r = weighted ? rc_hosted_range<true>(a.input, desc, first)
                                       : rc_hosted_range<false>(a.input, desc, first);
      if (r.first < r.end) {
        const uint64_t cyc = weighted ? uint64_t(rc_hosted_index(a.input, desc, r.first))
                                      : load(a.input, desc.hi + r.first).lo;
        if (cyc < first + 2 * uint64_t(width)) {
          r_first = r.first;
          r_end = r.end;
        }
      }
    }
    r_first = __shfl_sync(0xffffffffu, r_first, int(sub_leader));
    r_end = __shfl_sync(0xffffffffu, r_end, int(sub_leader));
    if (__all_sync(0xffffffffu, !need || r_first >= r_end)) return;
    if (need && r_first < r_end) {
      for (uint32_t idx = r_first + k; idx < r_end; idx += width) {
        const F128 record = weighted ? F128{rc_hosted_index(a.input, desc, idx), 0}
                                     : load(a.input, desc.hi + idx);
        const uint64_t offset = record.lo - first;
        if (offset >= 2 * uint64_t(width)) break;
        const F128 value = weighted ? rc_hosted_weight<Carryless>(a.input, desc, idx, mul)
                                    : rc_hosted_embed(a.input, desc, record.hi, s_nibble);
        if (!is_zero(value)) {
          const F128 term = width == 1 ? value : mul(equality[offset & (width - 1u)], value);
          if (offset < width) lo = f128_add(lo, term);
          else hi = f128_add(hi, term);
        }
      }
    }
    rc_hosted_subwarp_reduce(lo, hi, width);
    return;
  }
  if constexpr (AllowWidth32) {
    if (kind == HostedProjection::Word && width == 32) {
      if (!need) return;
      const uint32_t param = uint32_t(desc.lo >> 32);
      const uint64_t w_lo = rc_hosted_word(a.trace, param, first + k);
      const uint64_t w_hi = rc_hosted_word(a.trace, param, first + 32 + k);
      const uint64_t w_lo0 = __shfl_sync(0xffffffffu, w_lo, 0);
      const bool same_lo = __all_sync(0xffffffffu, w_lo == w_lo0);
      if (same_lo) {
        lo = w_lo0 != 0 ? rc_hosted_embed(a.input, desc, w_lo0, s_nibble) : F128{0, 0};
      } else {
        if (w_lo != 0) {
          const F128 v = rc_hosted_embed(a.input, desc, w_lo, s_nibble);
          if (!is_zero(v)) lo = (desc.lo & kHostedEmbed) ? eq_k : mul(eq_k, v);
        }
        lo = bjc::warp_reduce_xor(lo);
      }
      const uint64_t w_hi0 = __shfl_sync(0xffffffffu, w_hi, 0);
      if (__all_sync(0xffffffffu, w_hi == w_hi0)) {
        hi = (same_lo && w_hi0 == w_lo0)
                 ? lo
                 : (w_hi0 != 0 ? rc_hosted_embed(a.input, desc, w_hi0, s_nibble) : F128{0, 0});
      } else {
        if (w_hi != 0) {
          const F128 v = rc_hosted_embed(a.input, desc, w_hi, s_nibble);
          if (!is_zero(v)) hi = (desc.lo & kHostedEmbed) ? eq_k : mul(eq_k, v);
        }
        hi = bjc::warp_reduce_xor(hi);
      }
      return;
    }
  }
  const bool embedded = (desc.lo & kHostedEmbed) != 0;
  if (need) {
    auto cell = [&](uint64_t cycle) {
      if (kind == HostedProjection::DenseWeight) return load(a.input, desc.hi + cycle);
      return rc_hosted_project(a.trace, a.input, desc, cycle, mul, s_nibble, s_trace);
    };
    const F128 v_lo = cell(first + k);
    const F128 v_hi = cell(first + width + k);
    if (width == 32 && __all_sync(0xffffffffu, is_zero(v_lo) && is_zero(v_hi))) return;
    if (width == 1) {
      lo = v_lo;
      hi = v_hi;
    } else if (embedded) {
      if (v_lo.lo) lo = eq_k;
      if (v_hi.lo) hi = eq_k;
    } else {
      if (!is_zero(v_lo)) lo = mul(eq_k, v_lo);
      if (!is_zero(v_hi)) hi = mul(eq_k, v_hi);
    }
  }
  rc_hosted_subwarp_reduce(lo, hi, width);
}

__device__ __forceinline__ F128 rc_hosted_bank_load(uint64_t bank, uint64_t stride,
                                                   uint32_t slot, uint64_t entry) {
  return load(bank, slot * stride + rc_bank_index(entry, stride));
}

__device__ __forceinline__ void rc_hosted_bank_write(const RcHostedRound& a, uint64_t pair,
                                                     uint32_t slot, F128 lo, F128 hi) {
  const uint64_t base = slot * a.write_stride;
  store(a.write, base + rc_bank_index(2 * pair, a.write_stride), lo);
  store(a.write, base + rc_bank_index(2 * pair + 1, a.write_stride), hi);
}

template <bool Decoded, bool Carryless = false> __device__ __forceinline__
void rc_hosted_round_pair(const RcHostedRound& a, uint64_t descriptors,
                          uint64_t p, uint32_t slot, uint32_t width,
                          const F128* equality, F128 r, F128& lo, F128& hi, F128Mul mul,
                          const F128* s_nibble, const uint64_t* s_trace) {
  if constexpr (Decoded) {
    const F128 desc = load(a.input, descriptors + slot);
    rc_hosted_project_pair<Carryless>(a, desc, 2 * p * width, width, equality, lo, hi, mul, s_nibble, s_trace);
  } else {
    auto at = [&](uint64_t entry) { return rc_hosted_bank_load(a.read, a.read_stride, slot, 4 * p + entry); };
    lo = rc_bind(at(0), at(1), r, mul);
    hi = rc_bind(at(2), at(3), r, mul);
  }
  if (a.write != 0) rc_hosted_bank_write(a, p, slot, lo, hi);
}

__device__ __forceinline__ void rc_hosted_round_equality_fill(const RcHostedRound& a, uint32_t width,
                                                              F128* equality, F128Mul mul) {
  if (threadIdx.x < width) {
    F128 weight = {1, 0};
    for (uint32_t bit = 0; bit < a.bound; ++bit) {
      const F128 r = load(a.draws[bit], 0);
      weight = mul(weight, ((threadIdx.x >> bit) & 1) ? r : f128_add(r, F128{1, 0}));
    }
    equality[threadIdx.x] = weight;
  }
}

__device__ __forceinline__
void rc_hosted_accumulate(F128 (&sums)[3], F128 source_lo, F128 source_hi,
                           F128 weight_lo, F128 weight_hi, F128Mul mul) {
  const F128 slope0 = f128_add(source_lo, source_hi), slope1 = f128_add(weight_lo, weight_hi);
  sums[0] = f128_add(sums[0], mul(source_lo, weight_lo));
  sums[1] = f128_add(sums[1], mul(source_hi, weight_hi));
  sums[2] = f128_add(sums[2], mul(slope0, slope1));
}

template <bool InlineSingle = false>
__device__ void rc_hosted_round_finish(const RcHostedRound& a, F128 (&sums)[3], F128Mul mul) {
  rc_block_reduce<3>(sums);
  if (threadIdx.x == 0) {
    // q(0) + q(1) + leading is the linear coefficient in characteristic two.
    sums[1] = f128_add(sums[1], f128_add(sums[0], sums[2]));
    for (uint32_t t = 0; t < 3; ++t) store(a.work, 3 * blockIdx.x + t, sums[t]);
    if constexpr (InlineSingle) {
      if (a.blocks == 1) {
        const F128 coefficient = load(a.coefficient, 0);
        store(a.out, 0, f128_add(load(a.out, 0), mul(coefficient, sums[0])));
        store(a.out, a.degree, f128_add(load(a.out, a.degree), mul(coefficient, sums[1])));
        store(a.out, 1, f128_add(load(a.out, 1), mul(coefficient, sums[2])));
      }
    }
  }
}

struct RcHostedRoundSmem {
  F128 equality[1 << kHostedDecoded];
  F128 nibble[256];
  uint64_t trace[3];
  RcHostedRound args;
  uint64_t descriptors;
  uint32_t width;
  uint32_t has_nibble;
  F128 sums[kRcThreads][3];
};

template <bool Carryless> __device__ __noinline__
void rc_hosted_round_col_decoded(RcHostedRoundSmem* smem, uint64_t p, uint32_t column, F128Mul mul) {
  const RcHostedRound& a = smem->args;
  const uint64_t descriptors = smem->descriptors;
  const uint32_t width = smem->width;
  const F128* nibble = smem->has_nibble ? smem->nibble : nullptr;
  F128 weight_lo = {0, 0}, weight_hi = {0, 0};
  const uint32_t wt_slot = 2 * column + 1;
  const F128 wt_desc = load(a.input, descriptors + wt_slot);
  if constexpr (!Carryless) {
    if ((wt_desc.lo & 255) == uint32_t(HostedProjection::Projected)) {
      if (a.write != 0) {
        weight_lo = rc_hosted_bank_load(a.write, a.write_stride, wt_slot, 2 * p);
        weight_hi = rc_hosted_bank_load(a.write, a.write_stride, wt_slot, 2 * p + 1);
      } else if (a.read != 0) {
        const uint64_t rbase = uint64_t(column) * a.read_stride;
        weight_lo = load(a.read, rbase + 2 * p);
        weight_hi = load(a.read, rbase + 2 * p + 1);
      }
    } else {
      rc_hosted_project_pair<false>(a, wt_desc, 2 * p * width, width, smem->equality, weight_lo,
                                    weight_hi, mul, nibble, smem->trace);
      if (a.write != 0) rc_hosted_bank_write(a, p, wt_slot, weight_lo, weight_hi);
    }
  } else {
    rc_hosted_project_pair<true>(a, wt_desc, 2 * p * width, width, smem->equality, weight_lo,
                                 weight_hi, mul, nibble, smem->trace);
    if (a.write != 0) rc_hosted_bank_write(a, p, wt_slot, weight_lo, weight_hi);
  }
  const bool empty = is_zero(weight_lo) && is_zero(weight_hi);
  // A later bind can pair this source with a nonzero weight in another pair.
  if (empty && a.write == 0) return;
  const uint32_t src_slot = 2 * column;
  const F128 src_desc = load(a.input, descriptors + src_slot);
  F128 source_lo = {0, 0}, source_hi = {0, 0};
  rc_hosted_project_pair<Carryless>(a, src_desc, 2 * p * width, width, smem->equality, source_lo,
                                    source_hi, mul, nibble, smem->trace);
  if (a.write != 0) rc_hosted_bank_write(a, p, src_slot, source_lo, source_hi);
  if (empty) return;
  F128 local_sums[3] = {
      smem->sums[threadIdx.x][0],
      smem->sums[threadIdx.x][1],
      smem->sums[threadIdx.x][2],
  };
  rc_hosted_accumulate(local_sums, source_lo, source_hi, weight_lo, weight_hi, mul);
  smem->sums[threadIdx.x][0] = local_sums[0];
  smem->sums[threadIdx.x][1] = local_sums[1];
  smem->sums[threadIdx.x][2] = local_sums[2];
}

template <bool Decoded, bool Carryless = false> __global__ void __launch_bounds__(kRcThreads)
rc_hosted_round_kernel(const __grid_constant__ RcHostedRound a, F128Mul mul) {
  if constexpr (Decoded) {
    __shared__ RcHostedRoundSmem smem;
    const uint32_t width = 1u << a.bound;
    const uint64_t descriptors = load(a.input, 0).lo;
    rc_hosted_round_equality_fill(a, width, smem.equality, mul);
    const bool has_nibble = descriptors >= 3 + 2048;
    if (has_nibble) rc_stage_nibble(smem.nibble, a.input, 3);
    if (threadIdx.x == 0) {
      smem.trace[0] = a.trace.index;
      smem.trace[1] = a.trace.rows;
      smem.trace[2] = a.trace.cycles;
      smem.args = a;
      smem.descriptors = descriptors;
      smem.width = width;
      smem.has_nibble = has_nibble ? 1u : 0u;
    }
    for (uint32_t t = 0; t < 3; ++t) smem.sums[threadIdx.x][t] = {0, 0};
    __syncthreads();
    for (uint64_t p = uint64_t(blockIdx.x) * kRcThreads + threadIdx.x; p < a.pairs;
         p += uint64_t(gridDim.x) * kRcThreads) {
      for (uint32_t column = 0; column < a.columns; ++column) {
        rc_hosted_round_col_decoded<Carryless>(&smem, p, column, mul);
      }
    }
    F128 sums[3] = {
        smem.sums[threadIdx.x][0],
        smem.sums[threadIdx.x][1],
        smem.sums[threadIdx.x][2],
    };
    rc_hosted_round_finish<false>(a, sums, mul);
    return;
  } else {
    const uint32_t width = 1u << a.bound;
    const uint64_t descriptors = load(a.input, 0).lo;
    const F128 r = load(a.draws[0], 0);
    F128 sums[3] = {};
    for (uint64_t p = uint64_t(blockIdx.x) * kRcThreads + threadIdx.x; p < a.pairs;
         p += uint64_t(gridDim.x) * kRcThreads) {
      for (uint32_t column = 0; column < a.columns; ++column) {
        F128 weight_lo, weight_hi;
        rc_hosted_round_pair<false, false>(a, descriptors, p, 2 * column + 1, width, nullptr, r,
                                           weight_lo, weight_hi, mul, nullptr, nullptr);
        const bool empty = is_zero(weight_lo) && is_zero(weight_hi);
        if (empty && a.write == 0) continue;
        F128 source_lo, source_hi;
        rc_hosted_round_pair<false, false>(a, descriptors, p, 2 * column, width, nullptr, r,
                                           source_lo, source_hi, mul, nullptr, nullptr);
        if (empty) continue;
        rc_hosted_accumulate(sums, source_lo, source_hi, weight_lo, weight_hi, mul);
      }
    }
    rc_hosted_round_finish<true>(a, sums, mul);
  }
}

template <bool Write, bool Carryless> __global__ void __launch_bounds__(kRcThreads, 4)
rc_hosted_support_round(const __grid_constant__ RcHostedRound a, F128Mul mul) {
  __shared__ F128 equality[1 << kHostedDecoded];
  __shared__ F128 s_nibble[256];
  __shared__ F128 s_src_suffix;
  __shared__ uint64_t s_trace[3];
  const uint32_t width = 1u << a.bound;
  const uint32_t column = blockIdx.x % a.columns;
  const uint32_t blocks = (a.blocks - 1 - column) / a.columns + 1;
  const uint64_t descriptors = load(a.input, 0).lo;
  const F128 source = load(a.input, descriptors + 2 * column);
  const F128 weight = load(a.input, descriptors + 2 * column + 1);
  const auto wt_kind = static_cast<HostedProjection>(weight.lo & 255);
  if constexpr (!Write) {
    if ((wt_kind == HostedProjection::Projected && a.read == 0) ||
        wt_kind == HostedProjection::Zero) {
      if (threadIdx.x == 0) {
        for (uint32_t t = 0; t < 3; ++t) store(a.work, 3 * blockIdx.x + t, F128{0, 0});
      }
      return;
    }
  }
  const uint32_t count = uint32_t(weight.lo >> 32);
  const bool sparse = !Write && wt_kind == HostedProjection::Weighted && count < a.pairs;
  const uint64_t col_block = blockIdx.x / a.columns;
  const uint32_t pairs_per_warp = 32u >> a.bound;
  if (sparse ? (col_block * kRcThreads >= count)
             : (col_block * kRcWarps * pairs_per_warp >= a.pairs)) {
    if (threadIdx.x == 0) {
      for (uint32_t t = 0; t < 3; ++t) store(a.work, 3 * blockIdx.x + t, F128{0, 0});
    }
    return;
  }
  rc_hosted_round_equality_fill(a, width, equality, mul);
  const F128* nibble = nullptr;
  if ((source.lo & kHostedLift) != 0 && descriptors >= 3 + 2048) {
    rc_stage_nibble(s_nibble, a.input, 3);
    nibble = s_nibble;
  }
  if (threadIdx.x == 0) {
    s_trace[0] = a.trace.index;
    s_trace[1] = a.trace.rows;
    s_trace[2] = a.trace.cycles;
  }
  __syncthreads();
  const auto src_kind = static_cast<HostedProjection>(source.lo & 255);
  const bool src_has_suffix =
      a.trace.prefix < a.trace.cycles && rc_hosted_is_native_trace(src_kind);
  if (src_has_suffix) {
    if (threadIdx.x == 0) {
      s_src_suffix = rc_hosted_project(a.trace, a.input, source, a.trace.prefix, mul, nibble, s_trace);
    }
    __syncthreads();
  }
  const uint32_t pair_log = a.bound + 1;
  F128 sums[3] = {};
  if constexpr (!Write) {
    if (sparse) {
      for (uint64_t i = col_block * kRcThreads + threadIdx.x; i < count;
           i += uint64_t(blocks) * kRcThreads) {
        // The first record in each sorted pair owns all of its weighted entries.
        const uint64_t pair = rc_hosted_index(a.input, weight, uint32_t(i)) >> pair_log;
        if (i != 0 && (rc_hosted_index(a.input, weight, uint32_t(i - 1)) >> pair_log) == pair) continue;
        const uint64_t first = pair << pair_log;
        F128 weight_lo = {0, 0}, weight_hi = {0, 0};
        rc_hosted_sparse_pair<true, Carryless>(a.input, weight, {uint32_t(i), count}, first, width, equality,
                                               weight_lo, weight_hi, mul);
        if (is_zero(weight_lo) && is_zero(weight_hi)) continue;
        F128 source_lo, source_hi;
        if (src_has_suffix && first >= a.trace.prefix) {
          source_lo = source_hi = s_src_suffix;
        } else {
          rc_hosted_project_pair<Carryless>(a, source, first, width, equality, source_lo, source_hi, mul, nibble, s_trace);
        }
        rc_hosted_accumulate(sums, source_lo, source_hi, weight_lo, weight_hi, mul);
      }
      rc_hosted_round_finish(a, sums, mul);
      return;
    }
  }
  const uint32_t lane = threadIdx.x & 31u;
  const uint32_t k = lane & (width - 1u);
  const uint64_t warp_id = col_block * kRcWarps + (threadIdx.x >> 5);
  const uint64_t total_warps = uint64_t(blocks) * kRcWarps;
  const F128 eq_k = equality[k];
  if constexpr (Write && !Carryless) {
    if (width == 32) {
      for (uint64_t base = warp_id * 32; base < a.pairs; base += total_warps * 32) {
        const uint64_t pair = base + lane;
        F128 sl = {}, sh = {};
        // Sparse pairs belong to individual lanes. Dense halves need the whole
        // warp, with lane j retaining the broadcast for pair j.
        if (src_kind == HostedProjection::SparseWord) {
          if (pair < a.pairs) {
            const auto range = rc_hosted_range<false>(a.input, source, pair << 6);
            rc_hosted_sparse_pair<false>(a.input, source, range, pair << 6, 32, equality,
                                         sl, sh, mul, nibble);
          }
        } else {
#pragma unroll 1
          for (unsigned j = 0; j < 32 && base + j < a.pairs; ++j) {
            const uint64_t first = (base + j) << 6;
            if (src_has_suffix && first >= a.trace.prefix) {
              if (lane >= j) sl = sh = s_src_suffix;
              break;
            }
            F128 lo, hi;
            rc_hosted_project_pair_warp<false>(a, source, first, 32, equality, eq_k, true,
                                               lo, hi, mul, nibble, s_trace);
            if (lane == j) {
              sl = lo;
              sh = hi;
            }
          }
        }
        if (pair < a.pairs) rc_hosted_bank_write(a, pair, 2 * column, sl, sh);
        F128 wl = {}, wh = {};
        if (wt_kind == HostedProjection::Projected) {
          if (pair < a.pairs) {
            wl = rc_hosted_bank_load(a.write, a.write_stride, 2 * column + 1, 2 * pair);
            wh = rc_hosted_bank_load(a.write, a.write_stride, 2 * column + 1, 2 * pair + 1);
          }
        } else if (wt_kind == HostedProjection::Weighted) {
          if (pair < a.pairs) {
            const auto range = rc_hosted_range<true>(a.input, weight, pair << 6);
            rc_hosted_sparse_pair<true>(a.input, weight, range, pair << 6, 32, equality,
                                        wl, wh, mul);
          }
        } else if (wt_kind == HostedProjection::Zero) {
          // Leave wl and wh at zero.
        } else {
          const uint64_t data = a.input + sizeof(F128) * weight.hi;
#pragma unroll 1
          for (unsigned j = 0; j < 32 && base + j < a.pairs; ++j) {
            const uint64_t at = ((base + j) << 6) + lane;
            F128 lo = load(data, at), hi = load(data, at + 32);
            if (__all_sync(0xffffffffu, is_zero(lo) && is_zero(hi))) continue;
            if (!is_zero(lo)) lo = mul(eq_k, lo);
            if (!is_zero(hi)) hi = mul(eq_k, hi);
            rc_hosted_subwarp_reduce(lo, hi, 32);
            if (lane == j) {
              wl = lo;
              wh = hi;
            }
          }
        }
        if (pair < a.pairs) {
          if (wt_kind != HostedProjection::Projected) {
            rc_hosted_bank_write(a, pair, 2 * column + 1, wl, wh);
          }
          if (!is_zero(wl) || !is_zero(wh)) rc_hosted_accumulate(sums, sl, sh, wl, wh, mul);
        }
      }
      rc_hosted_round_finish(a, sums, mul);
      return;
    }
  }
  for (uint64_t p_base = warp_id * pairs_per_warp; p_base < a.pairs;
       p_base += total_warps * pairs_per_warp) {
    const uint64_t p = p_base + (lane >> a.bound);
    const bool active = p < a.pairs;
    const uint64_t first = p << pair_log;
    F128 weight_lo = {}, weight_hi = {};
    if (wt_kind == HostedProjection::Projected) {
      if (active) {
        if constexpr (Write) {
          weight_lo = rc_hosted_bank_load(a.write, a.write_stride, 2 * column + 1, 2 * p);
          weight_hi = rc_hosted_bank_load(a.write, a.write_stride, 2 * column + 1, 2 * p + 1);
        } else if (a.read != 0) {
          const uint64_t rbase = uint64_t(column) * a.read_stride;
          weight_lo = load(a.read, rbase + 2 * p);
          weight_hi = load(a.read, rbase + 2 * p + 1);
        }
      }
    } else {
      rc_hosted_project_pair_warp<Carryless>(a, weight, first, width, equality, eq_k, active,
                                             weight_lo, weight_hi, mul, nullptr, s_trace);
    }
    const bool empty = !active || (is_zero(weight_lo) && is_zero(weight_hi));
    if constexpr (!Write) {
      if (__all_sync(0xffffffffu, empty)) continue;
    }
    const bool need_source = Write ? active : !empty;
    F128 source_lo, source_hi;
    if (src_has_suffix && __all_sync(0xffffffffu, !need_source || first >= a.trace.prefix)) {
      source_lo = source_hi = need_source ? s_src_suffix : F128{0, 0};
    } else {
      rc_hosted_project_pair_warp<Carryless>(a, source, first, width, equality, eq_k, need_source,
                                             source_lo, source_hi, mul, nibble, s_trace);
    }
    if (active && k == 0) {
      if constexpr (Write) {
        rc_hosted_bank_write(a, p, 2 * column, source_lo, source_hi);
        if (wt_kind != HostedProjection::Projected) {
          rc_hosted_bank_write(a, p, 2 * column + 1, weight_lo, weight_hi);
        }
      }
      if (!empty) rc_hosted_accumulate(sums, source_lo, source_hi, weight_lo, weight_hi, mul);
    }
  }
  rc_hosted_round_finish(a, sums, mul);
}

constexpr uint32_t kProjTermTile = 64;

__device__ __forceinline__ F128 rc_projected_term_weight(uint64_t image, uint32_t folded_packed,
                                                         uint32_t eq_packed, F128 coeff,
                                                         uint32_t local, F128Mul mul) {
  F128 w = coeff;
  const uint32_t low_log = (folded_packed >> 26) & 31u;
  if (folded_packed >> 31) {
    const uint32_t folded_off = folded_packed & 0x03ffffffu;
    const uint32_t low_mask = (1u << low_log) - 1u;
    w = mul(w, load(image, folded_off + (local & low_mask)));
  }
  if (eq_packed >> 31) {
    const uint32_t eq_off = eq_packed & 0x03ffffffu;
    const uint32_t lo_bits = (eq_packed >> 26) & 31u;
    const uint32_t high = local >> low_log;
    const F128 eq = lo_bits == 0
        ? load(image, eq_off + high)
        : mul(load(image, eq_off + (high & ((1u << lo_bits) - 1u))),
              load(image, eq_off + (1u << lo_bits) + (high >> lo_bits)));
    w = mul(w, eq);
  }
  return w;
}

__device__ __forceinline__ void rc_projected_load_tile(
    uint64_t input, uint32_t terms_off, uint32_t t0, uint32_t tile_n, uint32_t* s_start,
    uint32_t* s_end, uint32_t* s_folded, uint32_t* s_eq, F128* s_coeff, uint32_t* s_range) {
  if (threadIdx.x < tile_n) {
    const F128 w0 = load(input, terms_off + 2 * (t0 + threadIdx.x));
    const uint32_t st = uint32_t(w0.lo);
    const uint32_t ln = uint32_t(w0.lo >> 32);
    s_start[threadIdx.x] = st;
    s_end[threadIdx.x] = st + ln;
    s_folded[threadIdx.x] = uint32_t(w0.hi);
    s_eq[threadIdx.x] = uint32_t(w0.hi >> 32);
    s_coeff[threadIdx.x] = load(input, terms_off + 2 * (t0 + threadIdx.x) + 1);
  }
  __syncthreads();
  if (threadIdx.x == 0) {
    uint32_t lo_r = s_start[0], hi_r = s_end[0];
    for (uint32_t t = 1; t < tile_n; ++t) {
      if (s_start[t] < lo_r) lo_r = s_start[t];
      if (s_end[t] > hi_r) hi_r = s_end[t];
    }
    s_range[0] = lo_r;
    s_range[1] = hi_r;
  }
  __syncthreads();
}

__device__ __forceinline__ void rc_projected_scatter_cell(const RcHostedRound& a, uint32_t col,
                                                          uint32_t cycle, F128 w,
                                                          const F128* equality, uint32_t width,
                                                          F128Mul mul) {
  const F128 eq_w = width == 1 ? w : mul(equality[cycle & (width - 1u)], w);
  if (is_zero(eq_w)) return;
  const uint64_t entry = uint64_t(cycle) >> a.bound;
  F128* dst = a.write != 0
      ? reinterpret_cast<F128*>(a.write) + (2ull * col + 1) * a.write_stride +
            rc_bank_index(entry, a.write_stride)
      : reinterpret_cast<F128*>(a.read) + uint64_t(col) * a.read_stride + entry;
  rc_atomic_xor_f128(dst, eq_w);
}

__device__ __forceinline__ void rc_projected_accum_record(
    const RcHostedRound& a, F128 src_desc, bool src_has_suffix, const F128* s_src_suffix,
    uint32_t width, uint32_t pair_log, const F128* equality, F128 eq_k, uint32_t k,
    uint32_t sub_leader, bool active, F128 w, uint32_t cycle, F128 (&sums)[3], F128Mul mul,
    const F128* nibble, const uint64_t* s_trace) {
  const bool need = __shfl_sync(0xffffffffu, active && !is_zero(w), int(sub_leader));
  if (__all_sync(0xffffffffu, !need)) return;
  cycle = __shfl_sync(0xffffffffu, cycle, int(sub_leader));
  const uint64_t first_cycle = (uint64_t(cycle) >> pair_log) << pair_log;
  F128 sl, sh;
  if (src_has_suffix && __all_sync(0xffffffffu, !need || first_cycle >= a.trace.prefix)) {
    sl = sh = need ? *s_src_suffix : F128{0, 0};
  } else {
    rc_hosted_project_pair_warp<false, false>(a, src_desc, first_cycle, width, equality, eq_k, need,
                                              sl, sh, mul, nibble, s_trace);
  }
  if (need && k == 0) {
    const F128 eq_w = width == 1 ? w : mul(equality[cycle & (width - 1u)], w);
    const bool hi_half = ((cycle >> a.bound) & 1u) != 0;
    const F128 slope = f128_add(sl, sh);
    if (hi_half) {
      sums[1] = f128_add(sums[1], mul(sh, eq_w));
    } else {
      sums[0] = f128_add(sums[0], mul(sl, eq_w));
    }
    sums[2] = f128_add(sums[2], mul(slope, eq_w));
  }
}

__global__ void __launch_bounds__(kRcThreads, 4)
rc_hosted_projected_sparse_kernel(const __grid_constant__ RcHostedRound a, F128Mul mul) {
  const uint64_t descriptors = load(a.input, 0).lo;
  bool any = false;
  for (uint32_t col = 0; col < a.columns; ++col) {
    const F128 wt_desc = load(a.input, descriptors + 2 * col + 1);
    if ((wt_desc.lo & 255) == uint32_t(HostedProjection::Projected) && (wt_desc.lo >> 32) != 0) {
      any = true;
      break;
    }
  }
  if (!any) return;

  __shared__ F128 equality[1 << kHostedDecoded];
  __shared__ F128 s_nibble[256];
  __shared__ uint64_t s_trace[3];
  __shared__ F128 s_src_suffix;

  const uint32_t bound = a.bound;
  const uint32_t width = 1u << bound;
  rc_hosted_round_equality_fill(a, width, equality, mul);
  const F128* nibble = nullptr;
  if (descriptors >= 3 + 2048) {
    rc_stage_nibble(s_nibble, a.input, 3);
    nibble = s_nibble;
  }
  if (threadIdx.x == 0) {
    s_trace[0] = a.trace.index;
    s_trace[1] = a.trace.rows;
    s_trace[2] = a.trace.cycles;
  }
  __syncthreads();

  const uint32_t lane = threadIdx.x & 31u;
  const uint32_t k = lane & (width - 1u);
  const uint32_t sub_leader = lane & ~(width - 1u);
  const uint32_t recs_per_warp = 32u >> bound;
  const uint64_t warp_id = uint64_t(blockIdx.x) * kRcWarps + (threadIdx.x >> 5);
  const uint64_t total_warps = uint64_t(gridDim.x) * kRcWarps;
  const F128 eq_k = equality[k];
  F128 sums[3] = {};

  for (uint32_t col = 0; col < a.columns; ++col) {
    const F128 wt_desc = load(a.input, descriptors + 2 * col + 1);
    if ((wt_desc.lo & 255) != uint32_t(HostedProjection::Projected)) continue;
    const uint32_t sparse_count = uint32_t(wt_desc.lo >> 32);
    if (sparse_count == 0) continue;
    const uint64_t sparse_base = wt_desc.hi;
    const F128 src_desc = load(a.input, descriptors + 2 * col);
    const auto src_kind = static_cast<HostedProjection>(src_desc.lo & 255);
    const bool src_has_suffix =
        a.trace.prefix < a.trace.cycles && rc_hosted_is_native_trace(src_kind);
    if (src_has_suffix) {
      if (threadIdx.x == 0) {
        s_src_suffix =
            rc_hosted_project(a.trace, a.input, src_desc, a.trace.prefix, mul, nibble, s_trace);
      }
      __syncthreads();
    }
    for (uint32_t s = 0; s < sparse_count; ++s) {
      const F128 s_desc = load(a.input, sparse_base + s);
      const auto s_kind = static_cast<HostedProjection>(s_desc.lo & 255);
      const bool weighted = s_kind == HostedProjection::Weighted;
      if (!weighted && s_kind != HostedProjection::DenseWeight) continue;
      const uint64_t limit = weighted ? uint64_t(uint32_t(s_desc.lo >> 32)) : a.trace.cycles;
      for (uint64_t i_base = warp_id * recs_per_warp; i_base < limit;
           i_base += total_warps * recs_per_warp) {
        const uint64_t i = i_base + (lane >> bound);
        const bool active = i < limit;
        F128 w = {0, 0};
        uint32_t cycle = 0;
        if (active && k == 0) {
          w = weighted ? rc_hosted_weight<false>(a.input, s_desc, uint32_t(i), mul)
                       : load(a.input, s_desc.hi + i);
          if (!is_zero(w)) {
            cycle = weighted ? rc_hosted_index(a.input, s_desc, uint32_t(i)) : uint32_t(i);
          }
        }
        rc_projected_accum_record(a, src_desc, src_has_suffix, &s_src_suffix, width, bound + 1,
                                  equality, eq_k, k, sub_leader, active, w, cycle, sums, mul,
                                  nibble, s_trace);
      }
    }
    if (src_has_suffix) __syncthreads();
  }

  rc_block_reduce<3>(sums);
  if (threadIdx.x == 0) {
    sums[1] = f128_add(sums[1], f128_add(sums[0], sums[2]));
    for (uint32_t t = 0; t < 3; ++t) {
      store(a.work, 3 * blockIdx.x + t, f128_add(load(a.work, 3 * blockIdx.x + t), sums[t]));
    }
  }
}

template <bool Scatter> __global__ void __launch_bounds__(kRcThreads, 4)
rc_hosted_projected_kernel(const __grid_constant__ RcHostedRound a, F128Mul mul) {
  __shared__ uint32_t s_start[kProjTermTile];
  __shared__ uint32_t s_end[kProjTermTile];
  __shared__ uint32_t s_folded[kProjTermTile];
  __shared__ uint32_t s_eq[kProjTermTile];
  __shared__ F128 s_coeff[kProjTermTile];
  __shared__ uint32_t s_range[2];

  const uint32_t width = 1u << a.bound;
  const uint64_t descriptors = load(a.input, 0).lo;
  const uint64_t ep_base = load(a.input, 1).lo;
  const uint32_t wire_fields = uint32_t(load(a.input, 2).lo);

  if constexpr (Scatter) {
    __shared__ F128 equality[1 << kHostedDecoded];
    rc_hosted_round_equality_fill(a, width, equality, mul);
    __syncthreads();

    for (uint32_t ep = 0; ep < wire_fields; ++ep) {
      const F128 desc = load(a.input, ep_base + ep);
      if ((desc.lo & 255) != uint32_t(HostedProjection::ProjectedGather)) continue;
      const uint32_t col = uint32_t(desc.hi >> 32);
      if (col == 0xffffffffu) continue;
      const uint32_t terms_count = uint32_t((desc.lo >> 8) & 0xffffffu);
      const uint32_t cycles_off = uint32_t(desc.lo >> 32);
      const uint32_t terms_off = uint32_t(desc.hi);
      const F128 alpha = load(a.input, terms_off - 1);
      const auto* cycles_ptr = reinterpret_cast<const uint32_t*>(a.input) + 4ull * cycles_off;

      for (uint32_t t0 = 0; t0 < terms_count; t0 += kProjTermTile) {
        const uint32_t tile_n =
            (terms_count - t0 < kProjTermTile) ? (terms_count - t0) : kProjTermTile;
        rc_projected_load_tile(a.input, terms_off, t0, tile_n, s_start, s_end, s_folded, s_eq,
                               s_coeff, s_range);
        const uint32_t min_start = s_range[0];
        const uint32_t max_end = s_range[1];
        for (uint64_t r = uint64_t(min_start) + uint64_t(blockIdx.x) * kRcThreads + threadIdx.x;
             r < max_end; r += uint64_t(gridDim.x) * kRcThreads) {
          F128 w = {0, 0};
          for (uint32_t t = 0; t < tile_n; ++t) {
            if (r >= s_start[t] && r < s_end[t]) {
              w = f128_add(w, rc_projected_term_weight(a.input, s_folded[t], s_eq[t], s_coeff[t],
                                                       uint32_t(r) - s_start[t], mul));
            }
          }
          if (is_zero(w)) continue;
          rc_projected_scatter_cell(a, col, cycles_ptr[r], mul(w, alpha), equality, width, mul);
        }
        __syncthreads();
      }
    }

    for (uint32_t col = 0; col < a.columns; ++col) {
      const F128 wt_desc = load(a.input, descriptors + 2 * col + 1);
      if ((wt_desc.lo & 255) != uint32_t(HostedProjection::Projected)) continue;
      const uint32_t sparse_count = uint32_t(wt_desc.lo >> 32);
      if (sparse_count == 0) continue;
      const uint64_t sparse_base = wt_desc.hi;
      for (uint32_t s = 0; s < sparse_count; ++s) {
        const F128 s_desc = load(a.input, sparse_base + s);
        const auto s_kind = static_cast<HostedProjection>(s_desc.lo & 255);
        if (s_kind == HostedProjection::Weighted) {
          const uint32_t count = uint32_t(s_desc.lo >> 32);
          for (uint64_t i = uint64_t(blockIdx.x) * kRcThreads + threadIdx.x; i < count;
               i += uint64_t(gridDim.x) * kRcThreads) {
            const F128 w = rc_hosted_weight<false>(a.input, s_desc, uint32_t(i), mul);
            if (is_zero(w)) continue;
            rc_projected_scatter_cell(a, col, rc_hosted_index(a.input, s_desc, uint32_t(i)), w,
                                      equality, width, mul);
          }
        } else if (s_kind == HostedProjection::DenseWeight) {
          for (uint64_t c = uint64_t(blockIdx.x) * kRcThreads + threadIdx.x; c < a.trace.cycles;
               c += uint64_t(gridDim.x) * kRcThreads) {
            const F128 w = load(a.input, s_desc.hi + c);
            if (is_zero(w)) continue;
            rc_projected_scatter_cell(a, col, uint32_t(c), w, equality, width, mul);
          }
        }
      }
    }
    return;
  } else {
    __shared__ F128 equality[1 << kHostedDecoded];
    __shared__ F128 s_nibble[256];
    __shared__ uint64_t s_trace[3];
    __shared__ F128 s_src_suffix;
    const uint32_t pair_log = a.bound + 1;
    rc_hosted_round_equality_fill(a, width, equality, mul);
    const F128* nibble = nullptr;
    if (descriptors >= 3 + 2048) {
      rc_stage_nibble(s_nibble, a.input, 3);
      nibble = s_nibble;
    }
    if (threadIdx.x == 0) {
      s_trace[0] = a.trace.index;
      s_trace[1] = a.trace.rows;
      s_trace[2] = a.trace.cycles;
    }
    __syncthreads();

    const uint32_t lane = threadIdx.x & 31u;
    const uint32_t k = lane & (width - 1u);
    const uint32_t sub_leader = lane & ~(width - 1u);
    const uint32_t recs_per_warp = 32u >> a.bound;
    const uint64_t warp_id = uint64_t(blockIdx.x) * kRcWarps + (threadIdx.x >> 5);
    const uint64_t total_warps = uint64_t(gridDim.x) * kRcWarps;
    const F128 eq_k = equality[k];
    F128 sums[3] = {};

    for (uint32_t ep = 0; ep < wire_fields; ++ep) {
      const F128 desc = load(a.input, ep_base + ep);
      if ((desc.lo & 255) != uint32_t(HostedProjection::ProjectedGather)) continue;
      const uint32_t col = uint32_t(desc.hi >> 32);
      if (col == 0xffffffffu) continue;
      const uint32_t terms_count = uint32_t((desc.lo >> 8) & 0xffffffu);
      const uint32_t cycles_off = uint32_t(desc.lo >> 32);
      const uint32_t terms_off = uint32_t(desc.hi);
      const F128 alpha = load(a.input, terms_off - 1);
      const auto* cycles_ptr = reinterpret_cast<const uint32_t*>(a.input) + 4ull * cycles_off;
      const F128 src_desc = load(a.input, descriptors + 2 * col);
      const auto src_kind = static_cast<HostedProjection>(src_desc.lo & 255);
      const bool src_has_suffix =
          a.trace.prefix < a.trace.cycles && rc_hosted_is_native_trace(src_kind);
      if (src_has_suffix) {
        if (threadIdx.x == 0) {
          s_src_suffix =
              rc_hosted_project(a.trace, a.input, src_desc, a.trace.prefix, mul, nibble, s_trace);
        }
        __syncthreads();
      }

      for (uint32_t t0 = 0; t0 < terms_count; t0 += kProjTermTile) {
        const uint32_t tile_n =
            (terms_count - t0 < kProjTermTile) ? (terms_count - t0) : kProjTermTile;
        rc_projected_load_tile(a.input, terms_off, t0, tile_n, s_start, s_end, s_folded, s_eq,
                               s_coeff, s_range);
        const uint32_t min_start = s_range[0];
        const uint32_t max_end = s_range[1];
        for (uint64_t r_base = uint64_t(min_start) + warp_id * recs_per_warp; r_base < max_end;
             r_base += total_warps * recs_per_warp) {
          const uint64_t r = r_base + (lane >> a.bound);
          const bool active = r < max_end;
          F128 w = {0, 0};
          uint32_t cycle = 0;
          if (active && k == 0) {
            for (uint32_t t = 0; t < tile_n; ++t) {
              if (r >= s_start[t] && r < s_end[t]) {
                w = f128_add(w, rc_projected_term_weight(a.input, s_folded[t], s_eq[t], s_coeff[t],
                                                         uint32_t(r) - s_start[t], mul));
              }
            }
            if (!is_zero(w)) {
              w = mul(w, alpha);
              cycle = cycles_ptr[r];
            }
          }
          rc_projected_accum_record(a, src_desc, src_has_suffix, &s_src_suffix, width, pair_log,
                                    equality, eq_k, k, sub_leader, active, w, cycle, sums, mul,
                                    nibble, s_trace);
        }
        __syncthreads();
      }
    }

    rc_block_reduce<3>(sums);
    if (threadIdx.x == 0) {
      sums[1] = f128_add(sums[1], f128_add(sums[0], sums[2]));
      for (uint32_t t = 0; t < 3; ++t) {
        store(a.work, 3 * blockIdx.x + t, f128_add(load(a.work, 3 * blockIdx.x + t), sums[t]));
      }
    }
  }
}

__global__ void rc_hosted_combine_kernel(RcHostedRound a, F128Mul mul) {
  const uint32_t term = threadIdx.x;
  F128 sums[3] = {};
  for (uint32_t block = term; block < a.blocks; block += kRcThreads) {
    for (uint32_t t = 0; t < 3; ++t) sums[t] = f128_add(sums[t], load(a.work, 3 * block + t));
  }
  rc_block_reduce<3>(sums);
  if (term == 0) {
    // Keep the unweighted message for this member's terminal claim.
    for (uint32_t t = 0; t < 3; ++t) store(a.work, t, sums[t]);
    const F128 coefficient = load(a.coefficient, 0);
    store(a.out, 0, f128_add(load(a.out, 0), mul(coefficient, sums[0])));
    store(a.out, a.degree, f128_add(load(a.out, a.degree), mul(coefficient, sums[1])));
    store(a.out, 1, f128_add(load(a.out, 1), mul(coefficient, sums[2])));
  }
}

__device__ __forceinline__ F128 rc_hosted_equality_half(const RcHostedEndpoint& a, uint32_t start,
                                                        uint32_t width, uint32_t at, F128Mul mul) {
  F128 value = {1, 0};
  for (uint32_t bit = 0; bit < width; ++bit) {
    const F128 r = load(a.draws[start + bit], 0);
    value = mul(value, (at & (1u << bit)) ? r : f128_add(r, F128{1, 0}));
  }
  return value;
}

__global__ void rc_hosted_equality_kernel(const __grid_constant__ RcHostedEndpoint a, F128Mul mul) {
  const uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i == 0) {
    const F128 r = load(a.draws[a.log_t - 1], 0);
    const F128 high = load(a.work, 2);
    const F128 claim = f128_add(load(a.work, 0), mul(r, f128_add(load(a.work, 1), mul(r, high))));
    store(a.cache, 0, claim);
  }
  const uint32_t first = a.log_t / 2, second = a.log_t - first;
  if (i < (1u << first)) store(a.equality, i, rc_hosted_equality_half(a, 0, first, i, mul));
  if (i < (1u << second)) store(a.equality, (1u << first) + i, rc_hosted_equality_half(a, first, second, i, mul));
}

template <bool Carryless>
__global__ void __launch_bounds__(kRcThreads)
rc_hosted_endpoint_kernel(const __grid_constant__ RcHostedEndpoint a, F128Mul mul) {
  __shared__ F128 s_nibble[256];
  const uint32_t endpoint = blockIdx.y;
  const F128 desc = load(a.input, load(a.input, 1).lo + endpoint);
  const auto kind = static_cast<HostedProjection>(desc.lo & 255);
  const uint32_t param = uint32_t(desc.lo >> 32);
  if (kind == HostedProjection::SourceEndpoint || kind == HostedProjection::WeightEndpoint ||
      kind == HostedProjection::ConstOne || kind == HostedProjection::Zero) {
    if (threadIdx.x == 0) {
      F128 sum = {0, 0};
      if (blockIdx.x == 0) {
        if (kind == HostedProjection::SourceEndpoint || kind == HostedProjection::WeightEndpoint) {
          const F128 lo = rc_hosted_bank_load(a.bank, a.stride, param, 0);
          const F128 hi = rc_hosted_bank_load(a.bank, a.stride, param, 1);
          sum = rc_bind(lo, hi, load(a.draws[a.log_t - 1], 0), mul);
          if (kind == HostedProjection::WeightEndpoint) sum = mul(sum, load(a.input, desc.hi));
        } else if (kind == HostedProjection::ConstOne) {
          sum = rc_hosted_embed(a.input, desc, 1);
        }
      }
      store(a.work, kHostedEndpointBlocks * endpoint + blockIdx.x, sum);
    }
    return;
  }
  const bool mask = kind == HostedProjection::CoverageMask;
  const bool indexed = kind == HostedProjection::Weighted || kind == HostedProjection::UnitWeights;
  const bool unit = kind == HostedProjection::UnitWeights || mask;
  const bool sparse = kind == HostedProjection::SparseWord;
  const bool direct_weight = unit || (desc.lo & kHostedEmbed) != 0;
  const uint32_t lo = a.log_t / 2;
  const uint64_t split = uint64_t(1) << lo;
  F128 sum = {0, 0};
  if constexpr (!Carryless) {
    if (kind == HostedProjection::ProjectedGather) {
      const uint32_t terms_count = uint32_t((desc.lo >> 8) & 0xffffffu);
      const uint32_t terms_off = uint32_t(desc.hi);
      const auto* cycles_ptr = reinterpret_cast<const uint32_t*>(a.input) + 4ull * param;
      for (uint32_t t = 0; t < terms_count; ++t) {
        const F128 w0 = load(a.input, terms_off + 2 * t);
        const F128 coeff = load(a.input, terms_off + 2 * t + 1);
        const uint32_t start = uint32_t(w0.lo);
        const uint32_t len = uint32_t(w0.lo >> 32);
        const uint32_t folded_packed = uint32_t(w0.hi);
        const uint32_t eq_packed = uint32_t(w0.hi >> 32);
        for (uint64_t local = uint64_t(blockIdx.x) * kRcThreads + threadIdx.x; local < len;
             local += uint64_t(gridDim.x) * kRcThreads) {
          const F128 w = rc_projected_term_weight(a.input, folded_packed, eq_packed, coeff,
                                                  uint32_t(local), mul);
          if (is_zero(w)) continue;
          const uint64_t cycle = cycles_ptr[start + local];
          const F128 eq_c =
              mul(load(a.equality, cycle & (split - 1)), load(a.equality, split + (cycle >> lo)));
          sum = f128_add(sum, mul(w, eq_c));
        }
      }
      F128 sums[1] = {sum};
      rc_block_reduce<1>(sums);
      if (threadIdx.x == 0) store(a.work, kHostedEndpointBlocks * endpoint + blockIdx.x, sums[0]);
      return;
    }
  }
  if (indexed || sparse) {
    const uint64_t limit = param;
    if (uint64_t(blockIdx.x) * kRcThreads >= limit) {
      if (threadIdx.x == 0) store(a.work, kHostedEndpointBlocks * endpoint + blockIdx.x, F128{0, 0});
      return;
    }
    const F128* nibble = nullptr;
    if (sparse && (desc.lo & kHostedLift) != 0 && load(a.input, 0).lo >= 3 + 2048) {
      rc_stage_nibble(s_nibble, a.input, 3);
      __syncthreads();
      nibble = s_nibble;
    }
    for (uint64_t i = uint64_t(blockIdx.x) * kRcThreads + threadIdx.x; i < limit;
         i += uint64_t(gridDim.x) * kRcThreads) {
      const F128 record = sparse ? load(a.input, desc.hi + i) : F128{0, 0};
      const uint64_t cycle = indexed ? rc_hosted_index(a.input, desc, uint32_t(i)) : record.lo;
      const F128 x = unit ? F128{1, 0}
          : (indexed ? rc_hosted_weight<Carryless>(a.input, desc, uint32_t(i), mul)
                     : rc_hosted_embed(a.input, desc, record.hi, nibble));
      if (is_zero(x)) continue;
      const F128 weight = mul(load(a.equality, cycle & (split - 1)), load(a.equality, split + (cycle >> lo)));
      sum = f128_add(sum, direct_weight ? weight : mul(x, weight));
    }
  } else {
    const bool compress_suffix =
        a.trace.prefix < a.trace.cycles && rc_hosted_is_native_trace(kind);
    const uint64_t limit = compress_suffix ? a.trace.prefix : a.trace.cycles;
    const uint64_t hi_count = (limit + split - 1) >> lo;
    if (blockIdx.x >= hi_count) {
      if (threadIdx.x == 0) store(a.work, kHostedEndpointBlocks * endpoint + blockIdx.x, F128{0, 0});
      return;
    }
    const F128* nibble = nullptr;
    if ((desc.lo & kHostedLift) != 0 && load(a.input, 0).lo >= 3 + 2048) {
      rc_stage_nibble(s_nibble, a.input, 3);
      __syncthreads();
      nibble = s_nibble;
    }
    // Factor eq_hi out of each split-sized slice to halve F128 multiplies on dense endpoints.
    for (uint64_t hi = blockIdx.x; hi < hi_count; hi += gridDim.x) {
      const uint64_t base = hi << lo;
      const uint64_t j_end = (limit - base) < split ? (limit - base) : split;
      F128 slice_sum = {0, 0};
      for (uint64_t j = threadIdx.x; j < j_end; j += kRcThreads) {
        const uint64_t cycle = base + j;
        const F128 x = kind == HostedProjection::DenseWeight
            ? load(a.input, desc.hi + cycle)
            : rc_hosted_project<true>(a.trace, a.input, desc, cycle, mul, nibble);
        if (is_zero(x)) continue;
        const F128 eq_lo = load(a.equality, j);
        slice_sum = f128_add(slice_sum, direct_weight ? eq_lo : mul(x, eq_lo));
      }
      if (!is_zero(slice_sum)) {
        sum = f128_add(sum, mul(slice_sum, load(a.equality, split + hi)));
      }
    }
    if (compress_suffix && blockIdx.x == 0 && threadIdx.x == 0) {
      const F128 tail = rc_hosted_project<true>(a.trace, a.input, desc, a.trace.prefix, mul, nibble);
      if (!is_zero(tail)) {
        const uint32_t low_bits = uint32_t(__ffsll(static_cast<long long>(a.trace.prefix)) - 1);
        const F128 mass = rc_suffix_mass(
            a.log_t, low_bits, [&](uint32_t bit) { return load(a.draws[bit], 0); }, mul);
        sum = f128_add(sum, direct_weight ? mass : mul(tail, mass));
      }
    }
  }
  F128 sums[1] = {sum};
  rc_block_reduce<1>(sums);
  if (threadIdx.x == 0) store(a.work, kHostedEndpointBlocks * endpoint + blockIdx.x, sums[0]);
}

__global__ void rc_hosted_endpoint_finish_kernel(RcHostedEndpoint a) {
  const uint32_t endpoint = blockIdx.x;
  F128 sums[1] = {};
  for (uint32_t b = threadIdx.x; b < kHostedEndpointBlocks; b += kRcThreads) {
    sums[0] = f128_add(sums[0], load(a.work, kHostedEndpointBlocks * endpoint + b));
  }
  rc_block_reduce<1>(sums);
  if (threadIdx.x != 0) return;
  if (endpoint < a.wire_fields) {
    store(a.work, kHostedEndpointBlocks * (a.wire_fields + a.cached) + endpoint, sums[0]);
  } else {
    store(a.cache, endpoint - a.wire_fields + 1, sums[0]);
  }
}

__global__ void rc_hosted_copy_kernel(RcHostedCopy a) {
  const uint32_t lane = blockIdx.x * blockDim.x + threadIdx.x;
  if (lane < a.count) store(a.out, a.offset + lane, load(a.work, kHostedEndpointBlocks * a.total + a.first + lane));
}

template <bool Carryless>
static void rc_hosted_decoded(const RcHostedRound* args, cudaStream_t cuda_stream, F128Mul mul) {
  if (args->columns != 0 && args->columns <= args->blocks) {
    if (args->write) {
      rc_hosted_support_round<true, Carryless><<<args->blocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
    } else {
      rc_hosted_support_round<false, Carryless><<<args->blocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
    }
  } else {
    rc_hosted_round_kernel<true, Carryless><<<args->blocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
  }
}

static inline bool rc_hosted_uses_factored_weights(HostedRelation relation) {
  return relation == HostedRelation::Straddle ||
         relation == HostedRelation::PortLink ||
         relation == HostedRelation::Carryless;
}

}  // namespace bjg

extern "C" int bjg_router_cycles_hosted_round(const bjg::RcHostedRound* args, void* stream) {
  using namespace bjg;
  const auto cuda_stream = cudaStream_t(stream);
  const auto mul = multiplier();
  if (!args->decoded) {
    rc_hosted_round_kernel<false><<<args->blocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
  } else if (args->relation == HostedRelation::Projected) {
    if (args->write != 0 || args->read != 0) {
      const uint64_t zero_fields = args->write != 0
          ? uint64_t(2) * args->columns * args->write_stride
          : uint64_t(args->columns) * args->read_stride;
      if (zero_fields != 0) {
        const auto zero_status = cudaMemsetAsync(
            reinterpret_cast<void*>(args->write != 0 ? args->write : args->read),
            0, size_t(zero_fields) * sizeof(F128), cuda_stream);
        if (zero_status != cudaSuccess) return zero_status;
      }
      constexpr uint32_t kProjScatterBlocks = 512;
      rc_hosted_projected_kernel<true><<<kProjScatterBlocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
      const auto scatter_status = cudaGetLastError();
      if (scatter_status != cudaSuccess) return scatter_status;
      rc_hosted_decoded<false>(args, cuda_stream, mul);
    } else {
      rc_hosted_decoded<false>(args, cuda_stream, mul);
      const auto dec_status = cudaGetLastError();
      if (dec_status != cudaSuccess) return dec_status;
      const uint32_t proj_blocks = args->blocks < 512u ? args->blocks : 512u;
      rc_hosted_projected_kernel<false><<<proj_blocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
      const auto proj_status = cudaGetLastError();
      if (proj_status != cudaSuccess) return proj_status;
      rc_hosted_projected_sparse_kernel<<<proj_blocks, kRcThreads, 0, cuda_stream>>>(*args, mul);
    }
  } else if (rc_hosted_uses_factored_weights(args->relation)) {
    rc_hosted_decoded<true>(args, cuda_stream, mul);
  } else {
    rc_hosted_decoded<false>(args, cuda_stream, mul);
  }
  const auto status = cudaGetLastError();
  if (status != cudaSuccess) return status;
  if (args->blocks > 1 || args->decoded) {
    rc_hosted_combine_kernel<<<1, kRcThreads, 0, cuda_stream>>>(*args, mul);
  }
  return cudaGetLastError();
}

extern "C" int bjg_router_cycles_hosted_endpoints(const bjg::RcHostedEndpoint* args, void* stream) {
  using namespace bjg;
  const auto cuda_stream = cudaStream_t(stream);
  const auto mul = multiplier();
  const uint32_t table = 1u << ((args->log_t + 1) / 2);
  rc_hosted_equality_kernel<<<(table + kRcThreads - 1) / kRcThreads, kRcThreads, 0, cuda_stream>>>(*args, mul);
  auto status = cudaGetLastError();
  if (status != cudaSuccess) return status;
  const uint32_t fields = args->wire_fields + args->cached;
  if (fields == 0) return cudaSuccess;
  const dim3 grid(kHostedEndpointBlocks, fields);
  if (rc_hosted_uses_factored_weights(args->relation)) {
    rc_hosted_endpoint_kernel<true><<<grid, kRcThreads, 0, cuda_stream>>>(*args, mul);
  } else {
    rc_hosted_endpoint_kernel<false><<<grid, kRcThreads, 0, cuda_stream>>>(*args, mul);
  }
  status = cudaGetLastError();
  if (status != cudaSuccess) return status;
  rc_hosted_endpoint_finish_kernel<<<fields, kRcThreads, 0, cuda_stream>>>(*args);
  return cudaGetLastError();
}

extern "C" int bjg_router_cycles_hosted_copy(const bjg::RcHostedCopy* args, void* stream) {
  using namespace bjg;
  rc_hosted_copy_kernel<<<(args->count + kRcThreads - 1) / kRcThreads, kRcThreads, 0, cudaStream_t(stream)>>>(*args);
  return cudaGetLastError();
}
