#pragma once

namespace bjg {
struct RamAddressControlArgs {
  const F128* draws[32];
  F128* phase_eq;
  F128* address_eq;
  F128* binds;
  F128* protection;
  const F128* ranges;
  const F128* gamma;
  const F128* q;
  uint32_t phase, round, recent, ranges_count, new_phase, address_bits;
};

__host__ __device__ inline uint64_t ram_split_size(unsigned bits) {
  return (uint64_t(1) << (bits / 2)) + (uint64_t(1) << (bits - bits / 2));
}

template <class Coordinate>
__device__ inline void ram_address_eq(const F128Mul& mul, Coordinate draw, unsigned bits,
                                      F128* table) {
  __shared__ F128 s_coords[32];
  if (threadIdx.x < bits) s_coords[threadIdx.x] = draw(threadIdx.x);
  __syncthreads();
  const unsigned low = bits / 2;
  const uint64_t low_count = uint64_t(1) << low;
  const uint64_t total = ram_split_size(bits);
  for (uint64_t i = global_thread(); i < total; i += grid_stride()) {
    const bool high_half = i >= low_count;
    const unsigned first = high_half ? low : 0;
    const unsigned last = high_half ? bits : low;
    const uint64_t index = high_half ? i - low_count : i;
    F128 value{1, 0};
    for (unsigned bit = first; bit < last; ++bit) {
      const F128 x = s_coords[bit];
      const F128 factor = bjc::f128_add(x, F128{1u ^ ((index >> (bit - first)) & 1u), 0});
      value = mul(value, factor);
    }
    table[i] = value;
  }
  __syncthreads();
}

__device__ inline void address_controls(const RamAddressControlArgs& args, F128Mul mul) {
  ram_address_eq(mul, [&](unsigned bit) { return *args.draws[bit]; }, args.round, args.address_eq);
  if (args.q && args.ranges_count)
    ram_address_eq(mul, [&](unsigned bit) { return args.q[args.round + 1 + bit]; },
                   args.address_bits - args.round - 1, args.phase_eq);
  const uint64_t i = global_thread();
  if (i < args.recent) args.binds[i] = *args.draws[args.round - args.recent + i];
  if (args.ranges_count == 0) return;
  const F128 gamma = *args.gamma;
  if (i == 0) args.protection[0] = gamma;
  if (i >= 2u * args.ranges_count) return;
  const F128 range = args.ranges[i / 2];
  uint64_t boundary = (i & 1) ? range.hi : range.lo;
  F128 low{0, 0};
  for (unsigned bit = 0; bit < args.round; ++bit) {
    const F128 x = *args.draws[bit];
    const F128 other = bjc::f128_add(F128{1, 0}, x);
    low = (boundary & 1) ? bjc::f128_add(other, mul(x, low)) : mul(other, low);
    boundary >>= 1;
  }
  args.protection[1 + 2 * i] = F128{boundary, 0};
  args.protection[2 + 2 * i] = mul(gamma, low);
}
}  // namespace bjg

namespace grouped_ram {
using bjc::F128;
using bjg::RawHistory;

struct RamPortArgs {
  uint64_t cycles, occurrences, reads, writers, deltas, q;
  uint64_t entries, occupied_cycles, read_count, writer_count;
  F128 q_prefix;
};
struct RamPortCycleArgs {
  uint64_t groups, family_offsets, family_groups, projected;
  uint64_t group_reads, prefixes, writer_cycles, writer_weights;
  uint64_t group_count, family_count, writer_groups, writer_families;
  F128 eq_prefix, point;
};
struct RamArgs {
  uint64_t p[25];
  uint64_t n[13];
  uint32_t x[32];
  F128 suffix_mass;
  RamPortArgs ports;
  RamPortCycleArgs port_cycle;
};
static_assert(sizeof(RamArgs) == 672, "RamArgs ABI");

struct AddressStage {
  RamArgs args;
  RawHistory raw;
  bjg::RamAddressControlArgs controls;
};
static_assert(sizeof(AddressStage) == 1848);

// Bit 31 tags a compacted native read (non-occupied) or a port row (occupied).
constexpr uint64_t TAGGED_ROW = 1ull << 31;
// Bit 62 tags a compacted native read in occupied mode (address_bits <= 30).
constexpr uint64_t COMPACT_ROW = 1ull << 62;
}  // namespace grouped_ram
