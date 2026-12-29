#pragma once

#define BJC_INTERVAL __device__ __forceinline__
#include "bitz/tree/tree.cuh"

namespace bjc_intervals {
using bjc::F128;
using bjc::f128_add;
using bjc::f128_mul;
using U = uint64_t;
constexpr F128 One{1, 0};

// A recipe identifies one rectangle slice and phase. 0 is identity, 1 is explicit.
struct Span {
  U first, end, base, recipe;

  BJC_INTERVAL U jobs() const { return recipe == 1 ? end - first : U(recipe != 0); }
};
static_assert(sizeof(Span) == 32);

struct Map {
  Span* spans;
  U capacity, length, work, representatives;

  BJC_INTERVAL bool append(U end, U recipe) {
    const U first = length ? spans[length - 1].end : 0;
    if (first == end) return true;
    if (end < first) return false;
    if (length && spans[length - 1].recipe == recipe) {
      spans[length - 1].end = end;
      if (recipe == 1) work += end - first;
    } else {
      if (length == capacity) return false;
      spans[length++] = {first, end, work, recipe};
      work += spans[length - 1].jobs();
      representatives += recipe > 1;
    }
    return true;
  }

  // Binary searches use exclusive ends. An identity has no physical address.
  template<bool Physical>
  BJC_INTERVAL const Span& find(U index) const {
    U lo = 0, hi = length;
    while (lo < hi) {
      const U mid = lo + (hi - lo) / 2;
      const Span& run = spans[mid];
      if ((Physical ? run.base + run.jobs() : run.end) <= index) lo = mid + 1;
      else hi = mid;
    }
    return spans[lo];
  }
};

// One lane builds the next generation from the previous endpoints before use.
// Only fully contained groups share a recipe. An odd edge is a real pair.
BJC_INTERVAL bool regroup(const Map& in, U width, Map& out, U work, U representatives) {
  if (!in.length || in.length > in.capacity || in.spans == out.spans || !width ||
      (width & (width - 1))) return false;
  out.length = out.work = out.representatives = 0;
  U end = 0, count = 0, reps = 0;
  for (U i = 0; i < in.length; ++i) {
    const auto& run = in.spans[i];
    if (end != run.first || run.end <= end || run.end > (U(1) << 48) ||
        run.base != count) return false;
    end = run.end;
    count += run.jobs();
    reps += run.recipe > 1;
    const U lo = run.first / width + U(run.first % width != 0), hi = end / width;
    if (lo < hi && (!out.append(lo, 1) || !out.append(hi, run.recipe))) return false;
  }
  return count == in.work && reps == in.representatives && !(end % width) &&
         out.append(end / width, 1) && out.work == work && out.representatives == representatives;
}

// Prefixes are sums over aligned binary blocks. Free coordinates have mass one.
BJC_INTERVAL F128 prefix(const F128* point, unsigned vars, U end) {
  if (end == (U(1) << vars)) return One;
  F128 fixed = One, sum{};
  for (unsigned i = vars; i--;) {
    const F128 zero = f128_add(One, point[i]);
    if ((end >> i) & 1) {
      sum = f128_add(sum, f128_mul(fixed, zero));
      fixed = f128_mul(fixed, point[i]);
    } else fixed = f128_mul(fixed, zero);
  }
  return sum;
}

struct Equality {
  const F128 *point, *halves;
  unsigned vars, inner_log;

  BJC_INTERVAL F128 mass(U first, U end) const {
    if (end == first + 1 && halves) {
      const U inner = U(1) << inner_log;
      return f128_mul(halves[first & (inner - 1)], halves[inner + (first >> inner_log)]);
    }
    F128 out{};
#ifdef __CUDA_ARCH__
#pragma unroll 1
#endif
    for (unsigned s = 0; s < 2; ++s) out = f128_add(out, prefix(point, vars, s ? first : end));
    return out;
  }
};

template<unsigned A, bool ReadOnly = false>
struct Bank {
  const Map& map;
  const F128* values;

  BJC_INTERVAL void read_run(const Span& run, U group, U column, F128 (&v)[A]) const {
    if (!run.recipe) {
      for (auto& x : v) x = One;
    } else {
      const U rank = run.base + (run.recipe == 1 ? column - run.first : 0);
      if constexpr (ReadOnly) bjc_tree::load_row_ro<A>(values + (group * map.work + rank) * A, v);
      else bjc_tree::load_row<A>(values + (group * map.work + rank) * A, v);
    }
  }

  BJC_INTERVAL void read(U group, U column, F128 (&v)[A]) const {
    read_run(map.find<false>(column),group,column,v);
  }

  BJC_INTERVAL void read_pair_at(const Span& run, U group, U column, F128 (&lo)[A], F128 (&hi)[A]) const {
    read_run(run,group,column,lo);
    // Spans partition all columns, including identities. The adjacent
    // column is in this span or the very next one.
    if (column+1 == run.end) read_run(*(&run+1),group,column+1,hi);
    else if (run.recipe == 1) read_run(run,group,column+1,hi);
    else for (unsigned i = 0; i < A; ++i) hi[i] = lo[i];
  }
};

} // namespace bjc_intervals
#undef BJC_INTERVAL
