#pragma once

// Included inside bjc_tree. Each generation uses the occupancy computed by
// the dry run, including a single physical slot per repeated nonzero run.
#include "forest/grid.cuh"
struct ForestGeneration { uint64_t work, representatives, spans, reserved; };

BJC_BATCH bool forest_block() {
  return blockDim.x == bjc::REDUCE_THREADS && blockDim.y == 1 && blockDim.z == 1 &&
      gridDim.x <= 4096 && gridDim.y == 1 && gridDim.z == 1 &&
      cooperative_groups::this_grid().is_valid();
}

struct ForestBank {
  using U = uint64_t;
  using Map = bjc_intervals::Map;
  const bjc_bitz::Arithmetic* owner;
  U generation;
  unsigned forest, levels;
  const ForestGeneration* plan;
  Map initial, maps[2];
  F128 *bank[2], *bases, *roots;
  U capacity[2], base_capacity, root_capacity;
  BitzBitViewArgs bits;
  unsigned row_log, column_log, table_log;
  F128 *patterns[2], *partials, *point, *equality;
  U pattern_capacity[2], partial_capacity, point_capacity, equality_capacity;
  U *stripes, stripe_words;
  Map tiles;
  BatchStep produced;
  const F128* destination;

  BJC_BATCH bool valid(const Map& map, unsigned k) const {
    if (k >= levels || !plan || !map.spans || map.length > map.capacity || !map.length)
      return false;
    const auto& expected = plan[k];
    return map.work == expected.work && map.representatives == expected.representatives &&
        expected.spans == map.length && !expected.reserved &&
        map.spans[map.length-1].end == (U(1) << (column_log-k));
  }

#include "forest/patterns.cuh"

  BJC_BATCH BatchStatus start(const BatchCursor& b, const bjc_bitz::Arithmetic& front,
                             unsigned index, F128* out) {
    if (!forest_block() || (U(bank[0]) | U(bank[1])) % 32) return BatchStatus::Geometry;
    if (!batch_matches(b,front) || index >= b.forests || !out || !b.point ||
        b.point_capacity < b.columns || front.check(bjc_bitz::Step::Forest) != bjc_bitz::Status::Ok)
      return BatchStatus::Stale;
    const auto& shape = b.shapes[index];
    const U rows = U(1) << shape.rows;
    if (b.table_log >= 32 || (1u << b.table_log) >= 32) return BatchStatus::Geometry;
    if (levels != shape.columns+1 || base_capacity < rows || root_capacity < initial.work ||
        !bases || !roots || !bank[0] || !bank[1] || bank[0] == bank[1] ||
        !maps[0].spans || !maps[1].spans || maps[0].spans == maps[1].spans ||
        maps[0].spans == initial.spans || maps[1].spans == initial.spans) return BatchStatus::Geometry;
    const auto& source = front.occupancy[index/2];
    if (!source.spans || source.length != initial.length || !initial.spans ||
        source.length > source.capacity || initial.length > initial.capacity)
      return BatchStatus::Geometry;
    for (U i = 0; i < initial.length; ++i)
      if (source.spans[i].end != initial.spans[i].end ||
          source.spans[i].recipe != initial.spans[i].recipe) return BatchStatus::Stale;
    BitzBitViewArgs view = front.input.bits;
    if (index) {
      const auto& aux = front.aux[(index-1)/2];
      if (!batch_sealed(front,(index-1)/2,b.generation) ||
          aux.count*128 != rows << shape.columns) return BatchStatus::Stale;
      view = {{U(aux.data),0,0,0},0,0,0};
    }
    if (!forest_rank()) {
      owner = &front;
      generation = b.generation;
      forest = index;
      row_log = shape.rows;
      column_log = shape.columns;
      table_log = b.table_log;
      bits = view;
      produced = {};
      destination = nullptr;
    }
    forest_sync();
    if (!valid(initial,0)) return BatchStatus::Geometry;
    U work = 0, reps = 0, end = 0;
    for (U i = 0; i < initial.length; ++i) {
      const auto& span = initial.spans[i];
      if (span.first != end || span.end <= end || span.base != work) return BatchStatus::Geometry;
      work += span.jobs();
      reps += span.recipe > 1;
      end = span.end;
    }
    if (work != initial.work || reps != initial.representatives) return BatchStatus::Geometry;
    for (U i = forest_rank(); i < rows; i += forest_size())
      bases[i] = batch_base(batch_lift(front,index,unsigned(i)));
    forest_sync();
    const unsigned top = row_log%2 ? 1 : 2;
    const unsigned height = row_log-top;
    const unsigned width = 1u << (height < table_log ? height : table_log);
    bjc_intervals::Equality eq{};
    if (!subsets(height) || !weights(b,0,0,eq)) return BatchStatus::Geometry;
    F128 sum[1]{};
    start_roots_dev(eq,width,sum);
    if (!forest_rank()) sum[0] = f128_add(sum[0],BatchOne);
    if (!forest_sum(sum,partials,partial_capacity,initial.work,out)) return BatchStatus::Geometry;
    return BatchStatus::Ok;
  }

  static BJC_BATCH const bjc_intervals::Span& cached_find_physical(
      const Map& map, U index, unsigned& si) {
    if (si < map.length) {
      const auto& s = map.spans[si];
      const U hi = s.base + s.jobs();
      if (index >= s.base && index < hi) return s;
      if (si + 1 < map.length && index >= hi) {
        const auto& n = map.spans[si + 1];
        if (index < n.base + n.jobs()) { ++si; return n; }
      }
    }
    const auto& found = map.find<true>(index);
    const U pos = static_cast<U>(&found - map.spans);
    si = pos < 0xffffffffu ? unsigned(pos) : 0xffffffffu;
    return found;
  }

  BJC_BATCH F128 column_product(U col, unsigned width, bjc::BitzBitReader& reader) const {
    const U rows = U(1) << row_log;
    const unsigned chunk = rows < 64 ? unsigned(rows) : 64;
    const U bit_base = col << row_log;
    const uint64_t* flat_words =
        !bits.compact && !bits.bit_offset && row_log >= 6
            ? reinterpret_cast<const uint64_t*>(bits.p[0]) + (bit_base >> 6)
            : nullptr;
    F128 result = BatchOne;
    bool has_value = false;
    for (U offset = 0; offset < rows; offset += chunk) {
      const U word = flat_words
          ? flat_words[offset >> 6]
          : bjc::bitz_bits(bits, bit_base + offset, chunk, reader);
      if (!word) continue;
      if (width == 8) {
        U remaining = word;
        const U base_chunk = offset >> 3;
        while (remaining) {
#ifdef __CUDA_ARCH__
          const unsigned p = unsigned(__ffsll(static_cast<long long>(remaining)) - 1) >> 3;
#else
          const unsigned p = unsigned(__builtin_ctzll(remaining)) >> 3;
#endif
          const unsigned byte = unsigned((remaining >> (8 * p)) & 255);
          remaining &= ~(U(255) << (8 * p));
          const F128 part = patterns[0][((base_chunk + p) << 8) + byte];
          result = has_value ? f128_mul(result, part) : part;
          has_value = true;
        }
      } else {
        const unsigned mask = (1u << width) - 1;
        for (unsigned k = 0; k < chunk; k += width) {
          const unsigned val = unsigned((word >> k) & mask);
          if (!val) continue;
          const F128 part = patterns[0][(((offset + k) / width) << width) + val];
          result = has_value ? f128_mul(result, part) : part;
          has_value = true;
        }
      }
    }
    return result;
  }

  __device__ __noinline__ void start_roots_dev(const bjc_intervals::Equality& eq,
                                               unsigned width, F128 (&sum)[1]) const {
    __shared__ uint64_t staged_runs[128 * bjc::BITZ_RUN_WORDS];
    const bool stage = bits.compact == 1 && bits.rectangles <= 128;
    if (stage) {
      for (unsigned r = threadIdx.x; r < bits.rectangles; r += blockDim.x)
        bjc::bitz_run(bits, r, staged_runs + r * bjc::BITZ_RUN_WORDS);
    }
    __syncthreads();
    bjc::BitzBitReader reader{stage ? staged_runs : nullptr, ~U(0)};
    const U chunks = (initial.work + 255) >> 8;
    const U cpb = chunks ? (chunks + gridDim.x - 1) / gridDim.x : 0;
    const U first_chunk = U(blockIdx.x) * cpb;
    if (first_chunk < chunks) {
      const U last_chunk = first_chunk + cpb < chunks ? first_chunk + cpb : chunks;
      const U end_i = (last_chunk << 8) < initial.work ? (last_chunk << 8) : initial.work;
      unsigned si = 0;
      for (U i = (first_chunk << 8) + threadIdx.x; i < end_i; i += 256) {
        const auto& span = cached_find_physical(initial, i, si);
        const U col = span.first + i - span.base;
        const F128 value = column_product(col, width, reader);
        roots[i] = value;
        const auto mass = eq.mass(col, span.recipe == 1 ? col + 1 : span.end);
        sum[0] = f128_add(sum[0], f128_mul(mass, f128_add(value, BatchOne)));
      }
    }
  }

  template<unsigned A>
  struct Reader {
    const ForestBank& storage;
    const Map& map;
    const F128* values;
    U span;
    unsigned packed;

    BJC_BATCH void read(U group, U column, F128 (&out)[A]) const {
      if (values) {
        bjc_intervals::Bank<A>{map,values}.read(group,column,out);
        return;
      }
      if constexpr (A == 1) {
        const auto& run = storage.initial.find<false>(column);
        out[0] = !run.recipe ? BatchOne :
            storage.roots[run.base+(run.recipe == 1 ? column-run.first : 0)];
      } else {
        storage.packed_read<A>(group,column,span,packed,out);
      }
    }
  };

  struct Round {
    const Map& current;
    U groups, span;
    unsigned height, parents, stop, k, prior, first, side;
    bool stored;
  };

  BJC_BATCH Round geometry(const BatchCursor& b) const {
    const auto& shape = b.shapes[forest];
    const unsigned height = row_log-shape.children[b.layer].bits;
    const unsigned parents = batch_parent_bits(b,forest);
    const unsigned stop = b.columns+parents;
    const unsigned k = b.next < column_log ? b.next : column_log+b.next-b.columns;
    const unsigned prior = b.next == b.columns && column_log ? column_log-1 : b.next-1;
    const unsigned first = shape.children[b.layer].packed;
    const auto& current = !k || !column_log ? initial : maps[((k < column_log ? k : column_log)-1)%2];
    const U groups = U(1) << (parents-(k > column_log ? k-column_log : 0));
    const U span = U(1) << height;
    const unsigned side = (k-first)%2;
    const bool stored = k >= first;
    return {current,groups,span,height,parents,stop,k,prior,first,side,stored};
  }

  BJC_BATCH BatchStatus check_round(const BatchCursor& b, F128* reply, unsigned arity) const {
    const auto step = BatchStep{&b,b.generation,b.layer,b.next};
    if (b.front != owner || generation != b.generation || !batch_current(b,step) ||
        forest >= b.forests || b.stage != BatchStage::Rounds || !reply ||
        arity != batch_arity(b,forest)) return BatchStatus::Stale;
    const auto& shape = b.shapes[forest];
    if (row_log != shape.rows || column_log != shape.columns) return BatchStatus::Stale;
    const auto expected = !forest ? owner->input.bits :
        BitzBitViewArgs{{U(b.sources[(forest-1)/2]),0,0,0},0,0,0};
    if (bits.rectangles != expected.rectangles || bits.bit_offset != expected.bit_offset ||
        bits.compact != expected.compact) return BatchStatus::Stale;
    for (unsigned i = 0; i < 4; ++i)
      if (bits.p[i] != expected.p[i]) return BatchStatus::Stale;
    const unsigned stop = b.columns+batch_parent_bits(b,forest);
    if (b.next > stop || (b.next >= column_log && b.next < b.columns)) return BatchStatus::Order;
    const auto r = geometry(b);
    if ((r.k && (produced.owner != &b || produced.generation != generation ||
        produced.layer != b.layer || produced.index != r.prior)) ||
        (!r.k && produced.owner && produced.layer >= b.layer)) return BatchStatus::Order;
    if (arity == 1 ? r.first != 1 :
        r.first > column_log || (r.first && r.first+r.height > table_log+1))
      return BatchStatus::Geometry;
    if (!valid(r.current,r.k < column_log ? r.k : column_log) ||
        (r.stored && capacity[r.side] < r.groups*r.current.work*arity)) return BatchStatus::Geometry;
    return BatchStatus::Ok;
  }
};
