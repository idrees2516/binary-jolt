#pragma once

// A cooperative launch seals the projection output after the last CTA finishes.
// The wire node consumes that receipt once.

__device__ __forceinline__ bjc::PrimeWord warp_reduce_prime(bjc::PrimeWord v,
                                                            const bjc::PrimeConstants& p) {
#pragma unroll
  for (int offset = 16; offset > 0; offset >>= 1) {
    bjc::PrimeWord o;
    o.lo = __shfl_down_sync(0xffffffffu, static_cast<unsigned long long>(v.lo), offset);
    o.hi = __shfl_down_sync(0xffffffffu, static_cast<unsigned long long>(v.hi), offset);
    v = bjc::prime_add(v, o, p);
  }
  return v;
}

__device__ __forceinline__ void block_reduce_prime2(
    bjc::PrimeWord (&sum)[2],
    bjc::PrimeWord (&warp_sums)[bjc::REDUCE_WARPS][2],
    const bjc::PrimeConstants& p,
    bjc::PrimeWord* dst) {
  sum[0] = warp_reduce_prime(sum[0], p);
  sum[1] = warp_reduce_prime(sum[1], p);
  const unsigned lane = threadIdx.x & 31;
  const unsigned warp = threadIdx.x >> 5;
  if (!lane) {
    warp_sums[warp][0] = sum[0];
    warp_sums[warp][1] = sum[1];
  }
  __syncthreads();
  if (!warp) {
    bjc::PrimeWord v0 = lane < bjc::REDUCE_WARPS ? warp_sums[lane][0] : bjc::PrimeWord{};
    bjc::PrimeWord v1 = lane < bjc::REDUCE_WARPS ? warp_sums[lane][1] : bjc::PrimeWord{};
    v0 = warp_reduce_prime(v0, p);
    v1 = warp_reduce_prime(v1, p);
    if (!lane) {
      dst[0] = v0;
      dst[1] = v1;
    }
  }
  __syncthreads();
}

struct QueryRectOffsets {
  uint64_t state, cache, column;
};
constexpr unsigned QUERY_RECT_CACHE_CAP = 128;

__device__ __forceinline__ bjc_query::QueryPiece cached_query_piece(
    const BitzQueryArgs& a, uint64_t k, const QueryRectOffsets* cache, unsigned cached_count) {
  if (k < cached_count) {
    const auto* r = bjc_query::rectangle(a, k);
    return {k, r, bjc_query::cls(a, r[0]), cache[k].state, cache[k].cache, cache[k].column};
  }
  return bjc_query::piece(a, k);
}

__device__ __forceinline__ void fill_query_rect_cache(const BitzQueryArgs& a,
                                                      QueryRectOffsets* cache,
                                                      unsigned& cached_count) {
  const unsigned n = a.rectangles < QUERY_RECT_CACHE_CAP
      ? unsigned(a.rectangles) : QUERY_RECT_CACHE_CAP;
  if (!threadIdx.x) {
    uint64_t state_off = 0, col_off = 0;
    for (unsigned k = 0; k < n; ++k) {
      const auto* r = bjc_query::rectangle(a, k);
      const auto* c = bjc_query::cls(a, r[0]);
      const uint64_t width = uint64_t(1) << r[2];
      uint64_t size = 0;
      bjc_recipe::query_bank_words(bjc_query::QueryIndexOps{}, &width, c + 2, &size);
      cache[k] = {state_off, bjc_query::cache_offset(a, r[0]), col_off};
      state_off += size;
      col_off += width;
    }
  }
  cached_count = n;
  __syncthreads();
}

__device__ __noinline__ void query_prepare_phase(
    const BitzQueryArgs& a, uint64_t lane, uint64_t stride) {
  const uint64_t tasks = bjc_query::prepare_tasks(a);
  for (uint64_t i = lane; i < tasks; i += stride) bjc_query::prepare_task(a, i);
}

__device__ __noinline__ void query_column_weights_phase(const BitzQueryArgs& a) {
  bjc_query::column_weights(a);
}

__device__ __noinline__ void query_column_sums_phase(const BitzQueryArgs& a) {
  bjc_query::column_sums<bjc::REDUCE_THREADS>(a);
}

__device__ __noinline__ void query_pieces_cached_phase(
    const BitzQueryArgs& a, uint64_t lane, uint64_t stride,
    const QueryRectOffsets* cache, unsigned cached_count) {
  for (uint64_t k = 0; k < a.rectangles; ++k) {
    const auto piece = cached_query_piece(a, k, cache, cached_count);
    const uint64_t tasks = bjc_query::piece_tasks(a, piece);
    for (uint64_t i = lane; i < tasks; i += stride) bjc_query::piece_task(a, piece, i);
  }
}

__device__ __noinline__ void outer_prepare_phase(
    const BitzCompactArgs& base, const bjc_bitz::StatisticsWorkspace& w, uint64_t bits_p3,
    uint64_t r, const bjc::PrimeWord* prev_challenge) {
  __shared__ BitzCompactArgs sa;
  __shared__ uint64_t eq_tasks;
  __shared__ uint64_t bind_tasks;
  const uint64_t lane = forest_rank(), stride = forest_size();
  if (!threadIdx.x) {
    sa = base;
    const uint64_t inner_size = sa.n[6], size = uint64_t(1) << (sa.n[5] - r - 1);
    eq_tasks = inner_size + size / inner_size;
    sa.operation = CompactOperation::Equality;
  }
  __syncthreads();
  for (uint64_t i = lane; i < eq_tasks; i += stride) bjc_compact::task(sa, i);
  __syncthreads();
  if (!threadIdx.x) {
    sa.operation = r ? CompactOperation::Bind : CompactOperation::WideForms;
    sa.endpoint_one = 0;
    sa.p[10] = bits_p3;
    sa.p[11] = w.forms;
    if (r) {
      --sa.n[4];
      sa.p[6] = base.p[5];
      sa.p[5] = r % 2 ? w.even : w.odd;
      sa.challenge = *prev_challenge;
    }
    uint64_t tasks = 0;
    for (uint64_t i = 0; i < sa.n[1]; ++i) {
      const auto* c = bjc_compact::cls(sa, i);
      if (r || bjc_bigint::wide(c))
        tasks += c[8] * (1 + (r ? bjc_compact::next_prefix(c, sa.n[4]) : c[2]));
    }
    bind_tasks = tasks;
  }
  __syncthreads();
  for (uint64_t i = lane; i < bind_tasks; i += stride) bjc_compact::task(sa, i);
}

__device__ __noinline__ void outer_round_phase(
    const BitzCompactArgs& base, const bjc::PrimeConstants& p,
    unsigned active_blocks, bjc::PrimeWord* reduction) {
  __shared__ BitzCompactArgs sa;
  __shared__ bjc::PrimeWord warp_sums[bjc::REDUCE_WARPS][2];
  if (!threadIdx.x) sa = base;
  __syncthreads();
  const uint64_t lane = forest_rank();
  const uint64_t tasks = sa.n[0];
  bjc::PrimeWord sum[2]{};
  const uint64_t active_stride = uint64_t(active_blocks) * blockDim.x;
  for (uint64_t i = lane; i < tasks; i += active_stride) {
    bjc::PrimeWord value[2];
    bjc_compact::round_task(sa, i, value);
    sum[0] = bjc::prime_add(sum[0], value[0], p);
    sum[1] = bjc::prime_add(sum[1], value[1], p);
  }
  block_reduce_prime2(sum, warp_sums, p, reduction + 2 * blockIdx.x);
}

__device__ __noinline__ void inner_round_phase(
    const BitzQueryArgs& base, const bjc::PrimeConstants& p,
    unsigned active_blocks, const QueryRectOffsets* cache, unsigned cached_count,
    bjc::PrimeWord* reduction) {
  __shared__ BitzQueryArgs sa;
  __shared__ bjc::PrimeWord warp_sums[bjc::REDUCE_WARPS][2];
  if (!threadIdx.x) sa = base;
  __syncthreads();
  const uint64_t rect_packets = sa.rectangles * sa.tiles;
  const uint64_t total_packets = rect_packets + 1;
  bjc::PrimeWord sum[2]{};
  for (uint64_t packet = blockIdx.x; packet < total_packets; packet += active_blocks) {
    if (packet < rect_packets) {
      const uint64_t k = packet / sa.tiles, tile = packet % sa.tiles;
      const auto* rect = bjc_query::rectangle(sa, k);
      if (bjc_query::phase(rect, sa.bound) == bjc_query::QueryPhase::Point) continue;
      bjc_query::round_packet_piece(
          sa, cached_query_piece(sa, k, cache, cached_count), tile, threadIdx.x, blockDim.x, sum);
    } else {
      bjc_query::round_packet(sa, packet, threadIdx.x, blockDim.x, sum);
    }
  }
  block_reduce_prime2(sum, warp_sums, p, reduction + 2 * blockIdx.x);
}

struct StatisticsSource {
  using U = uint64_t;
  using Word = bjc::PrimeWord;
  BitzCompactArgs outer;
  BitzQueryArgs inner;

  BJC_BATCH bool valid(const bjc_bitz::Arithmetic& front, const bjc_bitz::FqTiles& t) const {
    const auto& p = front.selected.prime;
    const auto& bits = front.input.bits;
    const auto& shape = front.input.shape;
    const auto classes = front.input.catalogue.classes;
    if (!classes || classes > bits.rectangles) return false;
    const auto& w = front.input.workspace;
    const auto& jobs = front.prime_receipt.descriptors;
    const bool first = t.phase == bjc_bitz::Phase::Outer;
    const auto& constants = first ? outer.constants : inner.constants;
    if (!bjc::prime_zero(prime_sub_raw(constants.q,p.q)) ||
        !bjc::prime_zero(prime_sub_raw(constants.r,p.r)) ||
        !bjc::prime_zero(prime_sub_raw(constants.r2,p.r2)) ||
        constants.neg_q_inv != p.neg_q_inv) return false;
    if (!first)
      return inner.p[0] == bits.p[0] && inner.p[10] == bits.p[3] &&
          inner.p[5] == w.rho && inner.p[6] && inner.p[6] == w.weights &&
          inner.p[7] == w.state && inner.p[11] == w.metadata && (!shape.wide || w.metadata) &&
          inner.p[2] == U(jobs.equations) && inner.p[3] == U(jobs.terms) &&
          inner.classes == classes && inner.operation == 5 && bjc_query::slot_valid(inner) && inner.bound == t.index &&
          inner.log_bits == shape.bits && inner.log_slots == shape.slots &&
          inner.p[1] == bits.p[1] && inner.p[4] == bits.p[2] && inner.p[5] && inner.p[7] &&
          inner.p[8] && inner.p[8] == w.query_base && inner.columns == w.columns &&
          inner.max_width && inner.max_width == w.width && inner.max_width <= (U(1) << shape.bits) &&
          bjc_query::scratch(inner) == t.pairs &&
          inner.rectangles == bits.rectangles && inner.tiles && inner.tiles <= 32 &&
          inner.rectangles <= 4095 / inner.tiles && t.count == inner.rectangles*inner.tiles+1;
    const auto* n = outer.n;
    if (outer.p[4] != w.tau || outer.p[7] != w.equality ||
        (t.index ? outer.p[5] != (t.index%2 ? w.odd : w.even) : outer.p[11] != w.forms) ||
        outer.operation != (t.index ? CompactOperation::Round : CompactOperation::FirstRound) ||
        !bjc_compact::slot_valid(outer) || !t.tau || outer.endpoint_one != unsigned(bjc::prime_zero(*t.tau)) ||
        outer.p[0] != bits.p[0] || outer.p[1] != bits.p[1] || outer.p[2] != U(jobs.equations) ||
        outer.p[3] != U(jobs.terms) || !outer.p[4] || !outer.p[7] ||
        outer.p[t.count == 1 ? 9 : 8] != U(t.pairs) ||
        (t.index ? !outer.p[5] : shape.wide && !outer.p[11]) ||
        n[1] != classes || n[2] > jobs.equation_words/15 ||
        n[3] != shape.equations || n[4] != t.index || n[5] != shape.slots ||
        t.index >= shape.slots || n[6] != (U(1) << ((shape.slots-t.index-1)/2)) || n[7] != t.count) return false;
    U tasks;
    return outer_tasks(tasks) && n[0] == tasks;
  }

  BJC_BATCH bool outer_tasks(U& tasks) const {
    const auto* n = outer.n;
    tasks = n[1]*n[3];
    for (U i = 0; i < n[1]; ++i) {
      const auto* c = bjc_compact::cls(outer,i);
      if (c[7] > n[2] || c[8] > n[2]-c[7] || c[8] > n[3]) return false;
      if (bjc_compact::capacity(c,n[4]) > 1)
        tasks += c[8]*bjc_compact::next_prefix(c,n[4]);
    }
    return true;
  }

  __device__ __noinline__ bjc_bitz::Status columns_precheck(
      bjc_bitz::Arithmetic& front, const bjc_bitz::FqTiles& t) const {
    using namespace bjc_bitz;
    const auto status = front.check(Step::Fq);
    if (status != Status::Ok) return status;
    if (t.phase != Phase::Inner || t.index || front.query_columns.owner) return Status::Order;
    if (!front.current_tiles(t) || !front.placed_tiles(t) || !valid(front,t)) return Status::BadPlan;
    ResidentBlock grid;
    if (!front.check_coordinates(grid,true)) return Status::Stale;
    return Status::Ok;
  }

  __device__ __noinline__ bjc_bitz::Status columns_postcheck(
      bjc_bitz::Arithmetic& front, const bjc_bitz::FqTiles& t) const {
    using namespace bjc_bitz;
    ResidentBlock grid;
    const auto complete = front.check(Step::Fq);
    if (complete != Status::Ok) return complete;
    if (!front.check_coordinates(grid,false)) return Status::Stale;
    if (!grid.rank()) front.query_columns = {&front,t.generation,front.rounds.claims.sequence,
                                             inner.tiles*inner.columns,bjc_query::scratch(inner)};
    grid.sync();
    return Status::Ok;
  }

  BJC_BATCH bjc_bitz::Status columns(bjc_bitz::Arithmetic& front, const bjc_bitz::FqTiles& t) const {
    using namespace bjc_bitz;
    const auto status = columns_precheck(front, t);
    if (status != Status::Ok) return status;
    ResidentBlock grid;
    __shared__ BitzQueryArgs sa;
    if (!threadIdx.x) sa = inner;
    __syncthreads();
    if (sa.p[11]) {
      if (!threadIdx.x) {
        sa.operation = 3;
        sa.reserved = 1;
      }
      __syncthreads();
      query_prepare_phase(sa, grid.rank(), grid.size());
      grid.sync();
      if (!threadIdx.x) sa.reserved = 0;
      __syncthreads();
    }
    query_column_weights_phase(sa);
    grid.sync();
    query_column_sums_phase(sa);
    grid.sync();
    return columns_postcheck(front, t);
  }

  BJC_BATCH static void query_state(BitzQueryArgs a, U index, Word previous, U lane, U stride) {
    if (index) {
      a.bound = index-1;
      a.challenge = previous;
      a.operation = 3;
      if (a.bound < 64 && (U(1)<<a.bound) < a.max_width) {
        for (U i = lane; i < bjc_query::prepare_tasks(a); i += stride) bjc_query::prepare_task(a,i);
        if (stride > 1) forest_sync();
      }
    }
    a.operation = index ? 4 : 2;
    for (U k = 0; k < a.rectangles; ++k) {
      const auto piece = bjc_query::piece(a,k);
      const U tasks = bjc_query::piece_tasks(a,piece);
      for (U i = lane; i < tasks; i += stride) bjc_query::piece_task(a,piece,i);
    }
  }

  __device__ __noinline__ static void query_state_cached(
      const BitzQueryArgs& base, U index, const Word* point,
      const QueryRectOffsets* cache, unsigned cached_count) {
    __shared__ BitzQueryArgs sa;
    const U lane = forest_rank(), stride = forest_size();
    if (!threadIdx.x) {
      sa = base;
      if (index) {
        sa.bound = index - 1;
        sa.challenge = point[index - 1];
        sa.operation = 3;
      }
    }
    __syncthreads();
    if (index && sa.bound < 64 && (U(1) << sa.bound) < sa.max_width) {
      query_prepare_phase(sa, lane, stride);
      if (stride > 1) forest_sync();
    }
    if (!threadIdx.x) sa.operation = index ? 4 : 2;
    __syncthreads();
    query_pieces_cached_phase(sa, lane, stride, cache, cached_count);
  }
};
