#pragma once

// All addresses are device addresses. The Rust binding pins the proof's
// immutable shape descriptors and the entire pair of overlaid projection workspaces.
struct FrontPlan {
  uint64_t ticket, generation, source;
  struct { uint64_t ticket, primary, secondary; } scatter;
  uint64_t tape, retired;
  BitzBitViewArgs bits;
  bjc_records::PlacedM placed;
  uint64_t catalogue, windows, classes;
  bjc_bitz::CoefficientJobs jobs;
  uint64_t fq, fq_fields, subsets, subset_fields, terminal, terminal_fields, auxiliary, auxiliary_words;
  uint64_t slots, bits_log, equation_slots, levels, native_count, wide_count, wide_words;
  unsigned dimensions[8], row_log[8];
  bjc::PrimeWord remaining, sieve, product, permutation;
  uint64_t absorb_pos, squeeze_pos, tiles, outer_pairs;
};
static_assert(sizeof(FrontPlan) == 592);

struct FrontStorage {
  using U = uint64_t;
  using Word = bjc::PrimeWord;
  using Status = bjc_bitz::Status;

  bjc_bitz::Arithmetic front;
  bjc_bitz::Scatter scatter;
  FrontPlan plan;
  Word tau[52], rho[60], point[48], wire[3*96], reduction[512], final_pair[2], abc[12];
  unsigned retired;
  struct GrindState {
    unsigned long long seed[25];
    unsigned long long first, end;
    unsigned long long minima[2];
    unsigned found_max[2];
    unsigned nonce_word, bits, active, next_active;
    bjc_bitz::PrimeMeter meter;
    bjc_bitz::Site projection;
    uint64_t prime_first;
    unsigned term_count;
    bool fixed;
    bjc_bitz::FormConstant terms[3*bjc_bitz::AbsorbedClaims::MaxEquations];
  };
  GrindState grind;
  bjc_bitz::PrimePlan prime_plan;
  bjc_bitz::Borrowed borrowed_scratch;
  BitzCompactArgs outer_scratch;
  uint64_t grind_nonce;
  bool grind_found;
  bool setup_empty;

  // Bound all mutable destinations before publishing any packet. Outer and
  // inner workspaces share their allocation only after the last ABC read.
  BJC_BATCH bool workspace(StatisticsSource& source, const bjc::PrimeConstants& p) {
    const auto& a = plan;
    auto& w = scatter.workspace;
    auto& inner = source.inner;
    auto& outer = source.outer;
    if (!a.fq || !a.fq_fields || a.fq_fields > (UINT64_MAX-a.fq)/sizeof(Word) ||
        !a.tiles || a.tiles > 32 || a.outer_pairs > 4096 || !a.classes ||
        a.classes > a.bits.rectangles || a.bits.rectangles > 4095/a.tiles ||
        !a.bits.p[1] || !a.bits.p[2]) return false;
    U initial = 0, banks[2]{}, equations = 0, native = 0, wide = 0;
    for (U i = 0; i < a.classes; ++i) {
      const auto* c = bjc_compact::words(a.bits.p[1])+bjc_compact::CLASS_WORDS*i;
      if (!c[2] || c[2] > c[3] || c[3] > (U(1)<<a.slots) || (c[3] & (c[3]-1)) ||
          c[7] != equations || c[8] > a.equation_slots || c[9] > (U(1)<<a.slots)-c[3])
        return false;
      if (bjc_bigint::wide(c)) wide += c[2];
      else native += c[2];
      for (U j = 0; j < c[8]; ++j) {
        if (equations >= a.jobs.equation_words/15) return false;
        const auto* e = a.jobs.equations + 15*equations++;
        if (bjc_bigint::wide(c)) {
          if (e[0] != initial) return false;
          initial += 3*(c[2]+1);
        }
        for (unsigned k = 0; k < 2; ++k) {
          if (e[1+k] != banks[k]) return false;
          if (a.slots >= 2-k) banks[k] += 3*(bjc_compact::bank_prefix(c,k)+1);
        }
        for (unsigned side = 0; side < 3; ++side) {
          const auto* form = e+3+4*side;
          if (form[2] > a.jobs.term_words/4 || form[3] > a.jobs.term_words/4-form[2])
            return false;
        }
      }
    }
    if (native != a.native_count || wide != a.wide_count) return false;
    const U rest = a.slots ? a.slots-1 : 0;
    const U eq = (U(1)<<(rest/2))+(U(1)<<((rest+1)/2));
    const U outer_fields = initial+banks[0]+banks[1]+eq;
    if (outer_fields + (a.outer_pairs > 1 ? 2*a.outer_pairs : 0) > a.fq_fields) return false;
    auto* data = reinterpret_cast<Word*>(a.fq);
    w.forms = a.fq;
    w.even = U(data+initial);
    w.odd = U(data+initial+banks[0]);
    w.equality = U(data+initial+banks[0]+banks[1]);
    w.outer = data+outer_fields;
    w.outer_pairs = a.outer_pairs;
    w.final_pair = final_pair;
    w.tau = U(tau);
    w.rho = U(rho);
    w.point = U(point);
    w.wire = wire;
    w.wire_words = sizeof(wire)/sizeof(Word);
    w.reduction = reduction;
    w.reduction_words = sizeof(reduction)/sizeof(Word);
    w.auxiliary = reinterpret_cast<U*>(a.auxiliary);
    w.auxiliary_words = a.auxiliary_words;
    outer = {p,{a.bits.p[0],a.bits.p[1],U(a.jobs.equations),U(a.jobs.terms),w.tau,
                w.even,w.odd,w.equality,U(w.outer),U(final_pair),a.bits.p[3],w.forms},
                {0,a.classes,equations,a.equation_slots,0,a.slots}, {},CompactOperation::FirstRound,0,0};
    inner = {p,{a.bits.p[0],a.bits.p[1],U(a.jobs.equations),U(a.jobs.terms),a.bits.p[2],
                w.rho,0,0,0,0,a.bits.p[3],0},a.classes,a.bits.rectangles,a.slots,a.bits_log,
                a.tiles,0,0,{},0,5,0,0};
    for (U k = 0; k < inner.rectangles; ++k) {
      const auto* r = bjc_query::rectangle(inner,k);
      if (r[0] >= a.classes || r[2] > r[3] || r[3] > a.bits_log ||
          r[4] > (U(1)<<a.bits_log)-(U(1)<<r[3])) return false;
      const auto* c = bjc_query::cls(inner,r[0]);
      if (c[3] != (U(1)<<(r[3]-r[2]))) return false;
      const U width = U(1)<<r[2];
      if (width > a.fq_fields-inner.columns) return false;
      inner.columns += width;
      if (width > inner.max_width) inner.max_width = width;
    }
    // QueryGeometry reserves the coefficient and weight cache only for wide layouts.
    const U metadata = wide ? inner.columns + inner.classes : 0;
    const U weights = bjc_query::cache_offset(inner,inner.classes);
    const U states = bjc_query::state_offset(inner,inner.rectangles);
    const U used = metadata + weights + states;
    const U scratch = used+inner.log_bits+inner.max_width;
    w.inner_pairs = inner.tiles*inner.rectangles+1;
    if (scratch > a.fq_fields || inner.columns > (a.fq_fields-scratch)/inner.tiles ||
        2*w.inner_pairs > a.fq_fields-scratch) return false;
    w.columns = inner.columns;
    w.width = inner.max_width;
    inner.p[11] = w.metadata = metadata ? a.fq : 0;
    inner.p[6] = w.weights = U(data+metadata);
    inner.p[7] = w.state = U(data+metadata+weights);
    inner.p[8] = w.query_base = U(data+used);
    w.inner = bjc_query::scratch(inner);
    return true;
  }

  BJC_BATCH static U subset_table_fields(unsigned r) {
    const U rows = U(1) << r, width = rows < 8 ? rows : 8;
    return (rows / width) * (U(1) << width);
  }

  BJC_BATCH Status check_level_capacities() const {
    using namespace bjc_bitz;
    const auto& a = plan;
    U aux_offset = 0;
    for (unsigned i = 0; i < a.levels; ++i) {
      const unsigned n = a.dimensions[i], r = a.row_log[i];
      const U count = U(1) << (n - r);
      if (a.subset_fields < subset_table_fields(r)) return Status::BadPlan;
      if (i + 1 == a.levels) {
        if (a.terminal_fields < count) return Status::BadPlan;
      } else {
        if (aux_offset > a.auxiliary_words || 2 * count > a.auxiliary_words - aux_offset ||
            a.auxiliary_words > (UINT64_MAX - a.auxiliary) / sizeof(U))
          return Status::BadPlan;
        aux_offset += 2 * count;
      }
    }
    return Status::Ok;
  }

  BJC_BATCH Status begin_prepare(ResidentNode& node, unsigned* fault,
                                 const bjc_bitz::PrimePlan& prime,
                                 bjc_bitz::PrimeMeter& meter, bool& empty) {
    using namespace bjc_bitz;
    const auto& a = plan;
    empty = false;
    if (!a.ticket || !a.generation || a.slots > a.bits_log || !a.bits_log || a.bits_log > 48 ||
        !a.levels || a.levels > 8 || !a.equation_slots || a.equation_slots > AbsorbedClaims::MaxEquations ||
        (!a.native_count && !a.wide_count) || !a.wide_words || !a.catalogue || !a.windows ||
        a.absorb_pos > prime.rate || a.squeeze_pos > prime.rate || !a.jobs.valid() ||
        (a.levels > 1) != bool(a.auxiliary) || !a.terminal || !a.subsets) return Status::BadPlan;
    auto& rows = borrowed_scratch;
    rows = {};
    rows.shape = {unsigned(a.slots),unsigned(a.bits_log),unsigned(a.equation_slots),
                  unsigned(a.levels),a.native_count,a.wide_count,{},a.wide_words,{}};
    for (unsigned i = 0; i < a.levels; ++i) {
      rows.shape.dimensions[i] = a.dimensions[i];
      rows.shape.row_log[i] = a.row_log[i];
    }
    rows.expected = {a.ticket,a.generation,a.source,a.bits.p[0],a.bits.p[3],a.placed.trace[0],
        a.placed.rows,a.ticket,a.placed.active,U(fault)};
    scatter = {rows.expected,a.bits,a.placed,fault,a.retired ? reinterpret_cast<const unsigned*>(a.retired) : &retired,
               a.scatter.ticket == a.ticket && a.scatter.primary == a.bits.p[0] &&
               a.scatter.secondary == a.bits.p[3],{reinterpret_cast<const SplitWindow*>(a.catalogue),a.windows,a.classes},{}};
    if (!workspace(node.source,{})) return Status::BadPlan;
    node.front = &front;
    node.generation = a.generation;
    node.op = ResidentOp::PrepareStatistics;
    meter = {a.remaining,a.sieve,a.product,a.permutation,unsigned(a.absorb_pos),
             unsigned(a.squeeze_pos),prime.rate};
    rows.receipt = &scatter;
    rows.bits = a.bits;
    rows.placed = a.placed;
    rows.fault = fault;
    rows.retired = scatter.retired;
    rows.catalogue = scatter.catalogue;
    rows.workspace = scatter.workspace;
    const auto status = front.prepare_begin(rows,a.jobs,empty);
    if (status != Status::Ok || empty) return status;
    return check_level_capacities();
  }

  template<class Tape>
  BJC_BATCH Status setup_draw_tau(Tape& tape) {
    const auto& p = front.selected.prime;
    const auto& shape = front.input.shape;
    const unsigned draws = shape.slots + shape.equations - 1;
    if (draws) {
      const auto result = tape.challenge_vector(tau,draws,p);
      if (result != Status::Ok) return result;
    }
    for (unsigned i = draws; i > shape.slots; --i) tau[i] = tau[i-1];
    tau[shape.slots] = p.r;
    return Status::Ok;
  }

  template<class Tape>
  BJC_BATCH Status finish_outer_prepare(StatisticsSource& source, Tape& tape,
                                        bjc_bitz::FormConstant* terms, unsigned& count) {
    using namespace bjc_bitz;
    auto& a = outer_scratch;
    a = source.outer;
    const auto& p = a.constants;
    const U slots = plan.slots;
    if (front.rounds.phase != Phase::Outer || front.rounds.index != slots) return Status::Order;
    if (slots) {
      a.operation = CompactOperation::Bind;
      a.challenge = rho[slots-1];
      a.p[6] = slots%2 ? scatter.workspace.odd : scatter.workspace.even;
    } else {
      a.operation = CompactOperation::WideForms;
    }
    U tasks = 0;
    for (U i = 0; i < a.n[1]; ++i) {
      const auto* c = bjc_compact::cls(a,i);
      if (slots || bjc_bigint::wide(c)) tasks += c[8]*2;
    }
    for (U i = 0; i < tasks; ++i) bjc_compact::task(a,i);
    a.operation = CompactOperation::Terminal;
    a.n[4] = slots;
    a.p[5] = a.p[6];
    a.p[9] = U(abc);
    count = unsigned(3*plan.equation_slots);
    for (unsigned i = 0; i < count; ++i) bjc_compact::task(a,i);
    auto result = front.rounds.outer(plan.generation,slots ? rho+slots-1 : nullptr,abc,
                                     count,tau+slots,unsigned(plan.equation_slots),tape);
    if (result != Status::Ok) return result;
    for (unsigned i = 0; i < count; ++i) terms[i] = {i,{},p.r};
    for (U i = 0; i < a.n[1]; ++i) {
      const auto* c = bjc_compact::cls(a,i);
      const auto mass = bjc_query::block_weight(source.inner,c);
      for (U j = 0; j < c[8]; ++j) {
        const auto* eq = bjc_compact::equation(a,c[7]+j);
        for (unsigned k = 0; k < 3; ++k) {
          const auto* form = eq+3+4*k;
          Word value{form[0],form[1]};
          if (bjc_bigint::wide(c)) {
            if (form[3]) value = bjc::prime_decode(value,p);
          } else if (k < 2) value = bjc_compact::signed_field(value,a);
          auto& term = terms[3*j+k];
          term.value = prime_add(term.value,prime_mul(value,mass,p),p);
        }
      }
    }
    return Status::Ok;
  }

  template<class Tape>
  BJC_BATCH Status finish_inner(BitzQueryArgs query, Tape& tape) {
    if (front.rounds.phase != bjc_bitz::Phase::Inner || front.rounds.index != plan.bits_log ||
        query.bound+1 != plan.bits_log) return Status::Order;
    StatisticsSource::query_state(query,plan.bits_log,point[query.bound],0,1);
    ++query.bound;
    query.p[9] = U(final_pair);
    bjc_query::terminal(query);
    for (U k = 0; k < query.rectangles; ++k) {
      if (!bjc_query::representative(query,k,query.bound)) continue;
      const auto weight = bjc_query::fields(query.p[7])[bjc_query::state_offset(query,k)];
      const auto valid = front.tensor(point,unsigned(plan.bits_log),weight,final_pair[0]);
      return valid == Status::Ok ? tape.value(final_pair[0]) : valid;
    }
    return Status::BadPlan;
  }

  BJC_BATCH Status columns(U index) {
    if (index != front.level || index >= plan.levels) return Status::Order;
    const unsigned r = plan.row_log[index];
    const U count = U(1)<<(front.dimensions-r);
    const bool last = index+1 == plan.levels;
    if (plan.subset_fields < subset_table_fields(r) ||
        (last && plan.terminal_fields < count)) return Status::BadPlan;
    const BitzBitViewArgs view{{U(front.previous),0,0,0},0,0,0};
    const U offset = index && !last ? (U(front.previous)-plan.auxiliary)/8+2*front.aux[index-1].count : 0;
    BitzTensorSubsetArgs table{};
    BitzResidentColumnArgs pass{};
    return front.partials(r,view,reinterpret_cast<Word*>(plan.subsets),
                          reinterpret_cast<U*>(last ? plan.terminal : plan.auxiliary),offset,table,pass);
  }

  BJC_BATCH Status statistics(ResidentNode& node, U index) {
    using namespace bjc_bitz;
    auto& rounds = front.rounds;
    if (index != rounds.index || index >= rounds.count) return Status::Order;
    const auto& w = scatter.workspace;
    const bool outer = rounds.phase == Phase::Outer;
    U count = w.inner_pairs;
    auto* pairs = w.inner;
    if (outer) {
      auto& a = node.source.outer;
      a.n[4] = index;
      a.n[6] = U(1)<<((plan.slots-index-1)/2);
      if (!node.source.outer_tasks(a.n[0])) return Status::BadPlan;
      count = a.n[7] = w.outer_pairs > 1 ? w.outer_pairs : 1;
      pairs = count == 1 ? w.final_pair : w.outer;
      a.p[5] = index%2 ? w.odd : w.even;
      a.operation = index ? CompactOperation::Round : CompactOperation::FirstRound;
      a.endpoint_one = unsigned(bjc::prime_zero(tau[index]));
    } else {
      node.source.inner.bound = index;
    }
    node.statistics = {plan.generation,rounds.phase,unsigned(index),
        index ? (outer ? rho : point)+index-1 : nullptr,outer ? tau+index : nullptr,
        pairs,count,wire+3*(index + (outer ? 0 : plan.slots)),
        count == 1 ? Statistics::Final : Statistics::BlockSums,&front.prime_receipt};
    return Status::Ok;
  }

  struct FixedNonceSearch {
    bjc_bitz::SearchResult result;
    template<class T>
    __device__ Status least(const T&, uint64_t, bjc_bitz::Site,
                            bjc_bitz::SearchResult& hit) const {
      hit = result;
      return Status::Ok;
    }
  };

  __device__ Status post_grind(const bjc_bitz::Tape& tape, uint64_t first,
                               bjc_bitz::Site site, unsigned& flag) {
    if (!site.bits || site.bits >= 64 || !site.end ||
        tape.state.absorbed > bjc_bitz::Duplex::rate) return Status::BadPlan;
    for (unsigned i = 0; i < 25; ++i) grind.seed[i] = tape.state.lanes[i];
    grind.first = first;
    grind.end = site.end;
    grind.nonce_word = tape.state.absorbed == bjc_bitz::Duplex::rate ? 0 : tape.state.absorbed / 8;
    grind.bits = site.bits;
    grind.minima[0] = UINT64_MAX;
    grind.minima[1] = UINT64_MAX;
    grind.found_max[0] = 0;
    grind.found_max[1] = 0;
    flag = 1;
    return Status::Ok;
  }

  __device__ __noinline__ void setup_after_prime(ResidentNode& node, unsigned* fault,
                                                 bjc_bitz::Tape& tape) {
    auto result = front.finish_begin(tape,plan.jobs);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    node.source.outer.constants = node.source.inner.constants = front.selected.prime;
    if (front.selected.joint.bits) {
      result = post_grind(tape,0,front.selected.joint,grind.next_active);
      if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
      return;
    }
    result = setup_draw_tau(tape);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }

  __device__ __noinline__ void setup_begin_prepare(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    setup_empty = false;
    auto result = begin_prepare(node,fault,prime_plan,grind.meter,setup_empty);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }

  __device__ __noinline__ void setup_select_prime_init(ResidentNode& node, unsigned* fault,
                                                       bjc_bitz::Tape& tape) {
    using namespace bjc_bitz;
    front.ledger = {};
    front.single_cause = Status::Ok;
    grind.prime_first = 0;
    auto result = select_prime_check(grind.meter,prime_plan,grind.fixed,grind.projection);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    if (grind.projection.bits) {
      result = post_grind(tape,0,grind.projection,grind.active);
      if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
      return;
    }
    bool retry = false;
    result = select_prime_try(tape,grind.meter,prime_plan,grind.fixed,grind.projection,
                              grind.prime_first,nullptr,front.ledger,front.selected,
                              front.single_cause,retry);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    setup_after_prime(node,fault,tape);
  }

  __device__ __noinline__ void setup_prime_step(ResidentNode& node, unsigned* fault,
                                                bjc_bitz::Tape& tape) {
    using namespace bjc_bitz;
    grind.active = 0;
    const uint64_t nonce = grind_nonce;
    const bool found = grind_found;
    const uint64_t queries = found ? (nonce - grind.prime_first + 1)
                                   : (grind.projection.end - grind.prime_first);
    SearchResult hit{queries,nonce,found};
    if (!front.ledger.charge(hit.queries)) {
      bjc_records::latch(fault,unsigned(Status::SearchFailed));
      return;
    }
    bool retry = false;
    auto result = select_prime_try(tape,grind.meter,prime_plan,grind.fixed,grind.projection,
                                   grind.prime_first,&hit,front.ledger,front.selected,
                                   front.single_cause,retry);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    if (retry) {
      result = post_grind(tape,grind.prime_first,grind.projection,grind.active);
      if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
      return;
    }
    setup_after_prime(node,fault,tape);
  }

  __device__ __noinline__ void setup_finish_joint(unsigned* fault, bjc_bitz::Tape& tape) {
    grind.next_active = 0;
    if (!grind_found) { bjc_records::latch(fault,unsigned(Status::GrindFailed)); return; }
    auto result = tape.check_nonce(front.selected.joint.bits,grind_nonce);
    if (result == Status::Ok) result = tape.save({tape.nonce,0});
    if (result == Status::Ok) result = setup_draw_tau(tape);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }

  __device__ __noinline__ void packet_after_lambda(ResidentNode& node, unsigned* fault,
                                                   U index, bjc_bitz::Tape& tape) {
    grind.next_active = 0;
    FixedNonceSearch fixed{{0,grind_nonce,grind_found}};
    auto result = front.rounds.start_inner(plan.generation,tape,fixed,rho+plan.slots,
                                           grind.term_count,grind.terms,grind.term_count,
                                           unsigned(plan.bits_log));
    if (result == Status::Ok) result = statistics(node,index);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }
  __device__ __noinline__ void outer_begin(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    grind.active = 0;
    grind.next_active = 0;
    if (*fault) return;
    auto* tape = reinterpret_cast<Tape*>(plan.tape);
    if (!tape || node.front != &front || node.generation != plan.generation ||
        scatter.fault != fault || front.prime_receipt.cursor != tape) {
      bjc_records::latch(fault,unsigned(Status::Stale));
      return;
    }
    if (!node.admit(fault,unsigned(ResidentOp::PrepareStatistics))) return;
    if (const auto status = node.validate()) {
      bjc_records::latch(fault,status);
      return;
    }
    const auto valid = front.check(Step::Fq);
    if (valid != Status::Ok) { bjc_records::latch(fault,unsigned(valid)); return; }
    if (front.rounds.phase != Phase::Outer || front.rounds.index != 0) {
      bjc_records::latch(fault,unsigned(Status::Order));
      return;
    }
    const auto& w = front.input.workspace;
    const auto* draws = reinterpret_cast<const Word*>(w.tau);
    const unsigned n = front.input.shape.slots + front.input.shape.equations;
    for (unsigned i = 0; i < n; ++i) {
      front.coordinates[i] = draws[i];
      if (prime_ge(draws[i],front.selected.prime.q)) {
        bjc_records::latch(fault,unsigned(Status::Stale));
        return;
      }
    }
    if (plan.slots) outer_setup_round(node,fault,0);
  }

  __device__ __noinline__ void outer_resume(ResidentNode& node, unsigned* fault, U r) {
    using namespace bjc_bitz;
    grind.active = 0;
    if (*fault) return;
    if (!grind_found) { bjc_records::latch(fault,unsigned(Status::GrindFailed)); return; }
    auto& tape = *reinterpret_cast<Tape*>(plan.tape);
    const auto site = front.selected.outer;
    auto result = tape.check_nonce(site.bits,grind_nonce);
    if (result == Status::Ok) result = tape.save({tape.nonce,0});
    if (result == Status::Ok) result = tape.challenge_vector(rho+(r-1),1,front.selected.prime);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    outer_setup_round(node,fault,r);
  }

  __device__ void outer_setup_round(ResidentNode& node, unsigned* fault, U r) {
    using namespace bjc_bitz;
    if (*fault) return;
    node.op = ResidentOp::PrepareStatistics;
    node.index = r;
    const auto result = statistics(node,r);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    if (!front.current_tiles(node.statistics) || !front.placed_tiles(node.statistics) ||
        !node.source.valid(front,node.statistics)) {
      bjc_records::latch(fault,unsigned(Status::BadPlan));
      return;
    }
    const Word previous = r ? rho[r-1] : Word{};
    if (prime_ge(previous,front.selected.prime.q) || prime_ge(tau[r],front.selected.prime.q))
      bjc_records::latch(fault,unsigned(Status::BadPlan));
  }

  __device__ __noinline__ void outer_commit_and_step(ResidentNode& node, unsigned* fault, U r,
                                                     Word sum0, Word sum1) {
    using namespace bjc_bitz;
    if (*fault) return;
    const auto complete = front.check(Step::Fq);
    if (complete != Status::Ok) { bjc_records::latch(fault,unsigned(complete)); return; }
    const auto& p = front.selected.prime;
    const Word stats[2] = {bjc::prime_decode(sum0,p),bjc::prime_decode(sum1,p)};
    const auto status = front.rounds.round(plan.generation,Phase::Outer,unsigned(r),
                                           r ? rho+(r-1) : nullptr,tau+r,
                                           stats,node.statistics.wire);
    if (status != Status::Ok) { bjc_records::latch(fault,unsigned(status)); return; }
    node.op = ResidentOp::Statistics;
    node.index = r;
    if (r + 1 < plan.slots) {
      const U next_r = r + 1;
      grind.active = 0;
      auto& tape = *reinterpret_cast<Tape*>(plan.tape);
      if (front.rounds.index != next_r || node.statistics.index != r ||
          node.statistics.phase != Phase::Outer) {
        bjc_records::latch(fault,unsigned(Status::Order));
        return;
      }
      auto result = tape.send(node.statistics.wire,2);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
      const auto site = front.selected.outer;
      if (site.bits) {
        result = post_grind(tape,0,site,grind.active);
        if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
        return;
      }
      result = tape.challenge_vector(rho+r,1,front.selected.prime);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
      outer_setup_round(node,fault,next_r);
    }
  }

  __device__ __noinline__ void query_columns_mid(ResidentNode& node, unsigned* fault,
                                                 bjc_bitz::Tape& tape) {
    node.op = ResidentOp::QueryColumns;
    node.index = 0;
    auto result = finish_outer_prepare(node.source,tape,grind.terms,grind.term_count);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    if (!front.rounds.lambda.bits) { bjc_records::latch(fault,unsigned(Status::BadPlan)); return; }
    result = post_grind(tape,0,front.rounds.lambda,grind.next_active);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }

  __device__ __noinline__ void query_columns_phase1(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    grind.active = 0;
    grind.next_active = 0;
    if (*fault) return;
    auto* tape = reinterpret_cast<Tape*>(plan.tape);
    if (!tape || node.front != &front || node.generation != plan.generation ||
        scatter.fault != fault || front.prime_receipt.cursor != tape) {
      bjc_records::latch(fault,unsigned(Status::Stale));
      return;
    }
    const auto valid = front.check(Step::Fq);
    if (valid != Status::Ok) { bjc_records::latch(fault,unsigned(valid)); return; }
    if (node.op == ResidentOp::Statistics) {
      if (front.rounds.phase != Phase::Outer || front.rounds.index != node.index+1 ||
          node.statistics.index != node.index || node.statistics.phase != Phase::Outer) {
        bjc_records::latch(fault,unsigned(Status::Order));
        return;
      }
      auto result = tape->send(node.statistics.wire,2);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
      const auto site = front.selected.outer;
      if (site.bits) {
        result = post_grind(*tape,0,site,grind.active);
        if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
        return;
      }
      result = tape->challenge_vector(rho+node.index,1,front.selected.prime);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    }
    query_columns_mid(node,fault,*tape);
  }

  __device__ __noinline__ void query_columns_after_round(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    grind.active = 0;
    if (*fault) return;
    if (!grind_found) { bjc_records::latch(fault,unsigned(Status::GrindFailed)); return; }
    auto& tape = *reinterpret_cast<Tape*>(plan.tape);
    const auto site = front.selected.outer;
    auto result = tape.check_nonce(site.bits,grind_nonce);
    if (result == Status::Ok) result = tape.save({tape.nonce,0});
    if (result == Status::Ok)
      result = tape.challenge_vector(rho+node.index,1,front.selected.prime);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    query_columns_mid(node,fault,tape);
  }

  __device__ __noinline__ void query_columns_admit(ResidentNode& node, unsigned* fault) {
    if (*fault) return;
    if (node.admit(fault,unsigned(ResidentOp::QueryColumns))) {
      const unsigned valid = node.validate();
      if (valid) bjc_records::latch(fault,valid);
    }
  }

  __device__ __noinline__ void inner_begin(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    grind.active = 0;
    grind.next_active = 0;
    if (*fault) return;
    auto* tape = reinterpret_cast<Tape*>(plan.tape);
    if (!tape || node.front != &front || node.generation != plan.generation ||
        scatter.fault != fault || front.prime_receipt.cursor != tape) {
      bjc_records::latch(fault,unsigned(Status::Stale));
      return;
    }
    if (!node.admit(fault,unsigned(ResidentOp::QueryColumns))) return;
    if (const auto status = node.validate()) {
      bjc_records::latch(fault,status);
      return;
    }
    const auto valid = front.check(Step::Fq);
    if (valid != Status::Ok) { bjc_records::latch(fault,unsigned(valid)); return; }
    if (front.rounds.phase != Phase::Inner || front.rounds.index != 0) {
      bjc_records::latch(fault,unsigned(Status::Order));
      return;
    }
    const auto& inner = node.source.inner;
    if (!front.query_columns.matches(&front,plan.generation,front.rounds.claims.sequence,
                                     inner.tiles*inner.columns,front.input.workspace.inner)) {
      bjc_records::latch(fault,unsigned(Status::Stale));
      return;
    }
    const auto* draws = reinterpret_cast<const Word*>(front.input.workspace.rho);
    const unsigned n = front.input.shape.slots + 3*front.input.shape.equations;
    for (unsigned i = 0; i < n; ++i) {
      if (prime_ge(draws[i],front.selected.prime.q) ||
          !prime_zero(prime_sub_raw(front.coordinates[i],draws[i]))) {
        bjc_records::latch(fault,unsigned(Status::Stale));
        return;
      }
    }
    if (plan.bits_log) inner_setup_round(node,fault,0);
  }

  __device__ __noinline__ void inner_resume(ResidentNode& node, unsigned* fault, U r) {
    using namespace bjc_bitz;
    grind.active = 0;
    if (*fault) return;
    if (!grind_found) { bjc_records::latch(fault,unsigned(Status::GrindFailed)); return; }
    auto& tape = *reinterpret_cast<Tape*>(plan.tape);
    const auto site = front.selected.inner;
    auto result = tape.check_nonce(site.bits,grind_nonce);
    if (result == Status::Ok) result = tape.save({tape.nonce,0});
    if (result == Status::Ok) result = tape.challenge_vector(point+(r-1),1,front.selected.prime);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    inner_setup_round(node,fault,r);
  }

  __device__ void inner_setup_round(ResidentNode& node, unsigned* fault, U r) {
    using namespace bjc_bitz;
    if (*fault) return;
    node.op = ResidentOp::PrepareStatistics;
    node.index = r;
    const auto result = statistics(node,r);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    if (!front.current_tiles(node.statistics) || !front.placed_tiles(node.statistics) ||
        !node.source.valid(front,node.statistics)) {
      bjc_records::latch(fault,unsigned(Status::BadPlan));
      return;
    }
    if (r && prime_ge(point[r-1],front.selected.prime.q))
      bjc_records::latch(fault,unsigned(Status::BadPlan));
  }

  __device__ __noinline__ void inner_commit_and_step(ResidentNode& node, unsigned* fault, U r,
                                                     Word sum0, Word sum1) {
    using namespace bjc_bitz;
    if (*fault) return;
    const auto complete = front.check(Step::Fq);
    if (complete != Status::Ok) { bjc_records::latch(fault,unsigned(complete)); return; }
    const auto& p = front.selected.prime;
    const Word stats[2] = {bjc::prime_decode(sum0,p),bjc::prime_decode(sum1,p)};
    const auto status = front.rounds.round(plan.generation,Phase::Inner,unsigned(r),
                                           r ? point+(r-1) : nullptr,nullptr,
                                           stats,node.statistics.wire);
    if (status != Status::Ok) { bjc_records::latch(fault,unsigned(status)); return; }
    node.op = ResidentOp::Statistics;
    node.index = r;
    if (r + 1 < plan.bits_log) {
      const U next_r = r + 1;
      grind.active = 0;
      auto& tape = *reinterpret_cast<Tape*>(plan.tape);
      if (front.rounds.index != next_r || node.statistics.index != r ||
          node.statistics.phase != Phase::Inner) {
        bjc_records::latch(fault,unsigned(Status::Order));
        return;
      }
      auto result = tape.send(node.statistics.wire,2);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
      const auto site = front.selected.inner;
      if (site.bits) {
        result = post_grind(tape,0,site,grind.active);
        if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
        return;
      }
      result = tape.challenge_vector(point+r,1,front.selected.prime);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
      inner_setup_round(node,fault,next_r);
    }
  }

  __device__ __noinline__ void columns_start_mid(ResidentNode& node, unsigned* fault,
                                                 bjc_bitz::Tape& tape) {
    node.op = ResidentOp::Columns;
    node.index = 0;
    auto result = finish_inner(node.source.inner,tape);
    if (result == Status::Ok) result = columns(0);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }

  __device__ __noinline__ void columns_phase1(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    grind.active = 0;
    grind.next_active = 0;
    if (*fault) return;
    auto* tape = reinterpret_cast<Tape*>(plan.tape);
    if (!tape || node.front != &front || node.generation != plan.generation ||
        scatter.fault != fault || front.prime_receipt.cursor != tape) {
      bjc_records::latch(fault,unsigned(Status::Stale));
      return;
    }
    const auto valid = front.check(Step::Fq);
    if (valid != Status::Ok) { bjc_records::latch(fault,unsigned(valid)); return; }
    if (node.op == ResidentOp::Statistics) {
      if (front.rounds.phase != Phase::Inner || front.rounds.index != node.index+1 ||
          node.statistics.index != node.index || node.statistics.phase != Phase::Inner) {
        bjc_records::latch(fault,unsigned(Status::Order));
        return;
      }
      auto result = tape->send(node.statistics.wire,2);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
      const auto site = front.selected.inner;
      if (site.bits) {
        result = post_grind(*tape,0,site,grind.active);
        if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
        return;
      }
      result = tape->challenge_vector(point+node.index,1,front.selected.prime);
      if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    }
    columns_start_mid(node,fault,*tape);
  }

  __device__ __noinline__ void columns_after_round(ResidentNode& node, unsigned* fault) {
    using namespace bjc_bitz;
    grind.active = 0;
    if (*fault) return;
    if (!grind_found) { bjc_records::latch(fault,unsigned(Status::GrindFailed)); return; }
    auto& tape = *reinterpret_cast<Tape*>(plan.tape);
    const auto site = front.selected.inner;
    auto result = tape.check_nonce(site.bits,grind_nonce);
    if (result == Status::Ok) result = tape.save({tape.nonce,0});
    if (result == Status::Ok)
      result = tape.challenge_vector(point+node.index,1,front.selected.prime);
    if (result != Status::Ok) { bjc_records::latch(fault,unsigned(result)); return; }
    columns_start_mid(node,fault,tape);
  }

  __device__ __noinline__ void columns_next_level(ResidentNode& node, unsigned* fault, U lvl) {
    using namespace bjc_bitz;
    if (*fault) return;
    auto* tape = reinterpret_cast<Tape*>(plan.tape);
    if (!tape || node.front != &front || node.generation != plan.generation ||
        scatter.fault != fault || front.prime_receipt.cursor != tape) {
      bjc_records::latch(fault,unsigned(Status::Stale));
      return;
    }
    const auto valid = front.check(Step::Columns);
    if (valid != Status::Ok) { bjc_records::latch(fault,unsigned(valid)); return; }
    node.op = ResidentOp::Columns;
    node.index = lvl;
    const auto result = columns(lvl);
    if (result != Status::Ok) bjc_records::latch(fault,unsigned(result));
  }
};

struct CoopGrindRunner {
  cooperative_groups::grid_group grid;
  FrontStorage::GrindState* state;
  uint64_t rank, stride, base, limit, chunk;
  uint64_t nonce = UINT64_MAX;
  unsigned slot = 0;
  bool found = false;

  __device__ __forceinline__ bjc::GrindBatch claim() const {
    const uint64_t remaining = limit - base;
    return {base, remaining < chunk ? remaining + 1 : chunk, rank, stride};
  }

  template <unsigned>
  __device__ __forceinline__ void trace_state(uint64_t, const uint64_t (&)[25]) const {}

  __device__ __forceinline__ void hit(uint64_t candidate) {
    atomicMin(&state->minima[slot], static_cast<unsigned long long>(candidate));
    if (candidate == UINT64_MAX) state->found_max[slot] = 1;
  }

  __device__ __forceinline__ bool finish_batch() {
    grid.sync();
    const uint64_t best = __ldcg(&state->minima[slot]);
    nonce = best;
    found = best != UINT64_MAX || __ldcg(&state->found_max[slot]) != 0;
    if (found || limit - base < chunk) return true;
    base += chunk;
    slot ^= 1;
    return false;
  }
};

__device__ __noinline__ void run_coop_grind(cooperative_groups::grid_group grid,
                                            FrontStorage::GrindState* state,
                                            uint64_t& out_nonce, bool& out_found) {
  __shared__ uint64_t seed[25];
  if (threadIdx.x < 25) seed[threadIdx.x] = __ldcg(&state->seed[threadIdx.x]);
  __syncthreads();
  const unsigned bits = __ldcg(&state->bits);
  const unsigned nonce_word = __ldcg(&state->nonce_word);
  const uint64_t first = __ldcg(&state->first);
  const uint64_t end = __ldcg(&state->end);
  if (first >= end) {
    if (!blockIdx.x && !threadIdx.x) {
      out_nonce = UINT64_MAX;
      out_found = false;
    }
    grid.sync();
    return;
  }
  const uint64_t mask = (uint64_t(1) << bits) - 1;
  const uint64_t chunk = uint64_t(1) << (bits < 18 ? bits : 18);
  CoopGrindRunner runner{grid, state, grid.thread_rank(), grid.size(), first, end - 1, chunk};
  bjc::grind_nonces(runner, seed, nonce_word, mask);
  if (!blockIdx.x && !threadIdx.x) {
    out_nonce = runner.nonce;
    out_found = runner.found;
  }
  grid.sync();
}

__global__ void __launch_bounds__(bjc::REDUCE_THREADS)
setup_front_coop(ResidentNode* node, FrontStorage* storage, unsigned* fault,
                 const __grid_constant__ bjc_bitz::PrimePlan prime,
                 const __grid_constant__ FrontPlan plan) {
  auto grid = cooperative_groups::this_grid();
  // Rank zero alone inspects the fault latch and publishes whether the grid grinds,
  // so a newly latched fault cannot cause late blocks to skip the entry barrier.
  if (!blockIdx.x && !threadIdx.x) {
    storage->grind.active = 0;
    storage->grind.next_active = 0;
    if (!*fault) {
      storage->prime_plan = prime;
      storage->plan = plan;
      storage->setup_begin_prepare(*node,fault);
      if (!*fault && !storage->setup_empty) {
        auto& tape = *reinterpret_cast<bjc_bitz::Tape*>(storage->plan.tape);
        storage->setup_select_prime_init(*node,fault,tape);
      }
    }
  }
  grid.sync();
  while (__ldcg(&storage->grind.active)) {
    run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
    if (!blockIdx.x && !threadIdx.x) {
      auto& tape = *reinterpret_cast<bjc_bitz::Tape*>(storage->plan.tape);
      storage->setup_prime_step(*node,fault,tape);
    }
    grid.sync();
  }
  if (__ldcg(&storage->grind.next_active)) {
    run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
    if (!blockIdx.x && !threadIdx.x) {
      auto& tape = *reinterpret_cast<bjc_bitz::Tape*>(storage->plan.tape);
      storage->setup_finish_joint(fault,tape);
    }
    grid.sync();
  }
}

static int launch_cooperative_grind(cudaStream_t stream, const void* kernel, void** args) {
  int device = 0, sms = 0, per_sm = 0;
  auto status = cudaGetDevice(&device);
  if (status != cudaSuccess) return int(status);
  status = cudaDeviceGetAttribute(&sms,cudaDevAttrMultiProcessorCount,device);
  if (status != cudaSuccess) return int(status);
  status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(&per_sm,kernel,bjc::REDUCE_THREADS,0);
  if (status != cudaSuccess) return int(status);
  if (per_sm <= 0 || sms <= 0) return int(cudaErrorInvalidConfiguration);
  const unsigned blocks = unsigned(sms);
  return int(cudaLaunchCooperativeKernel(kernel,blocks,bjc::REDUCE_THREADS,args,0,stream));
}

static int launch_cooperative_front(cudaStream_t stream, const void* kernel, void** args,
                                    unsigned max_blocks, unsigned cap = 0) {
  int device = 0, sms = 0, per_sm = 0;
  auto status = cudaGetDevice(&device);
  if (status != cudaSuccess) return int(status);
  status = cudaDeviceGetAttribute(&sms,cudaDevAttrMultiProcessorCount,device);
  if (status != cudaSuccess) return int(status);
  status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(&per_sm,kernel,bjc::REDUCE_THREADS,0);
  if (status != cudaSuccess) return int(status);
  if (per_sm <= 0 || sms <= 0) return int(cudaErrorInvalidConfiguration);
  unsigned blocks = unsigned(per_sm)*unsigned(sms);
  if (max_blocks < blocks) blocks = max_blocks;
  if (cap && cap < blocks) blocks = cap;
  if (!blocks) return int(cudaErrorInvalidValue);
  return int(cudaLaunchCooperativeKernel(kernel,blocks,bjc::REDUCE_THREADS,args,0,stream));
}

__global__ void __launch_bounds__(bjc::REDUCE_THREADS)
front_outer_rounds_coop(ResidentNode* node, FrontStorage* storage, unsigned* fault) {
  auto grid = cooperative_groups::this_grid();
  // Rank zero writes the fault latch and grind flag only before a grid barrier,
  // and all blocks read them only after that barrier with no write before the next.
  if (!blockIdx.x && !threadIdx.x) storage->outer_begin(*node,fault);
  grid.sync();
  if (__ldcg(fault)) return;
  __shared__ bjc::PrimeWord warp_sums[bjc::REDUCE_WARPS][2];
  for (uint64_t r = 0; r < storage->plan.slots; ++r) {
    if (r) {
      if (__ldcg(&storage->grind.active)) {
        run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
        if (!blockIdx.x && !threadIdx.x) storage->outer_resume(*node,fault,r);
        grid.sync();
      }
      if (__ldcg(fault)) return;
    }
    outer_prepare_phase(
        node->source.outer, storage->front.input.workspace, storage->front.input.bits.p[3], r,
        r ? storage->rho + (r - 1) : nullptr);
    grid.sync();
    const uint64_t tasks = node->source.outer.n[0];
    const uint64_t needed = tasks ? (tasks+blockDim.x-1)/blockDim.x : 0;
    const unsigned active_blocks = needed < gridDim.x ? unsigned(needed) : gridDim.x;
    if (blockIdx.x < active_blocks) {
      outer_round_phase(node->source.outer, storage->front.selected.prime, active_blocks,
                        storage->reduction);
    }
    grid.sync();
    if (!blockIdx.x) {
      const auto& p = storage->front.selected.prime;
      bjc::PrimeWord sum[2]{};
      for (unsigned i = threadIdx.x; i < active_blocks; i += blockDim.x) {
        sum[0] = bjc::prime_add(sum[0],storage->reduction[2*i],p);
        sum[1] = bjc::prime_add(sum[1],storage->reduction[2*i+1],p);
      }
      bjc::PrimeWord total[2]{};
      block_reduce_prime2(sum,warp_sums,p,total);
      if (!threadIdx.x) storage->outer_commit_and_step(*node,fault,r,total[0],total[1]);
    }
    if (r + 1 < storage->plan.slots) grid.sync();
  }
}

__global__ void __launch_bounds__(bjc::REDUCE_THREADS)
front_query_columns_coop(ResidentNode* node, FrontStorage* storage, unsigned* fault) {
  auto grid = cooperative_groups::this_grid();
  if (!blockIdx.x && !threadIdx.x) storage->query_columns_phase1(*node,fault);
  grid.sync();
  if (__ldcg(&storage->grind.active)) {
    run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
    if (!blockIdx.x && !threadIdx.x) storage->query_columns_after_round(*node,fault);
    grid.sync();
  }
  if (__ldcg(&storage->grind.next_active)) {
    run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
    if (!blockIdx.x && !threadIdx.x) {
      auto& tape = *reinterpret_cast<bjc_bitz::Tape*>(storage->plan.tape);
      storage->packet_after_lambda(*node,fault,0,tape);
    }
    grid.sync();
  }
  if (!blockIdx.x && !threadIdx.x) storage->query_columns_admit(*node,fault);
  grid.sync();
  if (__ldcg(fault)) return;
  const auto status = node->source.columns(*node->front,node->statistics);
  grid.sync();
  if (!blockIdx.x && !threadIdx.x && status != bjc_bitz::Status::Ok)
    bjc_records::latch(fault,unsigned(status));
}

__global__ void __launch_bounds__(bjc::REDUCE_THREADS)
front_inner_rounds_coop(ResidentNode* node, FrontStorage* storage, unsigned* fault) {
  auto grid = cooperative_groups::this_grid();
  if (!blockIdx.x && !threadIdx.x) storage->inner_begin(*node,fault);
  grid.sync();
  if (__ldcg(fault)) return;
  if (!storage->plan.bits_log) return;
  __shared__ QueryRectOffsets rect_cache[QUERY_RECT_CACHE_CAP];
  __shared__ bjc::PrimeWord warp_sums[bjc::REDUCE_WARPS][2];
  unsigned cached_rects = 0;
  fill_query_rect_cache(node->source.inner,rect_cache,cached_rects);
  for (uint64_t r = 0; r < storage->plan.bits_log; ++r) {
    if (r) {
      if (__ldcg(&storage->grind.active)) {
        run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
        if (!blockIdx.x && !threadIdx.x) storage->inner_resume(*node,fault,r);
        grid.sync();
      }
      if (__ldcg(fault)) return;
    }
    StatisticsSource::query_state_cached(
        node->source.inner,r,storage->point,rect_cache,cached_rects);
    grid.sync();
    if (!blockIdx.x && !threadIdx.x && !r) storage->front.query_columns = {};
    const uint64_t total_packets = node->source.inner.rectangles * node->source.inner.tiles + 1;
    const unsigned active_blocks = total_packets < gridDim.x ? unsigned(total_packets) : gridDim.x;
    if (blockIdx.x < active_blocks) {
      inner_round_phase(node->source.inner, storage->front.selected.prime, active_blocks,
                        rect_cache, cached_rects, storage->reduction);
    }
    grid.sync();
    if (!blockIdx.x) {
      const auto& p = storage->front.selected.prime;
      bjc::PrimeWord sum[2]{};
      for (unsigned i = threadIdx.x; i < active_blocks; i += blockDim.x) {
        sum[0] = bjc::prime_add(sum[0],storage->reduction[2*i],p);
        sum[1] = bjc::prime_add(sum[1],storage->reduction[2*i+1],p);
      }
      bjc::PrimeWord total[2]{};
      block_reduce_prime2(sum,warp_sums,p,total);
      if (!threadIdx.x) storage->inner_commit_and_step(*node,fault,r,total[0],total[1]);
    }
    if (r + 1 < storage->plan.bits_log) grid.sync();
  }
}

__global__ void __launch_bounds__(bjc::REDUCE_THREADS)
front_columns_coop(ResidentNode* node, FrontStorage* storage, unsigned* fault) {
  auto grid = cooperative_groups::this_grid();
  if (!blockIdx.x && !threadIdx.x) {
    storage->columns_phase1(*node,fault);
    if (!storage->grind.active)
      (void)node->admit(fault,unsigned(ResidentOp::Columns));
  }
  grid.sync();
  if (__ldcg(&storage->grind.active)) {
    run_coop_grind(grid,&storage->grind,storage->grind_nonce,storage->grind_found);
    if (!blockIdx.x && !threadIdx.x) {
      storage->columns_after_round(*node,fault);
      (void)node->admit(fault,unsigned(ResidentOp::Columns));
    }
    grid.sync();
  }
  for (uint64_t lvl = 0; lvl < storage->plan.levels; ++lvl) {
    if (__ldcg(fault)) return;
    const unsigned result = node->run_op<ResidentOp::Columns>();
    grid.sync();
    if (!blockIdx.x && !threadIdx.x) {
      const unsigned status = node->complete(result);
      if (status) bjc_records::latch(fault,status);
      if (lvl + 1 < storage->plan.levels) {
        storage->columns_next_level(*node,fault,lvl + 1);
        (void)node->admit(fault,unsigned(ResidentOp::Columns));
      }
    }
    if (lvl + 1 < storage->plan.levels) grid.sync();
  }
}

extern "C" uint64_t binary_jolt_bitz_front_size() { return sizeof(FrontStorage); }

extern "C" int binary_jolt_bitz_front_run(cudaStream_t stream, void* node, void* front,
    unsigned* fault, uint64_t slots, uint64_t bits_log, uint64_t levels, unsigned max_blocks) {
  if (!node || !front || !fault || !bits_log || !levels || !max_blocks || max_blocks > 4096 ||
      uint64_t(front)%alignof(FrontStorage) || uint64_t(node)%alignof(ResidentNode) ||
      uint64_t(fault)%alignof(unsigned)) return int(cudaErrorInvalidValue);
  auto* n = static_cast<ResidentNode*>(node);
  auto* s = static_cast<FrontStorage*>(front);
  void* args[] = {&n,&s,&fault};
  if (slots) {
    const int err = launch_cooperative_front(
        stream,reinterpret_cast<const void*>(front_outer_rounds_coop),args,max_blocks,256);
    if (err) return err;
  }
  int err = launch_cooperative_front(
      stream,reinterpret_cast<const void*>(front_query_columns_coop),args,max_blocks);
  if (err) return err;
  err = launch_cooperative_front(
      stream,reinterpret_cast<const void*>(front_inner_rounds_coop),args,max_blocks,256);
  if (err) return err;
  return launch_cooperative_front(
      stream,reinterpret_cast<const void*>(front_columns_coop),args,max_blocks);
}

extern "C" int binary_jolt_bitz_front_setup(cudaStream_t stream, void* node, void* front,
    uint64_t bytes, unsigned* fault, const bjc_bitz::PrimePlan* prime, const FrontPlan* plan) {
  if (!node || !front || !fault || !prime || !plan || !plan->tape || bytes < sizeof(FrontStorage) ||
      uint64_t(front)%alignof(FrontStorage) || uint64_t(node)%alignof(ResidentNode) ||
      uint64_t(fault)%alignof(unsigned)) return int(cudaErrorInvalidValue);
  auto status = cudaMemsetAsync(front,0,sizeof(FrontStorage),stream);
  if (status != cudaSuccess) return int(status);
  auto* n = static_cast<ResidentNode*>(node);
  auto* s = static_cast<FrontStorage*>(front);
  auto p = *prime;
  auto c = *plan;
  void* args[] = {&n,&s,&fault,&p,&c};
  return launch_cooperative_grind(stream,reinterpret_cast<const void*>(setup_front_coop),args);
}
