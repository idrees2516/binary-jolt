#pragma once
#include "certificate.cuh"

#define BJC_CHECK_INLINE __device__ __forceinline__

namespace bjc_certificate {
constexpr unsigned FACTORS = 2 * (COEFFICIENTS - 3) + 4;
enum class ScheduledOp : uint32_t { Round, Outputs };

struct ScheduledCertificate {
  CertificateArgs projection, expression;
  const F128* source;
  F128* target;
  F128* cache_aux;
  const F128* challenge;
  const F128* coefficient;
  F128* out;
  void* scratch;
  uint64_t scratch_partials;
  uint32_t blocks, degree, first, count;
};
static_assert(sizeof(ScheduledCertificate) == 256, "ScheduledCertificate layout");

BJC_CHECK_INLINE F128 fold_f128(F128 lo, F128 hi, F128 ch, uint64_t zero) {
  return f128_add(lo, f128_mul(f128_add(lo, hi), ch, zero));
}

BJC_CHECK_INLINE uint64_t weight_plan_offset(const CertificateArgs& proj) {
  const uint64_t* plan = words(proj.p[1]);
  uint64_t offset = 6;
  for (uint64_t j = 0; j < plan[1]; ++j) offset = plan[offset + 4];
  return offset;
}

BJC_CHECK_INLINE F128 eval_weight_masked(const uint64_t* plan, const F128* values,
                                         uint64_t weight_off, unsigned reads, uint64_t record) {
  if (record >= plan[0]) return {};
  return f128_add(values[reads],
                  bjc_record_weights::weight_sum(plan + weight_off, values, record, plan[2]));
}

BJC_CHECK_INLINE void projected_pair(const ScheduledCertificate& a, uint64_t pair,
    F128 (&lo)[FACTORS], F128 (&hi)[FACTORS]) {
  project_to(a.projection, 2 * pair, 1, lo, true);
  project_to(a.projection, 2 * pair + 1, 1, hi, true);
}

// Odd-row read `r` is packed into the three unused columns of `target` (`0`,
// `reads + 1`, `reads + 2`) for `r < 3` and into `cache_aux` for `r >= 3`,
// keeping columns `1..=reads` of `target` reserved for even-row reads so round 1
// folds every read in place without temporary storage.
BJC_CHECK_INLINE F128& cached_hi(const ScheduledCertificate& a, unsigned r, unsigned reads,
                                 uint64_t half, uint64_t pair) {
  if (r == 0) return a.target[pair];
  if (r == 1) return a.target[uint64_t(reads + 1) * half + pair];
  if (r == 2) return a.target[uint64_t(reads + 2) * half + pair];
  return a.cache_aux[uint64_t(r - 3) * half + pair];
}

// Round 0: projects pair `(2*pair, 2*pair+1)` once, accumulates its round-0
// contribution, and caches all `reads` projected columns into `target` (`bank0`)
// and `cache_aux` (`bank1` when `reads > 3`) for round 1 or the 1-round terminal.
BJC_CHECK_INLINE void scheduled_round0_pair(const ScheduledCertificate& a, uint64_t pair,
                                            F128 (&sum)[COEFFICIENTS]) {
  F128 lo[FACTORS], hi[FACTORS];
  projected_pair(a, pair, lo, hi);
  accumulate_pair(a.expression, [&](uint64_t column, F128 (&line)[2]) {
    line[0] = lo[column];
    line[1] = f128_add(lo[column], hi[column]);
  }, sum);
  const uint64_t half = a.expression.n[0] / 2;
  const unsigned reads = a.expression.columns - 3;
  for (unsigned r = 0; r < reads; ++r) {
    a.target[uint64_t(r + 1) * half + pair] = lo[r + 1];
    cached_hi(a, r, reads, half, pair) = hi[r + 1];
  }
}

// Round 1: consumes the cached round-0 reads for disjoint pair indices
// `(2*pair1, 2*pair1+1)`, folds reads in place into columns `1..=reads`, then
// writes folded `eq`, `live`, and `weight` into columns `0`, `reads + 1`, and
// `reads + 2` before accumulating round 1.
BJC_CHECK_INLINE void scheduled_round1_cached_pair(const ScheduledCertificate& a, uint64_t pair1,
                                                   uint64_t weight_off, F128 ch, uint64_t zero,
                                                   F128 (&sum)[COEFFICIENTS]) {
  const uint64_t half = a.expression.n[0];
  const unsigned reads = a.expression.columns - 3;
  const uint64_t p0 = 2 * pair1;
  const uint64_t p1 = p0 + 1;
  for (unsigned r = 0; r < reads; ++r) {
    const uint64_t col = uint64_t(r + 1) * half;
    const F128 e0 = a.target[col + p0];
    const F128 e1 = a.target[col + p1];
    const F128 o0 = cached_hi(a, r, reads, half, p0);
    const F128 o1 = cached_hi(a, r, reads, half, p1);
    a.target[col + p0] = fold_f128(e0, o0, ch, zero);
    a.target[col + p1] = fold_f128(e1, o1, ch, zero);
  }
  const uint64_t* plan = words(a.projection.p[1]);
  const F128* values = fields(a.projection.p[2]);
  const uint64_t r0 = 2 * p0, r1 = 2 * p1;
  a.target[p0] = fold_f128(equality(values, plan + 3, r0),
                           equality(values, plan + 3, r0 + 1), ch, zero);
  a.target[p1] = fold_f128(equality(values, plan + 3, r1),
                           equality(values, plan + 3, r1 + 1), ch, zero);
  a.target[uint64_t(reads + 1) * half + p0] =
      fold_f128({uint64_t(r0 < plan[0]), 0}, {uint64_t(r0 + 1 < plan[0]), 0}, ch, zero);
  a.target[uint64_t(reads + 1) * half + p1] =
      fold_f128({uint64_t(r1 < plan[0]), 0}, {uint64_t(r1 + 1 < plan[0]), 0}, ch, zero);
  a.target[uint64_t(reads + 2) * half + p0] =
      fold_f128(eval_weight_masked(plan, values, weight_off, reads, r0),
                eval_weight_masked(plan, values, weight_off, reads, r0 + 1), ch, zero);
  a.target[uint64_t(reads + 2) * half + p1] =
      fold_f128(eval_weight_masked(plan, values, weight_off, reads, r1),
                eval_weight_masked(plan, values, weight_off, reads, r1 + 1), ch, zero);
  accumulate(a.expression, pair1, sum);
}

// Rounds >= 2: folds two pairs `(4*pair..4*pair+3)` from `source` into `target`
// and accumulates the round sum.
BJC_CHECK_INLINE void scheduled_round_bank_pair(const ScheduledCertificate& a, uint64_t pair,
                                                F128 ch, uint64_t zero, F128 (&sum)[COEFFICIENTS]) {
  const uint64_t dst_rows = a.expression.n[0];
  const uint64_t src_rows = dst_rows * 2;
  for (unsigned col = 0; col < a.expression.columns; ++col) {
    const F128* s = a.source + uint64_t(col) * src_rows + 4 * pair;
    F128* d = a.target + uint64_t(col) * dst_rows + 2 * pair;
    d[0] = fold_f128(s[0], s[1], ch, zero);
    d[1] = fold_f128(s[2], s[3], ch, zero);
  }
  accumulate(a.expression, pair, sum);
}

BJC_CHECK_INLINE void scheduled_outputs(const ScheduledCertificate& a, uint64_t zero) {
  const uint64_t rows = a.expression.n[0];
  if (rows == 1) {
    F128 lo[FACTORS];
    project_to(a.projection, 0, 1, lo, true);
    for (unsigned i = 0; i < a.count; ++i) a.out[i] = lo[a.first + i + 1];
    return;
  }
  const F128 ch = *a.challenge;
  const unsigned reads = a.expression.columns - 3;
  for (unsigned i = 0; i < a.count; ++i) {
    const unsigned r = a.first + i;
    const unsigned column = r + 1;
    const F128 left = a.source == nullptr ? a.target[column] : a.source[2 * column];
    const F128 right = a.source == nullptr ? cached_hi(a, r, reads, 1, 0)
                                           : a.source[2 * column + 1];
    a.out[i] = fold_f128(left, right, ch, zero);
  }
}

BJC_CHECK_INLINE void scheduled_reply(const ScheduledCertificate& a, unsigned k, F128 sum,
                                      uint64_t zero) {
  // The interpreter takes c0, c2 through cd, then the omitted linear term.
  const unsigned slot = k == 0 ? 0 : (k == 1 ? a.degree : k - 1);
  a.out[slot] = f128_mul(*a.coefficient, sum, zero);
}
}
#undef BJC_CHECK_INLINE
