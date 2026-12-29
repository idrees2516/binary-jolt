#include <cstdint>
#include <cuda_runtime.h>

#include "equality.cuh"
#include "f128.cuh"
#include "reduce.cuh"

using bjc::AlignedF128;
using bjc::block_reduce;
using bjc::cycle_weight;
using bjc::F128;
using bjc::F128Accumulator;
using bjc::f128_add;
using bjc::f128_mul;
using bjc::is_aligned16;
using bjc::ldg_u64;
using bjc::load_f128_nc;
using bjc::PackedEq;
using bjc::split_weighted_leading;
using bjc::split_weighted_moments;
using bjc::store_f128;

constexpr unsigned THREADS = bjc::REDUCE_THREADS;
static_assert(sizeof(PackedEq) == 48, "PackedEq layout");

#include "first.cuh"
