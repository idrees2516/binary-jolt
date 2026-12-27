#include "tree.cuh"
#include "preload.cuh"
#include "reduce.cuh"

using namespace bjc_tree;

#include "folded_batch.cuh"

extern "C" int binary_jolt_preload_bitz_tree() {
  return int(cudaSuccess);
}
