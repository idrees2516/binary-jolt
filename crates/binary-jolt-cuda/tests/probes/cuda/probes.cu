#include "device/launch.cuh"

namespace {

using namespace bjg;

// Keep the two ones visible to the compiler to exercise ptxas bug 7129386.
__global__ void fold_probe(const F128* in, F128* out, uint64_t n, F128Mul mul) {
  const F128 one = {1, 0};
  for (uint64_t i = global_thread(); i < n; i += grid_stride()) out[i] = mul(mul(one, one), in[i]);
}

struct Buffers {
  F128* in = nullptr;
  F128* out = nullptr;

  cudaError_t upload(const void* src, size_t bytes) {
    if (auto code = cudaSetDevice(0); code != cudaSuccess) return code;
    if (auto code = cudaMalloc(&in, bytes); code != cudaSuccess) return code;
    if (auto code = cudaMalloc(&out, bytes); code != cudaSuccess) return code;
    return cudaMemcpy(in, src, bytes, cudaMemcpyHostToDevice);
  }

  ~Buffers() {
    if (out) cudaFree(out);
    if (in) cudaFree(in);
  }
};

}  // namespace

extern "C" int bjg_test_fold(const void* src, void* dst, size_t n) {
  Buffers buffers;
  const size_t bytes = n * sizeof(F128);
  if (auto code = buffers.upload(src, bytes); code != cudaSuccess) return code;
  fold_probe<<<grid_for(n), kBlockThreads>>>(buffers.in, buffers.out, n, multiplier());
  if (auto code = cudaGetLastError(); code != cudaSuccess) return code;
  return cudaMemcpy(dst, buffers.out, bytes, cudaMemcpyDeviceToHost);
}
