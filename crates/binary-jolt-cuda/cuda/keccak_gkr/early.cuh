#pragma once
#include "early/checks.cuh"

namespace bjk::early {

// Z installs the hooks from the same device image. A CTA calls open for each
// protected vector and address append, mix once after all inputs, bind for
// every hosted round (including peer-only rounds), and close on validated
// endpoints in partition order. Every hook uses the proof's failure latch.
struct Driver {
  void* context;
  void (*open)(void*,const Plan&,F128,F128*,uint32_t*);
  void (*mix)(void*,const Batch&);
  void (*bind)(void*,const Batch&,unsigned,F128*);
  void (*close)(void*,const Batch&);
};

constexpr unsigned malformed = 0x4b020001, mismatch = 0x4b020002, missing = 0x4b020003;

BJK_LOCAL void complete_samples(const Part& p) {
  auto& s = scratch(p);
  for (unsigned m=tid(); m<members; m+=width())
    s.samples[m][1] = f128_add(s.samples[m][0],s.claims[m]);
}

BJK_LOCAL void publish(const Batch& b, unsigned t, F128 x) {
  for (unsigned i=0; i<b.count; ++i) {
    const Part& p = b.parts[i];
    if (t >= p.plan.offset && t-p.plan.offset < p.plan.records) {
      const unsigned k = t-p.plan.offset;
      if (!tid()) p.result->point[k] = x;
      sync();
      interpolate(b,p,k);
      if (!tid()) k2::early_round(b.receipt,p.plan.corner);
    }
  }
}

BJK_LOCAL void begin(const Batch& b) {
  if (*b.status) return;
  k2::begin_early(b.receipt,b.invocation,b.status);
  if (*b.status) return;
  if (b.receipt && b.count == 1 && k2::live(b.receipt,1-b.parts[0].plan.corner)) {
    *b.status = malformed; return;
  }
  for (unsigned i=0; i<b.count; ++i)
    if (!valid_input(b,b.parts[i])) { *b.status = malformed; return; }
}

BJK_LOCAL void open_members(const Batch& b) {
  auto* driver = at<Driver>(b.driver);
  if (!driver || !driver->open || !driver->mix || !driver->bind || !driver->close) {
    if (!tid()) *b.status = missing;
    return;
  }
  for (unsigned i=0; i<b.count; ++i) {
    const Part& p = b.parts[i];
    auto& r = *p.result;
    driver->open(driver->context,p.plan,r.address,r.draws,b.status);
    sync();
    if (block_failed(b.status)) return;
    tables(p);
  }
  driver->mix(driver->context,b);
}

BJK_LOCAL void bind_members(const Batch& b, unsigned t, F128* x) {
  auto* driver = at<Driver>(b.driver);
  driver->bind(driver->context,b,t,x);
  sync();
  if (!block_failed(b.status)) publish(b,t,*x);
}

BJK_LOCAL void close_members(const Batch& b) {
  if (!tid())
    for (unsigned i=0; i<b.count; ++i)
      if (!finish(b.parts[i])) *b.status = mismatch;
  sync();
  if (block_failed(b.status)) return;
  auto* driver = at<Driver>(b.driver);
  driver->close(driver->context,b);
  sync();
  if (block_failed(b.status)) return;
  if (!tid()) {
    for (unsigned i=0; i<b.count; ++i) k2::member(b.receipt,b.parts[i].plan.corner);
    k2::end_early(b.receipt,b.invocation,b.status);
  }
}

#ifdef __CUDACC__
namespace cg = cooperative_groups;

__global__ void shares(const __grid_constant__ Batch b) {
  const unsigned id = blockIdx.x * width()+tid(), stride = gridDim.x * width();
  const auto grid = cg::this_grid();
  if (!id) begin(b);
  grid.sync();
  if (*b.status) return;
  for (unsigned i=0; i<b.count; ++i) {
    const auto& p = b.parts[i];
    setup(p,id,stride);
    grid.sync();
    F128 sum = zero();
    bool ok = true;
    for (unsigned j=id; j<p.input->live; j+=stride) ok &= address(p,j,sum);
    if (!ok) atomicCAS(b.status,0u,malformed);
    sum = local::warp_sum(sum);
    if (!(tid() & 31)) xor_atomic(&p.result->address,sum);
  }
}

__global__ void prepare(const __grid_constant__ Batch b) {
  if (!block_failed(b.status)) open_members(b);
}

// Z can call this operation inside its own cooperative grid. Each active
// partition contributes one set of five evaluations to the common bind.
BJK_LOCAL void round_samples(const Batch& b, unsigned t) {
  const unsigned id = blockIdx.x * width()+tid(), stride = gridDim.x * width();
  for (unsigned i=0; i<b.count; ++i) {
    const auto& p = b.parts[i];
    const unsigned k = t - p.plan.offset;
    if (k >= p.plan.records) continue;
    const unsigned pairs = rows(p.input->live,k+1);
    if (blockIdx.x * width() >= pairs) continue;
    Samples sum{};
    for (unsigned j=id; j<pairs; j+=stride) pair(p,k,j,sum);
    local::sum_many(sum.value);
    if (!tid()) {
      auto* dest = scratch(p).partial[blockIdx.x%stripes];
      for (unsigned m=0; m<members; ++m)
        for (unsigned j=0; j<=p.plan.degrees[m]; ++j)
          if (j != 1) xor_atomic(dest+m*(degree+1)+j,sum.value[j*members+m]);
    }
  }
  cg::this_grid().sync();
  if (!blockIdx.x) {
    for (unsigned i=0; i<b.count; ++i) {
      const auto& p = b.parts[i];
      const unsigned k = t - p.plan.offset;
      if (k >= p.plan.records) continue;
      const unsigned active = (rows(p.input->live,k+1)+width()-1)/width();
      auto& work = scratch(p);
      for (unsigned j=tid(); j<slots; j+=width()) {
        F128 v = zero();
        for (unsigned l=0; l<stripes && l<active; ++l) {
          v = f128_add(v,work.partial[l][j]);
          work.partial[l][j] = zero();
        }
        work.samples[j/9][j%9] = v;
      }
      sync();
      complete_samples(p);
    }
    sync();
  }
}

__global__ void rounds(const __grid_constant__ Batch b) {
  __shared__ F128 x;
  const auto grid = cg::this_grid();
  for (unsigned t=0; t<b.rounds; ++t) {
    const bool failed = *b.status != 0;
    grid.sync();
    if (failed) return;
    round_samples(b,t);
    if (!blockIdx.x) bind_members(b,t,&x);
    grid.sync();
  }
}

__global__ void endpoints(const __grid_constant__ Batch b) {
  if (!block_failed(b.status)) close_members(b);
}

template<class K>
inline cudaError_t blocks(K kernel, int& n) {
  int device, sms, per;
  auto e = cudaGetDevice(&device);
  if (!e) e = cudaDeviceGetAttribute(&sms,cudaDevAttrMultiProcessorCount,device);
  if (!e) e = cudaOccupancyMaxActiveBlocksPerMultiprocessor(&per,kernel,128,0);
  if (e) return e;
  n = sms * per;
  return n ? cudaSuccess : cudaErrorLaunchOutOfResources;
}

extern "C" int bjk_early_cuda(uint64_t stream, const Batch* batch) {
  int address_grid, round_grid;
  auto e = blocks(shares,address_grid);
  if (!e) e = blocks(rounds,round_grid);
  if (!e) e = cudaGetLastError();
  if (e) return int(e);
  auto b = *batch;
  const auto s = reinterpret_cast<cudaStream_t>(stream);
  void* args[] = {&b};
  e = cudaLaunchCooperativeKernel(reinterpret_cast<void*>(shares),address_grid,128,args,0,s);
  if (e) return int(e);
  prepare<<<1,128,0,s>>>(b);
  if ((e = cudaGetLastError())) return int(e);
  e = cudaLaunchCooperativeKernel(reinterpret_cast<void*>(rounds),round_grid,128,args,0,s);
  if (e) return int(e);
  endpoints<<<1,128,0,s>>>(b);
  return int(cudaGetLastError());
}

#else
extern "C" void bjk_early_host(const Batch* batch) {
  const Batch& b = *batch;
  begin(b);
  if (*b.status) return;
  for (unsigned i=0; i<b.count; ++i) {
    const auto& p = b.parts[i];
    setup(p,0,1);
    for (unsigned j=0; j<p.input->live; ++j)
      if (!address(p,j,p.result->address)) { *b.status = malformed; return; }
  }
  open_members(b);
  for (unsigned t=0; t<b.rounds && !*b.status; ++t) {
    for (unsigned i=0; i<b.count; ++i) {
      const auto& p = b.parts[i];
      const unsigned k = t - p.plan.offset;
      if (k >= p.plan.records) continue;
      Samples sum{};
      for (unsigned j=0; j<rows(p.input->live,k+1); ++j) pair(p,k,j,sum);
      for (unsigned m=0; m<members; ++m)
        for (unsigned j=0; j<=p.plan.degrees[m]; ++j)
          scratch(p).samples[m][j] = sum.value[j*members+m];
      complete_samples(p);
    }
    F128 x{};
    bind_members(b,t,&x);
  }
  if (!*b.status) close_members(b);
}
#endif
} // namespace bjk::early

#if !defined(__CUDACC__) || defined(BJK_TEST_UTILS)
#include "early/fixture.cuh"
#endif
