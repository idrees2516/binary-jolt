//! The CUDA driver over an arena-backed `DeviceTable<u8>` on the context compute stream,
//! calling kernels from `cuda/keccak_gkr/device.cu`.

use std::ffi::c_void;

use super::launch::{
    Address, BuildLaunch, EqLaunch, FoldLaunch, InputsLaunch, Launch, MiddleLaunch, ProductsLaunch,
    SharedTickPlan, SkipLaunch, WalkLaunch, WitnessLaunch,
};
use super::KeccakGkrError;
use crate::device::{cuda_set_device, telemetry, DeviceTable};

// SAFETY: device.cu uses these C signatures, opaque stream handles and repr(C) launch records.
unsafe extern "C" {
    fn bjk_cuda_upload(stream: u64, dst: u64, src: *const c_void, bytes: u64) -> i32;
    fn bjk_cuda_download(stream: u64, dst: *mut c_void, src: u64, bytes: u64) -> i32;
    fn bjk_cuda_zero(stream: u64, dst: u64, bytes: u64) -> i32;
    fn bjk_cuda_synchronize(stream: u64) -> i32;
    fn bjk_cuda_witness(stream: u64, launch: *const WitnessLaunch) -> i32;
    fn bjk_cuda_walk(stream: u64, launch: *const WalkLaunch) -> i32;
    fn bjk_cuda_eq(stream: u64, launch: *const EqLaunch) -> i32;
    fn bjk_cuda_middle(stream: u64, launch: *const MiddleLaunch) -> i32;
    fn bjk_cuda_products(stream: u64, launch: *const ProductsLaunch) -> i32;
    fn bjk_cuda_skip(stream: u64, launch: *const SkipLaunch) -> i32;
    fn bjk_cuda_build(stream: u64, launch: *const BuildLaunch) -> i32;
    fn bjk_cuda_fold(stream: u64, launch: *const FoldLaunch) -> i32;
    fn bjk_cuda_inputs(stream: u64, launch: *const InputsLaunch) -> i32;
    fn bjk_cuda_shared_tick_init(stream: u64, state: u64, plan: *const SharedTickPlan) -> i32;
    fn bjk_cuda_shared_tick_nibbles(stream: u64, state: u64) -> i32;
    fn bjk_cuda_shared_tick_fold(stream: u64, launch: *const FoldLaunch, rho_dev: u64) -> i32;
    fn bjk_cuda_shared_tick_step(stream: u64, state: u64, round: u32) -> i32;
    fn bjk_cuda_shared_tick_finish(stream: u64, state: u64) -> i32;
}

fn check(operation: &'static str, status: i32) -> Result<(), KeccakGkrError> {
    if status == 0 {
        Ok(())
    } else {
        Err(KeccakGkrError::Driver { operation, status })
    }
}

/// Arena-backed Keccak GKR driver on the proof context's compute stream.
pub(super) struct CudaDriver {
    arena: DeviceTable<u8>,
    /// Copies of upload sources that queued copies may still read. The driver releases them
    /// once the stream synchronizes.
    staging: Vec<Box<[u8]>>,
}

impl CudaDriver {
    pub(super) fn in_arena(arena: DeviceTable<u8>) -> Self {
        Self {
            arena,
            staging: Vec::new(),
        }
    }

    pub(super) fn arena(&self) -> &DeviceTable<u8> {
        &self.arena
    }

    fn stream(&self) -> u64 {
        self.arena.ctx.device().compute.addr() as u64
    }

    /// Makes this driver's device current on the calling thread.
    fn bind(&self) -> Result<(), KeccakGkrError> {
        // SAFETY: selects the arena's device; no memory is touched.
        check("cudaSetDevice", unsafe {
            cuda_set_device(self.arena.ctx.device().ordinal)
        })
    }

    pub(super) fn upload(&mut self, dst: Address, bytes: &[u8]) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // The copy may read its source after this call returns, so it reads a copy that the
        // driver keeps until the stream synchronizes, not the caller's slice.
        let source: Box<[u8]> = bytes.into();
        let (src, len) = (source.as_ptr(), source.len() as u64);
        self.staging.push(source);
        // SAFETY: `src` stays in `staging` until the stream synchronizes; the caller sizes `dst`.
        check("cudaMemcpyAsync", unsafe {
            bjk_cuda_upload(self.stream(), dst, src.cast(), len)
        })
    }

    pub(super) fn download(&mut self, src: Address, out: &mut [u8]) -> Result<(), KeccakGkrError> {
        self.bind()?;
        telemetry::called("cudaStreamSynchronize");
        // SAFETY: the call synchronizes the stream before returning, so `out` outlives the copy.
        check("cudaMemcpyAsync", unsafe {
            bjk_cuda_download(
                self.stream(),
                out.as_mut_ptr().cast(),
                src,
                out.len() as u64,
            )
        })?;
        self.staging.clear();
        Ok(())
    }

    pub(super) fn zero(&mut self, dst: Address, bytes: usize) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // SAFETY: the caller sizes `dst` for `bytes`.
        check("cudaMemsetAsync", unsafe {
            bjk_cuda_zero(self.stream(), dst, bytes as u64)
        })
    }

    pub(super) fn launch(&mut self, launch: &Launch) -> Result<(), KeccakGkrError> {
        self.bind()?;
        let stream = self.stream();
        // SAFETY: every address in `launch` lies in this driver's live arena lease, and the
        // launch record is copied into kernel parameters before returning.
        let status = unsafe {
            match launch {
                Launch::Witness(l) => bjk_cuda_witness(stream, l),
                Launch::Walk(l) => {
                    telemetry::called("cudaStreamSynchronize");
                    bjk_cuda_walk(stream, l)
                }
                Launch::Eq(l) => bjk_cuda_eq(stream, l),
                Launch::Middle(l) => bjk_cuda_middle(stream, l),
                Launch::Products(l) => bjk_cuda_products(stream, l),
                Launch::Skip(l) => bjk_cuda_skip(stream, l),
                Launch::Build(l) => bjk_cuda_build(stream, l),
                Launch::Fold(l) => bjk_cuda_fold(stream, l),
                Launch::Inputs(l) => bjk_cuda_inputs(stream, l),
            }
        };
        check("kernel launch", status)
    }

    pub(super) fn synchronize(&mut self) -> Result<(), KeccakGkrError> {
        self.bind()?;
        telemetry::called("cudaStreamSynchronize");
        // SAFETY: waits on the context's compute stream; no memory is touched.
        check("cudaStreamSynchronize", unsafe {
            bjk_cuda_synchronize(self.stream())
        })?;
        self.staging.clear();
        Ok(())
    }

    pub(super) fn shared_tick_init(
        &mut self,
        state: Address,
        plan: &SharedTickPlan,
    ) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // SAFETY: `state` and `plan` addresses lie in live allocations on this stream;
        // `plan` is copied into kernel parameters before returning.
        check("bjk_cuda_shared_tick_init", unsafe {
            bjk_cuda_shared_tick_init(self.stream(), state, plan)
        })
    }

    pub(super) fn shared_tick_nibbles(&mut self, state: Address) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // SAFETY: `state` lies in this driver's live arena lease.
        check("bjk_cuda_shared_tick_nibbles", unsafe {
            bjk_cuda_shared_tick_nibbles(self.stream(), state)
        })
    }

    pub(super) fn shared_tick_fold(
        &mut self,
        launch: &FoldLaunch,
        rho_dev: Address,
    ) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // SAFETY: `launch` and `rho_dev` reference live allocations on this stream.
        check("bjk_cuda_shared_tick_fold", unsafe {
            bjk_cuda_shared_tick_fold(self.stream(), launch, rho_dev)
        })
    }

    pub(super) fn shared_tick_step(
        &mut self,
        state: Address,
        round: u32,
    ) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // SAFETY: `state` lies in this driver's live arena lease.
        check("bjk_cuda_shared_tick_step", unsafe {
            bjk_cuda_shared_tick_step(self.stream(), state, round)
        })
    }

    pub(super) fn shared_tick_finish(&mut self, state: Address) -> Result<(), KeccakGkrError> {
        self.bind()?;
        // SAFETY: `state` lies in this driver's live arena lease.
        check("bjk_cuda_shared_tick_finish", unsafe {
            bjk_cuda_shared_tick_finish(self.stream(), state)
        })
    }
}

impl Drop for CudaDriver {
    fn drop(&mut self) {
        // The context owns the stream. Drain it before releasing the lease.
        if self.arena.ctx.sync().is_err() {
            std::mem::forget(std::mem::take(&mut self.staging));
        }
    }
}
