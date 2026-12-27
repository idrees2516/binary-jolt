//! CUDA backend and resident device schedules for the binary-field prover.

#![deny(unsafe_code)]

mod backend;
mod bitz;
mod capability;
pub mod continuation_plan;
#[expect(unsafe_code, reason = "the CUDA device runtime and its FFI")]
pub mod device;
mod error;
#[cfg(any(feature = "cuda", feature = "test-utils"))]
mod keccak_gkr;
#[cfg(test)]
mod native_suite;
#[path = "prime/word.rs"]
mod prime_word;
#[cfg(test)]
mod test_fixture;

pub use backend::{
    CudaBackend, CudaOracle, CudaSession, DeviceWork, MemoryTelemetry, MemoryWork,
    ResidentCycleAttachment, ResidentCycleKind, ResidentCycleProducer, StageTelemetry,
    StrictReleaseCompletions,
};
pub use capability::{
    is_qualified_blackwell, strict_release_configuration_capability,
    strict_release_proof_capability, virtual_operand_capability, RELEASE_CONFIGURATION,
};
pub use device::{
    add, bind, bind_round, eq, fits, mul, ops, prefer_eager_module_loading, round, schedule,
    split_eq, sum, ArenaPlan, ContinuationPlanError, CudaFault, Device, DeviceCopy, DeviceHandles,
    DeviceTable, DeviceTelemetry, GpuError, OpError, PinnedUpload, PlanError, ProofContext,
    Refusal, Region, Rv64iPlanError, Scalar, Shape, StagedUpload, StrictReleaseCapacities, TableId,
    DEVICE_BYTES,
};
pub use error::{CapabilityMiss, CudaError};
#[cfg(any(feature = "cuda", feature = "test-utils"))]
pub use keccak_gkr::{KeccakGkrBackend, KeccakGkrError, KeccakGkrInputs};
