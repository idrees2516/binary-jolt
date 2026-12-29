//! Single unified error type for the Phase P2 declaration-driven batch engine.

use binary_jolt_transcript::schedule::Failure;
use thiserror::Error;

use crate::device::{GpuError, PlanError};

/// Every failure mode of the batch engine: declaration, lowering, arena planning,
/// transcript schedule execution, and CUDA runtime errors.
#[derive(Debug, Error)]
pub enum EngineError {
    #[error("invalid batch declaration: {0}")]
    InvalidDecl(&'static str),
    #[error("schedule op {op_index}: {kind:?}")]
    ScheduleOp { op_index: usize, kind: Failure },
    #[error("schedule op {op_index}: unsupported op {op}")]
    UnsupportedOp { op_index: usize, op: &'static str },
    #[error("table shape mismatch: {0}")]
    Shape(&'static str),
    #[error(transparent)]
    Plan(#[from] PlanError),
    #[error(transparent)]
    Gpu(#[from] GpuError),
}

impl EngineError {
    pub(crate) fn op(op_index: usize, kind: Failure) -> Self {
        Self::ScheduleOp { op_index, kind }
    }
}
