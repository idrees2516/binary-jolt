//! Capacity constants, error types, and bridge receipts for joint BitZ + Keccak schedules.

use thiserror::Error;

use super::super::ticks::{PlanError, CAPACITY};

pub(crate) const MAX_FORESTS: usize = 16;
pub(crate) const MAX_BITZ_LAYERS: usize = 6;
pub(crate) const MAX_BITZ_ROUNDS: usize = 35;
pub(crate) const MAX_COMMANDS: usize = CAPACITY;
pub(crate) const PLAN_REGION_BYTES: u64 = 64 * 1024;
pub(crate) const DEVICE_HEADER_BYTES: usize = 80;
pub(crate) const DEVICE_COMMAND_BYTES: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub(crate) enum JointError {
    #[error("invalid schedule or producer geometry")]
    Geometry,
    #[error("plan exceeds T26 capacity ceiling")]
    Capacity,
    #[error("arithmetic or cursor overflow")]
    Overflow,
    #[error("invalid PoW difficulty or out-of-range nonce")]
    Difficulty,
}

impl From<PlanError> for JointError {
    fn from(error: PlanError) -> Self {
        match error {
            PlanError::Geometry => Self::Geometry,
            PlanError::Difficulty => Self::Difficulty,
            PlanError::Overflow => Self::Overflow,
            PlanError::Capacity => Self::Capacity,
        }
    }
}

/// Explicit absence receipt when no bigint bridge registration is scheduled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AbsenceReceipt {
    generation: u64,
}

impl AbsenceReceipt {
    pub(crate) fn new(generation: u64) -> Self {
        Self { generation }
    }

    pub(crate) fn generation(self) -> u64 {
        self.generation
    }
}

/// Proves Xbigint registration ran on the post-split (shared) or pre-K (unshared) cursor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegistrationReceipt {
    generation: u64,
}

impl RegistrationReceipt {
    pub(crate) fn new(generation: u64) -> Self {
        Self { generation }
    }

    pub(crate) fn generation(self) -> u64 {
        self.generation
    }
}

/// Typed bridge handoff required by K RAM registration node 7.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BridgeExit {
    Absent(AbsenceReceipt),
    Registered(RegistrationReceipt),
}
