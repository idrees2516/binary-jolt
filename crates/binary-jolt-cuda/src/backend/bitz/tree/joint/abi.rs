//! Bridge handoff receipts for BitZ and Keccak schedules.

/// Explicit absence receipt when no bigint bridge registration is scheduled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AbsenceReceipt(u64);

impl AbsenceReceipt {
    pub(crate) fn new(generation: u64) -> Self {
        Self(generation)
    }

    pub(crate) fn generation(self) -> u64 {
        self.0
    }
}

/// Proves Xbigint registration ran on the post-split (shared) or pre-K (unshared) cursor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegistrationReceipt(u64);

impl RegistrationReceipt {
    pub(crate) fn new(generation: u64) -> Self {
        Self(generation)
    }

    pub(crate) fn generation(self) -> u64 {
        self.0
    }
}

/// Typed bridge handoff required by K RAM registration node 7.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BridgeExit {
    Absent(AbsenceReceipt),
    Registered(RegistrationReceipt),
}
