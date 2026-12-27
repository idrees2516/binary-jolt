//! The placed native integer path and its device capability boundary.

pub(super) mod native;
mod partials;
#[cfg_attr(
    not(feature = "cuda"),
    expect(dead_code, reason = "host planning uses the table declarations")
)]
mod piop;
pub(super) use piop::resident_fault;
pub use piop::ResidentFault;
#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
pub(super) mod shared;
mod strict;
#[cfg_attr(
    not(feature = "cuda"),
    expect(dead_code, reason = "host planning uses the table declarations")
)]
pub(crate) mod tree;

use binary_jolt_prover::error::BinaryJoltProverError;
use std::sync::atomic::Ordering;

use super::CudaSession;

use crate::device::{schedule::ScheduleError, GpuError, PlanError, Refusal};
use binary_jolt_verifier::bitz::exponent::BitzError as ExponentError;
use std::error::Error;

pub(crate) use native::BitzLayouts;
use native::MissingPlacement;
pub(crate) use strict::{check_whir_close, AdmittedArithmetic};
pub(in crate::backend) use strict::{
    finish_strict_bigint_slot, invalidate_strict_bigint_slot, ResidentBigintPayloads,
    StrictBigintState, StrictDispatch,
};
pub(crate) use tree::{AbsenceReceipt, BridgeExit, RegistrationReceipt};

#[derive(Debug, thiserror::Error)]
pub enum BitzError {
    #[error("resident BitZ fault {0:?}")]
    Resident(ResidentFault),
    #[error("the shape already declares an integer proof")]
    Declared,
    #[error("the BitZ inputs disagree with the admitted integer layout")]
    Shape,
    #[error("the BitZ layer receipt disagrees with its schedule")]
    ScheduleReceipt,
    #[error(transparent)]
    Device(Box<dyn Error + Send + Sync>),
    #[error(transparent)]
    Gpu(#[from] GpuError),
    #[error(transparent)]
    Plan(#[from] PlanError),
    #[error(transparent)]
    Capacity(#[from] Refusal),
    #[error(transparent)]
    Schedule(#[from] ScheduleError),
    #[error(transparent)]
    Exponent(#[from] ExponentError),
}

fn device_error(error: impl Error + Send + Sync + 'static) -> BitzError {
    BitzError::Device(Box::new(error))
}

// A host bigint witness cannot establish the replay binding, even when the
// statement has no M records and the session declares no auxiliary slots.
pub(super) fn check_placement(
    strict: bool,
    live_bigint: bool,
    bigint_input: bool,
) -> Result<(), BinaryJoltProverError> {
    if strict && (live_bigint || bigint_input) {
        crate::device::telemetry::decline("bitz.missing_placement", true);
        return Err(BinaryJoltProverError::Device(Box::new(MissingPlacement)));
    }
    Ok(())
}

// keep: (e) X-only input cannot bypass the strict guard via either representation.
#[test]
fn strict_bigint_requires_placement() {
    use super::observe_batch;
    use crate::device::telemetry::{Outcome, Stage};
    use crate::device::DeviceTelemetry;

    for (live, input) in [(true, false), (false, true), (true, true)] {
        let (result, events) = observe_batch(Stage::Bitz, || check_placement(true, live, input));
        assert_eq!(events.len(), 1);
        assert_eq!(
            events[0].outcome,
            Outcome::Refused("bitz.missing_placement")
        );
        assert_eq!(events[0].traffic, DeviceTelemetry::default());
        assert!(matches!(
            result,
            Err(BinaryJoltProverError::Device(error)) if error.is::<MissingPlacement>()
        ));
        assert!(check_placement(false, live, input).is_ok());
    }
    assert!(check_placement(true, false, false).is_ok());
}

impl CudaSession<'_> {
    /// The number of integer arithmetic proofs completed on the device.
    pub fn bitz_runs(&self) -> usize {
        self.bitz_runs.load(Ordering::Relaxed)
    }
}
