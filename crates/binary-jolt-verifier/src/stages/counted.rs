//! Clear arithmetic for tests that counts what a terminal defines.

use crate::domain::StageDomain;
use crate::error::BinaryJoltVerifierError;
use jolt_field::F128;
use jolt_transcript::{ClaimDomain, ClaimMismatch, ClearDomain};

/// Counts intermediate products, then final pairs.
#[derive(Default)]
pub(crate) struct Counted(pub usize, pub usize);

impl ClaimDomain<F128> for Counted {
    type Value = F128;
    type Error = ClaimMismatch;
    fn constant(&self, value: F128) -> F128 {
        value
    }
    fn add(&self, x: &F128, y: &F128) -> F128 {
        *x + *y
    }
    fn scale(&self, x: &F128, weight: F128) -> F128 {
        *x * weight
    }
    fn define_auxiliary(&mut self, value: F128) -> Result<F128, ClaimMismatch> {
        Ok(value)
    }
    fn product(&mut self, x: F128, y: F128) -> Result<F128, ClaimMismatch> {
        self.0 += 1;
        Ok(x * y)
    }
    fn products_into(
        &mut self,
        first: (F128, F128),
        rest: Vec<(F128, F128)>,
        target: F128,
    ) -> Result<(), ClaimMismatch> {
        self.1 += 1 + rest.len();
        ClearDomain.products_into(first, rest, target)
    }
    fn check_zero(&mut self, value: F128) -> Result<(), ClaimMismatch> {
        ClearDomain.check_zero(value)
    }
}

impl StageDomain for Counted {
    fn private(&mut self, wire: F128) -> Result<F128, BinaryJoltVerifierError> {
        Ok(wire)
    }
    fn error(
        _: ClaimMismatch,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }
}
