//! The integer PIOP's sent residues as values of a domain over its prime field.

use crate::bitz::piop::PiopSend;
use crate::error::BinaryJoltVerifierError;
use binary_jolt_integer::Residue;
use jolt_field::Ring;
use jolt_transcript::{ClaimDomain, ClaimMismatch, ClearDomain};

/// The counterpart of [`StageDomain`](super::StageDomain) under the proof's
/// modulus: a sent residue is a value that the checks add, scale by public
/// residues and multiply through the domain.
pub trait PrimeDomain<'q>: ClaimDomain<Residue<'q>> {
    fn private(&mut self, wire: Residue<'q>) -> Self::Value;

    /// Preserve the PIOP's mismatch error for clear comparisons.
    fn error(
        error: Self::Error,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError;

    /// Names the sent vector that the next private reads decode.
    fn receive(&mut self, _send: PiopSend) {}

    /// The free cells `P_a` and `P_b` of a padded domain, whose PIOP checks
    /// its outer terminal by the prime-field residual after `u`.
    fn free_cells(&self) -> Option<[Self::Value; 2]> {
        None
    }

    fn sub(&self, x: &Self::Value, y: &Self::Value) -> Self::Value {
        self.add(x, &self.scale(y, -Residue::from_u64(1)))
    }

    /// `x = c` for a public `c`.
    fn check_constant(&mut self, x: &Self::Value, c: Residue<'q>) -> Result<(), Self::Error> {
        let difference = self.sub(x, &self.constant(c));
        self.check_zero(difference)
    }
}

impl<'q> PrimeDomain<'q> for ClearDomain {
    fn private(&mut self, wire: Residue<'q>) -> Residue<'q> {
        wire
    }

    fn error(
        _: Self::Error,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }

    fn sub(&self, x: &Residue<'q>, y: &Residue<'q>) -> Residue<'q> {
        *x - *y
    }

    /// Compares without residue operators, so it needs no modulus lease.
    fn check_constant(&mut self, x: &Residue<'q>, c: Residue<'q>) -> Result<(), ClaimMismatch> {
        if *x == c {
            Ok(())
        } else {
            Err(ClaimMismatch)
        }
    }
}

/// Work over the prime-field domain that a stage domain pairs with.
pub trait PrimeWork {
    type Output;

    fn run<P: for<'q> PrimeDomain<'q>>(self, prime: &mut P) -> Self::Output;
}
