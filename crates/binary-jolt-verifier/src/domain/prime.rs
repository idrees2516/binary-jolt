//! The integer PIOP's sent residues as values of a domain over its prime field.

use crate::bitz::piop::{IntegerPads, PiopSend};
use crate::error::BinaryJoltVerifierError;
use binary_jolt_integer::{ProofPrime, Residue};
use jolt_field::Ring;
use jolt_transcript::{ClaimDomain, ClearDomain};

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

    /// The [`BatchedTarget`] of a bit query value, or none when the value is
    /// not public up to the pads.
    fn batched_target(&self, value: &Self::Value) -> Option<BatchedTarget<'q>>;

    fn sub(&self, x: &Self::Value, y: &Self::Value) -> Self::Value {
        self.add(x, &self.scale(y, -Residue::from_u64(1)))
    }
}

/// A bit query value `u_* - sum_i lambda_i P_i` as its public target `u_*`
/// and the weights `lambda_i` of the integer pads in send order
/// (`specs/zk-bitz.md`, "From prime-field checks to the exponent circuit").
/// A clear value has no pads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchedTarget<'q> {
    pub target: Residue<'q>,
    pub weights: Vec<Residue<'q>>,
}

impl<'q> PrimeDomain<'q> for ClearDomain {
    fn private(&mut self, wire: Residue<'q>) -> Residue<'q> {
        wire
    }

    fn batched_target(&self, value: &Residue<'q>) -> Option<BatchedTarget<'q>> {
        Some(BatchedTarget {
            target: *value,
            weights: Vec::new(),
        })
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
}

/// Work over the prime-field domain that a stage domain pairs with.
pub trait PrimeWork<'q> {
    type Output;

    /// The proof's prime and the integer pads of a zero-knowledge schedule.
    fn pads(&self) -> (ProofPrime<'q>, Option<&IntegerPads>);

    fn run<P: PrimeDomain<'q>>(
        self,
        prime: &mut P,
    ) -> Result<Self::Output, BinaryJoltVerifierError>;
}
