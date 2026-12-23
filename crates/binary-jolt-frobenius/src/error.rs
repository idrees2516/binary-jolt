//! The frobenius fold's error surface.

use thiserror::Error;

/// Why a folded proof cannot be produced.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// The batch dimension is outside the admitted range.
    #[error("the batch is outside the admitted range")]
    Shape,
    /// The witness's length does not match the batch.
    #[error("the witness does not match the batch")]
    InputLength,
    /// The packed residual is nonzero, so no proof exists.
    #[error("the packed residual is nonzero")]
    NonVanishing,
}

/// Why a folded proof is rejected.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The batch dimension is outside the admitted range.
    #[error("the batch is outside the admitted range")]
    Shape,
    /// The message stream has the wrong length.
    #[error("the message stream has the wrong length")]
    MessageCount,
    /// A round does not balance against the previous one.
    #[error("a round does not balance")]
    RoundMismatch,
    /// The final claims do not match the running value.
    #[error("the claims do not match the running value")]
    ClaimMismatch,
}
