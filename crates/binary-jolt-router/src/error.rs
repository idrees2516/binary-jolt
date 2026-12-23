//! The router's error surface.

use thiserror::Error;

/// Why a routed proof cannot be produced.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// The batch dimension is outside the admitted range.
    #[error("the batch is outside the admitted range")]
    Shape,
    /// The witness's length does not match the batch.
    #[error("the witness does not match the batch")]
    InputLength,
    /// A check gate's residual is nonzero, so no proof exists.
    #[error("a check gate's residual is nonzero")]
    NonVanishing,
    /// The host refused an allocation.
    #[error("the host refused an allocation")]
    Memory,
}

/// Why the tensor or the witness does not match the netlist.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum ShapeError {
    /// The dimensions do not fit the netlist.
    #[error("the dimensions do not fit the netlist")]
    Mismatch,
}

/// Why a routed proof is rejected.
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
    /// The revealed values do not sum to the verified combination.
    #[error("the revealed values do not sum")]
    RevealMismatch,
    /// A revealed claim is inconsistent with the stage.
    #[error("a revealed claim is inconsistent")]
    StageMismatch,
}
