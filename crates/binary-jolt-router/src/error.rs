use thiserror::Error;

/// The routing dimension is outside the admitted range or is not a cube.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ShapeError {
    /// The target or source table length is not a power of two.
    #[error("routing tables must be powers of two long")]
    Cube,
    /// The routing references a source outside the source table.
    #[error("routing references a source outside the table")]
    Source,
}

/// Why witness preparation or proving failed.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// The tables or the routing have an invalid shape.
    #[error("invalid shape")]
    Shape,
    /// A table's length does not match the routing's dimension.
    #[error("wrong table length")]
    InputLength,
    /// An allocation exceeded memory.
    #[error("allocation exceeded memory")]
    Memory,
    /// The routed residual does not vanish, so no routing proof exists.
    #[error("the routed residual does not vanish")]
    NonVanishing,
    /// The store timeline's increment residual does not vanish.
    #[error("the increment residual does not vanish")]
    Increment,
}

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The routing or dimensions are invalid.
    #[error("invalid shape")]
    Shape,
    /// The proof ended before a sum-check did, or messages remain after the end.
    #[error("message stream exhausted or trailing")]
    MessageCount,
    /// A round message does not sum to the running value.
    #[error("sum-check round mismatch")]
    RoundMismatch,
    /// A final claim is inconsistent with the sum-check or the routing.
    #[error("claim mismatch")]
    ClaimMismatch,
}
