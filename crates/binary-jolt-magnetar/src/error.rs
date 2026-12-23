use thiserror::Error;

/// The batch dimension is outside the admitted range.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ShapeError {
    /// `log_instances` is outside `0..=MAX_LOG_INSTANCES`.
    #[error("log_instances outside the admitted range")]
    LogInstances,
}

/// Why witness preparation or proving failed.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// The batch dimension is invalid.
    #[error("invalid shape")]
    Shape,
    /// The witness does not match the padded batch.
    #[error("wrong number of boundary rows")]
    InputLength,
    /// An allocation exceeded memory.
    #[error("allocation exceeded memory")]
    Memory,
    /// The witness does not satisfy the flat rows: the outer sum-check's
    /// claimed total is not zero, so no proof exists.
    #[error("the witness does not satisfy the flat rows")]
    NonVanishing,
}

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The batch dimension is invalid.
    #[error("invalid shape")]
    Shape,
    /// The proof ended before a sum-check did, or messages remain after the end.
    #[error("message stream exhausted or trailing")]
    MessageCount,
    /// A round message does not sum to the running value.
    #[error("sum-check round mismatch")]
    RoundMismatch,
    /// A final claim is inconsistent with the sum-check or the netlist.
    #[error("claim mismatch")]
    ClaimMismatch,
}
