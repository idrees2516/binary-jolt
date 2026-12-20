use thiserror::Error;

/// The batch dimension is outside the admitted range.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ShapeError {
    /// `log_instances` is outside `0..=MAX_LOG_INSTANCES`.
    #[error("log_instances outside the admitted range")]
    LogInstances,
}

/// Why witness generation or proving failed.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// The batch dimension is invalid.
    #[error("invalid shape")]
    Shape,
    /// The input list does not match the padded instance count.
    #[error("wrong number of compression inputs")]
    InputLength,
    /// An allocation exceeded memory.
    #[error("allocation exceeded memory")]
    Memory,
}

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The batch dimension is invalid.
    #[error("invalid shape")]
    Shape,
    /// The proof ended before a sumcheck did, or messages remain after the end.
    #[error("message stream exhausted or trailing")]
    MessageCount,
    /// A round message does not sum to the running value.
    #[error("sumcheck round mismatch")]
    RoundMismatch,
    /// A final claim is inconsistent with the sumcheck or the netlist.
    #[error("claim mismatch")]
    ClaimMismatch,
    /// A claim decomposes onto buses the netlist does not have.
    #[error("decomposition references an unknown bus")]
    UnknownBus,
}
