use thiserror::Error;

/// The scheme's parameters are outside the admitted range.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ShapeError {
    /// The chunk count or chain steps are outside the admitted range.
    #[error("scheme parameters outside the admitted range")]
    Parameters,
}

/// Why signing, verification or aggregation failed.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// The batch dimension or a table shape is invalid.
    #[error("invalid shape")]
    Shape,
    /// A signature does not verify, or a witness does not match the batch.
    #[error("a signature does not verify")]
    Verification,
    /// An allocation exceeded memory.
    #[error("allocation exceeded memory")]
    Memory,
    /// The flat rows or the routing residual do not vanish.
    #[error("the compression or routing residual does not vanish")]
    NonVanishing,
}

/// Why an aggregate proof was rejected.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The batch dimension is invalid.
    #[error("invalid shape")]
    Shape,
    /// A zero-value chunk's signature is not its public chunk.
    #[error("a zero-value chunk's signature is not its public chunk")]
    ZeroLink,
    /// The compression proof was rejected.
    #[error("compression proof rejected")]
    Compression,
    /// The routing proof was rejected.
    #[error("routing proof rejected")]
    Routing,
    /// An opening is inconsistent with the public constants.
    #[error("opening inconsistent with the public constants")]
    Opening,
}
