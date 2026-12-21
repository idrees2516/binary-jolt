use thiserror::Error;

/// Why witness generation, proving or the EIP-152 decoder failed.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum FamilyError {
    /// The input list does not match the padded instance count.
    #[error("wrong number of family inputs")]
    InputLength,
    /// An EIP-152 input is not exactly 213 bytes.
    #[error("input length for BLAKE2 F precompile should be exactly 213 bytes")]
    Eip152Length,
    /// An EIP-152 final-block byte is neither 0 nor 1.
    #[error("incorrect final block indicator flag")]
    Eip152Flag,
    /// The netlist's shape does not match the witness the caller supplied.
    #[error("netlist shape mismatch")]
    Shape,
}
