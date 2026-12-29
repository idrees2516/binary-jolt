use binary_jolt_arith::Configuration;
use thiserror::Error;

/// A size or staging shape the residency cannot represent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum GeometryError {
    #[error(
        "a device outer envelope needs a power-of-two cycle count of at least two and at \
         most u64::MAX bytes; {cycles} cycles do not fit"
    )]
    Envelope { cycles: usize },
}

/// A RAM read-check request refused before its device work.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum RamRequestError {
    #[error("initial RAM list has {count} pairs for only {words} addresses")]
    InitialCount { count: usize, words: u64 },
    #[error("RAM address width {bits} exceeds the supported {supported}")]
    AddressBits { bits: usize, supported: usize },
    #[error("RAM port counts do not describe a sparse projection of the cycle domain")]
    PortShape,
    #[error("RAM port references or chronological rows exceed the packed sort capacity")]
    PortEncoding,
}

/// A proof requirement the device session cannot satisfy. Arena capacity
/// failures are reported separately during budget admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum CapabilityMiss {
    #[error("configuration {configuration}; the device cannot prove shared BitZ and Keccak ticks")]
    SharedChainTicks { configuration: Configuration },
    #[error("the session has no matching continuation plan")]
    Continuation,
    #[error("the device plan cannot execute {stage}")]
    Stage { stage: &'static str },
    /// The device prover is clear-only: its bytecode tables omit a zero-knowledge
    /// row's stall term.
    #[error("the device prover cannot prove a zero-knowledge row")]
    ZeroKnowledge,
    /// The configuration has no supported device proof route.
    #[error("configuration {configuration} has no supported device proof route")]
    Configuration { configuration: Configuration },
    /// Hosted ports at `memory.bytecode` require the resident `memory.read` compact port layout.
    #[error(
        "hosted ports at memory.bytecode require the resident memory.read compact port layout"
    )]
    HostedPortReadLayout,
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CudaError {
    #[error(transparent)]
    Geometry(#[from] GeometryError),
    /// A launch dimension does not fit the kernel's 32-bit parameters.
    #[error("launch dimension exceeds the kernel's parameter range")]
    LaunchGeometry,
    #[error("{0}")]
    Capability(#[from] CapabilityMiss),
    #[error(transparent)]
    Ram(#[from] RamRequestError),
}
