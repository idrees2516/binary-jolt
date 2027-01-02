//! The lane reducers: real statements through the aggregate's seam.
//!
//! [`SyntheticReducer`](crate::profile::SyntheticReducer) is the reference
//! the tests and the benchmark ride; the reducers here are the real ones —
//! each takes a lane's actual witness material, recomputes the lane's own
//! relation over it, and packages the residuals and evaluation claims as
//! the member the walks prove:
//!
//! - [`sha256`](self) — one SHA-256 compression: the message-schedule
//!   induction and the digest relation, recomputed against the
//!   `binary-jolt-sha256-gkr` netlist crate's own reference compression.
//! - [`keccak`](self) — one Keccak-f[1600] permutation: the lane output
//!   against `binary-jolt-keccak-f`'s own permutation.
//! - [`omelette`](self) — one Omelette hash-chain segment: the link
//!   relation under the Omelette lane's own tagged compression `H_t`.
//! - [`chunk`](self) — a continuation chunk's final openings: the
//!   adapter the recursion lane's committed RAM-snapshot openings fill.
//!
//! The discipline is the profile module's: the residuals these reducers
//! return are the lane's relations *evaluated on real witness data* — a
//! witness that lies about any word leaves a non-vanishing cell, and the
//! aggregate's prove fails on it, never the verify.

pub mod chunk;
pub mod keccak;
pub mod omelette;
pub mod sha256;

pub use chunk::{ChunkOpenings, ChunkOpeningsReducer};
pub use keccak::{KeccakPermutationReducer, KeccakPermutationWitness};
pub use omelette::{OmeletteChainReducer, OmeletteChainWitness};
pub use sha256::{Sha256CompressionReducer, Sha256Witness};
