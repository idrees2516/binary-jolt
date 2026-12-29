//! The Binary Jolt zero-knowledge prover. It drives the existing prover stages
//! with a seed, adds a one-time pad to every element it sends, commits the
//! trace with the hiding commitment through `binary-jolt-pcs`, proves the
//! recorded checks on hidden values, then opens the private trace.

#![forbid(unsafe_code)]

mod body;
mod hiding;
mod pads;
pub mod residual;
mod seed;

#[cfg(feature = "test-utils")]
pub use body::prove_changed;
pub use body::{prove, prove_advised, BodyError, ZkDriver};
pub use hiding::{Hiding, HidingError, RecordError};
pub use pads::{integer_pads, pads, Masks, PadError, Padding};
pub use seed::{
    Boundary, CommitmentOrdinal, Event, EventOrdinal, Seed, Session, StateSalt, StreamError,
    Streams, TreeLevel, BRIDGE_CELLS,
};
