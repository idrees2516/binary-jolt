//! The Binary Jolt zero-knowledge prover. It drives the existing prover stages
//! with a seed, adds a one-time pad to every element it sends, commits the
//! trace with the hiding commitment through `binary-jolt-pcs`, and proves the
//! recorded checks on hidden values. It stops before the openings.

#![forbid(unsafe_code)]

mod body;
mod hiding;
mod pads;
pub mod residual;
mod seed;

pub use body::{prove, BodyError, ZkDriver};
pub use hiding::{Hiding, HidingError, RecordError};
pub use pads::{pads, PadError, Padding};
pub use seed::{
    Boundary, CommitmentOrdinal, Event, EventOrdinal, Seed, Session, StateSalt, StreamError,
    Streams, TreeLevel, BRIDGE_CELLS,
};
