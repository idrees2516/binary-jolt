//! Definitions that the Binary Jolt zero-knowledge prover and verifier share:
//! the pad layout derived from the public shape, the rows of checks on hidden
//! values, and the identifiers of zero-knowledge proofs and transcripts.
//! Everything here is a verifier input, so the crate carries the verifier's
//! lint set.

#![forbid(unsafe_code)]
#![deny(
    clippy::indexing_slicing,
    clippy::get_unwrap,
    clippy::string_slice,
    clippy::fallible_impl_from,
    clippy::mem_forget,
    clippy::exit,
    clippy::panic_in_result_fn,
    clippy::let_underscore_must_use,
    clippy::host_endian_bytes,
    clippy::wildcard_enum_match_arm
)]
#![warn(
    clippy::match_same_arms,
    clippy::fn_params_excessive_bools,
    clippy::struct_excessive_bools,
    clippy::unnecessary_wraps
)]

mod catalogue;
mod codes;
pub mod residual;
pub mod rows;

pub use binary_jolt_transcript::event::{
    domain, Action, ClearSends, Encoding, EventId, Message, Sends,
};
pub use binary_jolt_transcript::LANE_RATE_BYTES;
pub use catalogue::{projection, CatalogueError, Profile, ZkSet, CATALOGUE, ZK_BACKEND};
pub use codes::{CutObject, Object, Role, Side, Stream, SEED_LABEL};
pub use jolt_field::F128;
pub use jolt_zk::masking::{
    AffineRow, PadIndex, PadLayout, ProductOperand, ProductPair, ProductRow, ResidualRelation,
    ResidualVar,
};
