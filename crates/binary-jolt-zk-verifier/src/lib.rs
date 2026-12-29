//! The Binary Jolt zero-knowledge verifier. It replays the stage verifier on
//! values hidden by one-time pads, checks the proof that the recorded checks
//! hold, and opens the hiding commitment of the trace on the claims that remain.
//! It depends on no prover crate, so it builds wherever
//! `binary-jolt-verifier` builds, including the zkVM guest.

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

mod entry;
pub mod opening;
pub mod prime;
pub mod residual;
pub mod rows;
pub mod run;
mod scheme;

pub use entry::{
    advice_session, execution_digest, inspect, session, session_id, verify, write_header,
    AdvisedHeader, Context, EntryError, Front, Header, Sessions, COMMITMENT_MARKER,
};
pub use prime::{PrimeError, PrimeRecording};
pub use residual::{Equation, Opening, ResidualError, ResidualProof};
pub use rows::{Counting, Recording};
pub use scheme::{tree_tag, StaticSlot, ZkBits};

#[cfg(test)]
mod tests {
    use binary_jolt_verifier::whir::params::ParameterSet;
    use binary_jolt_zk_common::{projection, CATALOGUE};

    // keep: (c) the base verifier recognizes exactly the ZK sets the catalogue allocates, so drift fails here
    #[test]
    #[expect(
        clippy::unwrap_used,
        reason = "a failed render, read or write fails the drift check"
    )]
    fn admission_projection_matches_the_catalogue() {
        let expected = projection(ParameterSet::all().map(ParameterSet::id), &CATALOGUE).unwrap();
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../binary-jolt-verifier/src/admission/descriptor/zk_generated.rs"
        );
        if std::env::var("UPDATE_ZK_PROJECTION").as_deref() == Ok("1") {
            std::fs::write(path, &expected).unwrap();
        }
        assert_eq!(std::fs::read_to_string(path).unwrap(), expected);
    }
}
