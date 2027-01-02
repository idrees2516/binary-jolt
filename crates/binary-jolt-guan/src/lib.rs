//! The Guan IVC compiler: the interval-merging scheduler, the witness
//! lanes' guards, and the proof-carrying-data composition.
//!
//! This crate holds the Part 2 pieces of the plan:
//!
//! The construction follows Ziyi Guan, *Incrementally Verifiable
//! Computation in the Random Oracle Model* (IACR ePrint 2026/3552,
//! ia.cr/2026/3552): the scheduler-and-receipts shape this crate
//! implements is that paper's compiler discipline — the interval-merging
//! frontier, the per-fold receipts, the proof-carrying-data
//! composition. The paper's own theorems are not reproduced here and
//! its ePrint listing was not reachable from the development host: the
//! citation is the claim to check this lane against before any external
//! release, and no QROM analysis of this crate is claimed (see the
//! security notes below).
//!
//! - [`scheduler`](crate::scheduler) is the **Bentley–Saxe online
//!   interval-merging scheduler**: every increment is one unit interval,
//!   equal-height adjacent segments fold the moment both stand, and the
//!   frontier stays the binary expansion of the push count — at most
//!   `⌊log2 n⌋ + 1` open segments, amortized one fold per increment, and
//!   a balanced `⌊log2 n⌋`-deep fold tree instead of a linear chain.
//!   The deferred policy
//!   ([`scheduler::MergePolicy::Deferred`](crate::scheduler::MergePolicy))
//!   is the retention-versus-depth trade: folds wait for the frontier's
//!   cap, the fold count for an unfinished chain drops, and un-folded
//!   intervals retain longer.
//! - [`witness`](crate::witness) is the **witness-lane discipline**:
//!   *deterministic IVC-for-P* — statements recompute from the public
//!   source, the verifier trusts no artifact copy — against *streaming
//!   NP* — statements and witnesses arrive once and the verifier takes
//!   the statements as the input's own claims. The two lanes are two
//!   driver types, [`driver::DeterministicIvc`] and
//!   [`driver::StreamingIvc`], so the discipline is in the API.
//! - [`host`](crate::host) is the **host-only pending material**: the
//!   streaming lane's captured witnesses under a budget that rejects
//!   rather than drops, and the canary + leak guard that keeps pending
//!   prover material out of every artifact.
//! - [`pcd`](crate::pcd) is the **proof-carrying-data composition**: the
//!   fold algebra — leaf claims, fold challenges, parent claims, all
//!   localized Blake3 cascades — the [`pcd::FoldReceipt`]s pinning every
//!   fold, and [`pcd::ChainMaterial`], whose single-segment form
//!   ([`pcd::PcdMessage`]) verifies standalone and continues inside
//!   another chain: proof-carrying data.
//! - [`relay`](crate::relay) is the **bounded PCD relay**: the flattening
//!   that keeps a chain of chains inside the codec's nesting bound by
//!   rolling chains over into a flat log of standalone messages, with
//!   the relay's own public digest over the log — the DAG shape, not
//!   the linear nest.
//! - [`driver`](crate::driver) is the **IVC driver** wiring the lanes to
//!   the scheduler, `finish` as the standing frontier, `finish_rooted`
//!   folding the frontier into one root claim, and `adopt` taking a
//!   verified message as the chain's continuation.
//! - [`hooks`](crate::hooks) is the **fold hook**: where the caller's
//!   real per-fold proofs ride — host-side only, never serialized.
//! - [`transcript`](crate::transcript) is the **deterministic
//!   Fiat–Shamir transcript** binding the whole log in order into the
//!   artifact's public digest.
//! - [`codec`](crate::codec) is the **canonical artifact codec** — the
//!   only encoding path, no serde anywhere, and every encoding passes
//!   the leak scan.
//!
//! # Security
//!
//! The scheduler is exact bookkeeping — its laws are tested as
//! identities, no assumption. The fold algebra and the transcript are
//! Blake3 hash cascades: receipts and the public digest bind their
//! inputs collision-resistently in the random-oracle model; no QROM
//! analysis is claimed. The reference leaf attestation binds the
//! statement's fields — it does not prove the io relation: on the
//! deterministic lane the verifier recomputes every statement from the
//! source, and on the streaming lane the io relation's soundness is the
//! caller's per-step proof — this crate composes proofs, the per-step
//! proofs are the Virtual Spartan lane's. Host-only material — pending
//! prover configuration, captured streaming witnesses — never
//! serializes: the crate has no serde, the artifact types cannot reach
//! the host types, and every encoding is scanned against the host
//! canary before it leaves the prover.
#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod codec;
pub mod driver;
mod error;
pub mod hooks;
pub mod host;
pub mod pcd;
pub mod relay;
pub mod scheduler;
pub mod transcript;
pub mod witness;

pub use driver::{
    verify_deterministic, verify_streaming, DeterministicIvc, IvcArtifact, StreamingIvc,
};
pub use error::{ProveError, SchedulerError, VerifierError};
pub use hooks::{CountingHook, FoldHook, ProofFoldHook};
pub use host::{canary_from_seed, HostLeakGuard, PendingProverConfig, CANARY_LEN};
pub use pcd::{
    fold_challenge, fold_claim, fold_digest_chain, leaf_claim, verify_message, walk_material,
    Admission, ChainMaterial, FoldReceipt, FrontierEntry, PcdMessage, SecurityBasis,
    StepStatement, DIGEST_BYTES,
};
pub use relay::{verify_relay, PcdRelay, RelayArtifact};
pub use scheduler::{
    IntervalScheduler, MergeEvent, MergePolicy, SchedulerMetrics, Segment, MAX_SEGMENT_HEIGHT,
};
pub use transcript::Transcript;
pub use witness::{SeededDigestSource, Sha256ChainSource, StepSource, StreamingInput, WitnessLane};
