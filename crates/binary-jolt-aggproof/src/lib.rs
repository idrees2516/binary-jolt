//! The aggregate lane: `m` kestrel-committed multilinear claims reduced by
//! one BinaryTwist walk under the stack's real Keccak transcript, with the
//! Guan scheduler owning the streaming frontier's batch structure.
//!
//! This is the lane the FluxePay research priced as the fork's missing glue
//! — the composition that turns the standalone pieces into a proof
//! aggregation service, every part from our own stack:
//!
//! - **[`crate::challenger`]** — the twist challenger contract over
//!   `binary-jolt-transcript`'s [`LaneKeccak`] duplex: the first lane in the
//!   fork whose challenges bind to the real transcript instead of a
//!   caller-side test sponge.
//! - **[`crate::packing`]** — the witness packing: member tables of F₂₁₂₈
//!   cells into kestrel ring elements, four 32-bit words per cell, and the
//!   stacked flat-lattice witness layout all members commit under.
//! - **[`crate::statement`]** — the aggregate statement: the members'
//!   points and claimed values, the stacked commitment's digest, and the
//!   canonical binding order both sides absorb.
//! - **[`crate::aggregate`]** — the protocol: the stacked kestrel
//!   commitment (Module-SIS binding, the transparent flat lane), the
//!   BinaryTwist walk that moves all `m` evaluation claims to one bound
//!   point and folds them into a single leftover opening, in two modes.
//! - **[`crate::incremental`]** — the streaming aggregator: members arrive
//!   one at a time, the Guan interval-merging scheduler's binary-expansion
//!   law owns the batch structure, and every member rides exactly one
//!   twist walk — the standing frontier holds one batch proof per set bit,
//!   `⌊log₂ n⌋ + 1` at most.
//!
//! # The two modes
//!
//! - **Revealed** — complete and sound today: the proof carries the member
//!   tables, the verifier re-derives the stacked kestrel commitment from
//!   the reveal and checks the digest, checks every member's claimed value
//!   as the revealed table's true evaluation, and rebalances the twist
//!   walk. The binding is the flat lane's standard unstructured MSIS
//!   (Lemma 4.1): a reveal that does not match the statement's digest is a
//!   commitment collision.
//! - **Succinct** — the reduction layer alone: the proof is the twist
//!   walk (log-sized round messages, the member claims at the bound point,
//!   the fold weights) and the verifier's rebalance plus the returned
//!   [`TwistClaims`] — one evaluation of the challenge-weighted member
//!   combination at the walk's bound point — is the caller's to
//!   authenticate against the stacked commitment. This is exactly the
//!   deferral contract every reduction lane in this fork carries; the
//!   closing piece is the kestrel folding/quotient sumcheck (the paper's
//!   Section 4.2 protocol, already scaffolded in `binary-jolt-kestrel`'s
//!   `folding` and `quotient` modules), priced as this lane's roadmap
//!   item.
//!
//! # Security
//!
//! The commitment layer is standard unstructured MSIS over the flat
//! seed-expanded matrices — the most conservative lattice bet available:
//! transparent, no trusted setup, no structure beyond the seed. The
//! reduction layer is the twist walk: one degree-2 sum-check whose
//! soundness the twist lane owns, its challenges bound to the Keccak lane
//! transcript over the statement (digest first, then every member's point
//! and value). What is **not** claimed: a Fiat–Shamir analysis of the
//! combined composition (the QROM statement the stack's other lanes also
//! defer), and — in succinct mode — the authentication of the leftover
//! opening, which is the caller's until the kestrel quotient sumcheck
//! lands. The lane's tests pin both modes' rejection behavior: every
//! tampered value, point, claim, message, digest and reveal the battery
//! touches is rejected.

#![deny(missing_docs)]

pub mod aggregate;
pub mod challenger;
pub mod incremental;
pub mod packing;
pub mod statement;

pub use aggregate::{AggregateProof, Mode, ProveError, ProveOutcome, VerifyError};
pub use challenger::{LaneChallenger, AGGPROOF_DOMAIN};
pub use incremental::{AggFoldHook, Metrics, StreamingAggregator};
pub use statement::{AggParams, AggregateStatement, MemberClaim};
