//! The streaming aggregate lane: every lane's reductions — vanishing
//! residuals and evaluation claims — through two walks over one transcript,
//! committed under kestrel, batched on the Guan scheduler's frontier.
//!
//! This is the lane the FluxePay research priced as the fork's missing
//! glue: the composition that turns the standalone pieces into a proof
//! aggregation service, every part from our own stack, shaped so any
//! statement family — a hash permutation, a signature check, a zkVM
//! chunk's openings — feeds it.
//!
//! - **[`crate::profile`]** — the member model and the reducer seam: a
//!   [`Profile`](crate::profile::Profile) names the shape (the common
//!   cube, the residuals and evaluations one member carries), a
//!   [`Member`](crate::profile::Member) is one unit of work in it, and a
//!   lane plugs in by implementing
//!   [`StatementReducer`](crate::profile::StatementReducer) for its witness
//!   type.
//! - **[`crate::challenger`]** — both walk contracts over
//!   `binary-jolt-transcript`'s [`LaneKeccak`] duplex: the first lane in
//!   the fork whose challenges bind to the real transcript instead of a
//!   caller-side test sponge.
//! - **[`crate::packing`]** — the witness packing: tables of F₂₁₂₈ cells
//!   into kestrel ring elements, four 32-bit words per cell, and the
//!   stacked flat-lattice layout everything commits under.
//! - **[`crate::statement`]** — the aggregate statement: the profile, the
//!   members' public claims, the stacked commitment's digest, and the
//!   canonical binding order both sides absorb.
//! - **[`crate::aggregate`]** — the protocol: the stacked kestrel
//!   commitment (standard unstructured MSIS, transparent), the BinaryShout
//!   walk proving every residual vanishes, the BinaryTwist walk moving all
//!   evaluation claims to one bound point — in two modes.
//! - **[`crate::incremental`]** — the streaming aggregator: members arrive
//!   one at a time, the Guan interval-merging scheduler's binary-expansion
//!   law owns the batch structure, and the standing frontier holds one
//!   complete batch per set bit of the push count — at a power-of-two
//!   count the single standing proof *is* the one-shot compact aggregate.
//!
//! - **[`crate::whir`]** — the complete succinct mode's binding: the same
//!   witness committed with the fork's WHIR bits commitment, the leftovers
//!   reduced to one functional by a degree-2 sum-check and closed by one
//!   bit-column opening.
//!
//! # The three modes
//!
//! - **Revealed** — complete and sound today: the proof carries the
//!   members, the verifier re-derives the stacked commitment and checks
//!   the digest, and checks every residual vanishes and every value is its
//!   table's true evaluation.
//! - **Succinct** — the reduction layer alone: the proof is the two walks,
//!   and the returned [`Leftover`] — the placed residuals' and the
//!   challenge-weighted combination's evaluations at their bound points —
//!   is the caller's to authenticate against the stacked commitment. This
//!   is the deferral contract every reduction lane in this fork carries.
//! - **Whir** — complete and succinct: the witness bound with the fork's
//!   WHIR bits commitment, the walks' leftovers batched to one functional
//!   and reduced by one sum-check to the cell extension's value at a
//!   random point, closed by one bit-column opening. The proof is
//!   logarithmic in the batch — the per-member claims of the deferred
//!   mode never enter it.
//!
//! # Security
//!
//! The commitment layer is standard unstructured MSIS over the flat
//! seed-expanded matrices — transparent, no trusted setup, no structure
//! beyond the seed. The reduction layers are the shout and the twist
//! walks, their soundness owned by the twist lane, their challenges bound
//! to the Keccak lane transcript over the statement. What is **not**
//! claimed: a Fiat–Shamir analysis of the combined composition (the QROM
//! statement the stack's other lanes also defer), and — in succinct mode —
//! the authentication of the leftovers in the deferred succinct mode,
//! which is the caller's; the WHIR mode closes them through the fork's
//! own bits commitment, whose soundness is the WHIR protocol's. The
//! lane's tests pin every mode's rejection behavior, including a
//! systematic mutation sweep over every field element of the deferred
//! proof and the WHIR mode's tamper battery.

#![deny(missing_docs)]

pub mod aggregate;
pub mod challenger;
pub mod incremental;
pub mod packing;
pub mod profile;
pub mod reducers;
pub mod statement;
pub mod whir;

pub use aggregate::{AggregateProof, Leftover, Mode, ProveError, ProveOutcome, VerifyError};
pub use challenger::{KeccakSponge, LaneChallenger, Transcript, AGGPROOF_DOMAIN};
pub use incremental::{AggFoldHook, FrontierBatch, Metrics, StreamingAggregator};
pub use profile::{
    EvaluationClaim, Member, Profile, ProfileError, SplitMix64, StatementReducer, SyntheticReducer,
};
pub use reducers::{
    ChunkOpenings, ChunkOpeningsReducer, KeccakPermutationReducer, KeccakPermutationWitness,
    OmeletteChainReducer, OmeletteChainWitness, Sha256CompressionReducer, Sha256Witness,
};
pub use statement::{AggParams, AggregateStatement, MemberPublic};
pub use whir::{
    BindingError, LeftoverWeights, ReduceProof, TableWeight, WhirBinding, HASH_SUITE, WHIR_DOMAIN,
};
