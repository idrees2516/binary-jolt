//! Binary Jolt's unified sum-check runner.
//!
//! One engine drives every sum-check in the protocol stack (VM relations,
//! GKR netlists, and PCS folding) so that the paper-driven upgrades land on
//! a single seam:
//!
//! * **Layouts** ([`Layout`]): the runner supports the MSB half-split
//!   order (bind the first remaining variable; the classic LFKN order) and
//!   the LSB pair-split order (bind the last remaining variable; the
//!   order a streaming, chunk-at-a-time prover prefers, cf. the
//!   small-space Jolt prover, ePrint 2025/611).
//! * **Members** ([`SumcheckMember`]): a protocol contributes a member for
//!   one summand; the runner batches any number of weighted members into a
//!   single combined claim and one challenge sequence, the way Virtual
//!   Spartan batches the two SIMD R1CS relations (Magnetar §5.3) and the
//!   way MosaicPCS batches lifted claims (Magnetar §5.2).
//! * **Round hooks** ([`RoundHooks`]) and challenge sources
//!   ([`ChallengeSource`]): transcript absorption, grinding, and
//!   profile-version bookkeeping attach at the round boundary without the
//!   runner knowing the transcript encoding.
//!
//! The Phase-0 kernel is the fused eq-times-table fold in [`accumulator`]:
//! each round emits the round polynomial from three scans over the live
//! halves, one layout-agnostic pairing rule. Phase 1 replaces the
//! per-member scans with one shared pass (all members see the same
//! challenges, so the folded table state can be shared).
//!
//! Phase-0 scope guard: the runner never samples challenges itself; a
//! caller-supplied source does. Fiat–Shamir determinism therefore stays
//! with the transcript adapter, and the runner cannot silently change an
//! existing transcript's bytes.

pub mod accumulator;
pub mod layout;
pub mod member;
pub mod runner;

pub use accumulator::{EqMulMember, MulTable};
pub use layout::Layout;
pub use member::{SumcheckMember, WeightedClaim};
pub use runner::{ChallengeSource, Error, NoHooks, Prover, ProverRun, RoundHooks, VerifierState, VerifierRun};
