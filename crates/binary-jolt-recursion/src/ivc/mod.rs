//! The interval-merging IVC lane (Parts 2A/2B/2C of the paper-driven
//! optimization plan, `specs/paper-optimization-plan.md`).
//!
//! * [`interval`] — the Bentley–Saxe interval set: the merge rule, the
//!   maximal ready partitions, and the K-capped flat-RAM variant.
//! * [`scheduler`] — the pluggable interval scheduler with host-only
//!   pending state, driving any [`IntervalProver`](scheduler::IntervalProver)
//!   (the existing SHA-256/Keccak GKR provers in Phase 4).
//! * [`scope`] — the compile-time wall between IVC for P and streaming NP
//!   that Guan's Theorem 2 draws.

pub mod interval;
pub mod scheduler;
pub mod scope;

pub use interval::{capped_partition, ready_partition, Interval};
pub use scheduler::{IntervalProver, Scheduler, StepView};
pub use scope::{IvcClaim, IvcForP, Scoped, StreamedStatement, StreamingNp};
