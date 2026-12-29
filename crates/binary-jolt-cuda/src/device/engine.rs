//! Phase P2 declaration-driven GPU sumcheck batch engine.
//!
//! Provides the shared declarative batch model ([`BatchDecl`] / [`MemberDecl`] /
//! [`Expr`]), schedule lowerer, arena storage planner, and receipt codec
//! ([`LoweredSchedule`], [`CoreStorage`]), plus the `cuda`-gated checked
//! [`BatchSession`] lifecycle runner over `cuda/engine/{common.cuh,eq.cu,round.cu}`.

mod decl;
mod error;
mod ffi;
mod plan;
#[cfg(feature = "cuda")]
mod runner;
#[cfg(all(test, feature = "cuda"))]
mod tests;

pub use decl::{
    BatchDecl, EvalDecl, Expr, MemberDecl, PhaseDecl, PhaseKind, PointRef, ScalarRef, SummandKind,
    TableRef, MAX_DEGREE, WIRE_SLOTS,
};
pub use error::EngineError;
pub use ffi::{MAX_POINT_BITS, MAX_TAIL_ROUNDS};
pub use plan::{
    compute_tail_start, grid_blocks, split_point_layout, suffix_fields, suffix_windows,
    CoreStorage, EqWindow, ExitOpPlan, LoweredSchedule, PositiveGrind, RoundOpPlan, BLOCK_THREADS,
    ENGINE_PARTIALS_FIELDS, MAX_BLOCKS, TAIL_PAIRS,
};
#[cfg(feature = "cuda")]
pub use runner::{
    BatchSession, DirectRoundSpec, EqMode, EqProtection, EqSource, ExternalLaunch,
    ExternalSinkMode, ExternalSinkSpec, FusedGruenSpec, FusedRoundSpec, PolyInput, RoundSink,
    TableAccess, TailGruenSpec, TailMemberSpec, TailTerminalSpec,
};
