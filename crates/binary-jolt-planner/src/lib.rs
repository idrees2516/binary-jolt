//! The offline WHIR schedule planner: the one owner of the Johnson-regime schedule law,
//! exact phase certification, committed-mode selection, composition and family bounds.
//!
//! It certifies and searches schedules with exact rationals and big-integer comparisons;
//! floats only propose candidates. Its output is byte-identical across machines.

pub mod bitz_inventory;
mod bounds;
mod cache;
mod candidates;
#[cfg(feature = "test-utils")]
pub mod catalogue;
mod certificate;
mod compose;
mod cost;
mod emit;
mod exact;
mod families;
mod geometry;
mod grinding_report;
mod join;
pub mod ledger;
mod levels;
mod phases;
mod prover_time;
mod report;
mod row;
mod rust_table;
mod search;
#[cfg(feature = "test-utils")]
pub mod sweeps;
#[cfg(any(test, feature = "test-utils"))]
mod zk_records;

pub use candidates::{Candidates, CandidatesError, LEGACY_IDS, ZK_TRACE_SET};
pub use certificate::{check, check_zk, Certified, CertifiedZk};
pub use compose::{certify_cell, CellBound, CellError, CellInventory, SegmentEnvelope};
pub use emit::{manifest_text, parse_manifest, Manifest, ManifestError};
pub use exact::Dyadic;
pub use families::families_report;
#[cfg(feature = "test-utils")]
pub use grinding_report::family_levels;
pub use grinding_report::{grinding_census, CensusError};
pub use phases::{Phase, Site};
pub use ledger::{ledger_report, soundness_ledger_lean};
pub use report::{
    compose_report, join_report, openings, private_report, table, Openings, ReportError,
};
pub use row::{Row, RowId};
pub use rust_table::{
    johnson_committed_table, johnson_tables, johnson_tables_from, Table, JOHNSON_COMMAND,
};
pub use search::{generate, jobs};
