//! A schedule row: one opening role at one size, with its levels and exact totals.

use std::fmt::{Display, Formatter, Result as FmtResult};

use std::sync::Arc;

use binary_jolt_verifier::whir::lanes::{private_trace_mu, CarryMode};
use binary_jolt_verifier::whir::params::{ParameterSet, SetRole};

use crate::cost::Seconds;
use crate::exact::Bytes;
use crate::levels::{Body, Kinds};

/// The opening an opening schedule serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    Trace,
    Static,
    Snapshot,
}

impl Role {
    pub fn name(self) -> &'static str {
        match self {
            Role::Trace => "trace",
            Role::Static => "static",
            Role::Snapshot => "snapshot",
        }
    }

    pub fn parse(name: &str) -> Option<Self> {
        [Role::Trace, Role::Static, Role::Snapshot]
            .into_iter()
            .find(|role| role.name() == name)
    }

    /// Level-0 kinds of an opening.
    pub fn kinds0(self) -> Kinds {
        match self {
            Role::Static => Kinds::Static0,
            Role::Trace | Role::Snapshot => Kinds::JohnsonExact,
        }
    }

    /// Later levels reset to a new rate once (static and snapshot openings).
    pub fn reset(self) -> bool {
        self != Role::Trace
    }
}

/// Which opening a row is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowId {
    Trace {
        t: u32,
        set: ParameterSet,
    },
    Static {
        b_s: u32,
    },
    Snapshot {
        s: u32,
    },
    /// Speculative BitZ closing prices without a runtime parameter-set identity.
    AuxiliaryPricing {
        t: u32,
        rate: u32,
    },
    /// A planner-only private (zero-knowledge) trace candidate at logical size `t` on
    /// `2^sheets` committed sheets with `carry` fields after the trace at level 0, the carry
    /// of `mode` and, when `keccak`, of a configuration with Xkeccak, on the first trace set's
    /// rate and shrink `(1, 2)`. It names no verifier set.
    Private {
        t: u32,
        carry: u64,
        mode: CarryMode,
        sheets: u32,
        keccak: bool,
    },
}

impl RowId {
    pub fn role(self) -> Role {
        match self {
            RowId::Trace { .. } | RowId::AuxiliaryPricing { .. } | RowId::Private { .. } => {
                Role::Trace
            }
            RowId::Static { .. } => Role::Static,
            RowId::Snapshot { .. } => Role::Snapshot,
        }
    }

    /// The manifest section that records this row. A trace-role row of an auxiliary set
    /// goes to `auxiliary`, so `traces` holds only the sets a trace commitment may name.
    pub fn section(self) -> &'static str {
        match self {
            RowId::Trace { set, .. } if set.role() == SetRole::Auxiliary => "auxiliary",
            RowId::Trace { .. } => "traces",
            RowId::AuxiliaryPricing { .. } => "auxiliary_pricing",
            RowId::Private { .. } => "private",
            RowId::Static { .. } => "statics",
            RowId::Snapshot { .. } => "snapshots",
        }
    }

    /// `mu`, the opening's variable count. A private trace below `2^16` cycles is
    /// zero-extended to `2^16` (the version-1 trace cutoff `t_enc = max(log T, 16)`).
    pub(crate) fn mu(self) -> u32 {
        match self {
            RowId::Trace { t, .. } | RowId::AuxiliaryPricing { t, .. } => t + 1,
            RowId::Private { t, sheets, .. } => private_trace_mu(t + sheets),
            RowId::Static { b_s } => b_s + 1,
            RowId::Snapshot { s } => s + 1,
        }
    }
}

impl Display for RowId {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            RowId::Trace { t, set } => write!(f, "trace t={t} {}", set.name()),
            RowId::AuxiliaryPricing { t, rate } => write!(f, "auxiliary price t={t} r{rate}-s1"),
            RowId::Private {
                t,
                carry,
                mode,
                sheets,
                keccak,
            } => {
                write!(f, "private {} trace t={t} carry={carry}", mode.name())?;
                if *sheets > 0 {
                    write!(f, " sheets=2^{sheets}")?;
                }
                match keccak {
                    false => Ok(()),
                    true => write!(f, " keccak"),
                }
            }
            RowId::Static { b_s } => write!(f, "static b_s={b_s}"),
            RowId::Snapshot { s } => write!(f, "snapshot s={s}"),
        }
    }
}

/// A schedule row with its rebuilt level bodies.
#[derive(Clone, Debug)]
pub struct Row {
    pub(crate) id: RowId,
    pub(crate) levels: Vec<Arc<Body>>,
    pub(crate) closing_g: Vec<u32>,
    pub(crate) bytes: Bytes,
    pub(crate) seconds: Seconds,
    /// Modelled prover picoseconds of the opening and the trace commit samples, `None` on a
    /// private row, whose lanes the model does not price.
    pub(crate) ps: Option<u128>,
    pub(crate) commit_sample_bytes: u64,
}

impl Row {
    pub(crate) fn mu(&self) -> u32 {
        self.id.mu()
    }

    pub(crate) fn role(&self) -> Role {
        self.id.role()
    }
}
