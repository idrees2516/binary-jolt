//! The explicit candidate lists of the generators. A generation sees only the sets of its
//! list, so a set registered later cannot change a table generated from an older list.

use binary_jolt_verifier::whir::params::{ParameterSet, SetRole};
use thiserror::Error;

/// The clear parameter sets, in id order: trace sets 1 to 6 and auxiliary sets 7 to 10.
pub const LEGACY_IDS: [u8; 10] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
/// The zero-knowledge trace set of single proofs (S7, Identifiers and ownership): one
/// native private source on the first trace set's rate and shrink `(1, 2)`. The verifier's
/// clear registry does not hold it.
pub const ZK_TRACE_SET: u8 = 128;

#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum CandidatesError {
    #[error("parameter set {0} is not registered")]
    Unregistered(u8),
    #[error("parameter set {0} does not follow a smaller id")]
    Order(u8),
}

/// The parameter sets one generation may use: clear sets in strictly ascending id order,
/// or the zero-knowledge trace set alone, never both. Generation, selection,
/// certification and rendering read the same list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidates {
    sets: Vec<ParameterSet>,
    zk: Option<u8>,
}

impl Candidates {
    pub fn new(ids: &[u8]) -> Result<Self, CandidatesError> {
        let mut sets: Vec<ParameterSet> = Vec::with_capacity(ids.len());
        for &id in ids {
            let set = ParameterSet::new(id).map_err(|_| CandidatesError::Unregistered(id))?;
            if sets.last().is_some_and(|last| last.id() >= id) {
                return Err(CandidatesError::Order(id));
            }
            sets.push(set);
        }
        Ok(Self { sets, zk: None })
    }

    /// The zero-knowledge list: [`ZK_TRACE_SET`] and no clear set.
    pub fn zk() -> Self {
        Self {
            sets: Vec::new(),
            zk: Some(ZK_TRACE_SET),
        }
    }

    /// The zero-knowledge trace set of this list.
    pub fn zk_set(&self) -> Option<u8> {
        self.zk
    }

    /// The clear generators' list, [`LEGACY_IDS`].
    #[expect(clippy::expect_used, reason = "the verifier registers every legacy id")]
    pub fn legacy() -> Self {
        Self::new(&LEGACY_IDS).expect("legacy sets are registered in id order")
    }

    /// Every candidate, trace and auxiliary.
    pub fn sets(&self) -> &[ParameterSet] {
        &self.sets
    }

    /// The [`SetRole::Trace`] candidates: the configured sets, sources and join tails of the
    /// committed selection.
    pub fn trace(&self) -> Vec<ParameterSet> {
        self.sets
            .iter()
            .copied()
            .filter(|set| set.role() == SetRole::Trace)
            .collect()
    }
}
