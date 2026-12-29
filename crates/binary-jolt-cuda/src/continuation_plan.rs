//! Plan the device arena shared by the cuts of one continuation execution.

pub(crate) mod bridge;
#[cfg(test)]
mod queries;
mod release_stream;
#[cfg(all(test, feature = "cuda"))]
pub(crate) use release_stream::CompiledCut;
#[cfg(test)]
pub(crate) use release_stream::{working_envelope_bytes, working_growth_cap_bytes, CutPlanCache};
pub use release_stream::{ReleaseOracles, ReleaseStream, WorkingCut};

use std::error::Error;

use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_verifier::{
    commitment::{BitsGeometry, StaticGeometry},
    hash_suite::HashSuite,
    statement::FamilyDescriptor,
    whir::params::{ParameterSet, TraceOpening},
};

pub const SNAPSHOT_SLOTS: usize = 3;

/// One cut's admitted retained rows and optional outgoing snapshot exponent.
pub struct AdvisedCut {
    families: FamilyDescriptor,
    snapshot: Option<u8>,
}

impl AdvisedCut {
    pub fn new(families: &FamilyDescriptor, snapshot: Option<u8>) -> Result<Self, Box<dyn Error>> {
        Ok(Self {
            families: families.clone(),
            snapshot,
        })
    }

    pub fn log_rows(&self) -> usize {
        self.families.placement().log_rows()
    }

    pub fn record_domain(&self) -> Option<u32> {
        self.families
            .integer_placement()
            .and_then(|placement| placement.log_records())
    }
}

fn trace_commits(
    cuts: &[AdvisedCut],
    statics: StaticGeometry,
    parameters: ParameterSet,
    suite: HashSuite,
) -> Result<Vec<CheckedCommitShape>, Box<dyn Error>> {
    let opening = TraceOpening::Committed { statics };
    cuts.iter()
        .map(|cut| {
            Ok(CheckedCommitShape::trace(
                BitsGeometry {
                    log_rows: cut.log_rows(),
                },
                parameters,
                opening,
            )?
            .with_hash_suite(suite))
        })
        .collect::<Result<Vec<_>, Box<dyn Error>>>()
}
