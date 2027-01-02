//! A continuation chunk's final openings as an aggregate member.
//!
//! The chunk's reduction boundary is exactly the member model's
//! evaluation-claim half: the committed RAM-snapshot openings a chunk
//! verification leaves — a table, a public point, and a claimed value
//! each. This reducer is the adapter the recursion lane
//! (`binary-jolt-recursion`) fills: the caller extracts the chunk's
//! openings from its continuation verification (the committed snapshot's
//! revealed tables and the points the chunk's proof opens them at) and
//! hands them here; the adapter validates the shape and packages them,
//! with no residual tables of its own — the chunk's own proof carries its
//! constraints, the aggregate carries its openings.
//!
//! The profile is built from the caller's tables at construction: the
//! cube's `cells_log` and the claim count must both be batchable, and
//! the witness must match.

use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

use crate::profile::{
    EvaluationClaim, Member, Profile, ProfileError, StatementReducer,
};

/// One chunk's final openings: the opened tables, the points they open
/// at, and the claimed values.
///
/// Fill this from the recursion lane's continuation verification — the
/// committed snapshot's tables and the chunk proof's opening points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChunkOpenings {
    /// The opened tables, each `2^cells_log` cells.
    pub tables: Vec<Vec<F128>>,
    /// The opening points, one per table, one coordinate per cube
    /// dimension.
    pub points: Vec<Vec<F128>>,
    /// The claimed opening values, one per table.
    pub values: Vec<F128>,
}

/// The chunk-openings reducer: a continuation chunk's openings as a
/// member, no residual tables of its own.
///
/// The adapter re-derives every claimed value from the table it claims
/// over — an opening that is not its table's true evaluation is rejected
/// at the seam, before any proof is built.
#[derive(Clone, Debug)]
pub struct ChunkOpeningsReducer {
    profile: Profile,
}

impl ChunkOpeningsReducer {
    /// The reducer of the caller's shape: `cells_log` the cube, `claims`
    /// the opening count (a batchable power of two, at least one).
    ///
    /// # Errors
    /// Returns [`ProfileError::Cells`] or [`ProfileError::Counts`] when
    /// the shape is not batchable.
    pub fn new(cells_log: usize, claims: usize) -> Result<Self, ProfileError> {
        let profile = Profile {
            cells_log,
            residuals_per_member: 0,
            evaluations_per_member: claims,
        };
        profile.check_shape()?;
        Ok(Self { profile })
    }
}

impl StatementReducer for ChunkOpeningsReducer {
    type Witness = ChunkOpenings;

    fn profile(&self) -> Profile {
        self.profile
    }

    fn reduce(&self, witness: &ChunkOpenings) -> Result<Member, ProfileError> {
        self.profile.check_shape()?;
        let cells = 1_usize << self.profile.cells_log;
        let claims = self.profile.evaluations_per_member;
        if witness.tables.len() != claims
            || witness.points.len() != claims
            || witness.values.len() != claims
            || witness.tables.iter().any(|table| table.len() != cells)
            || witness
                .points
                .iter()
                .any(|point| point.len() != self.profile.cells_log)
        {
            return Err(ProfileError::Member);
        }
        // The seam's own honesty check: every claimed value is its table's
        // true evaluation at its point — an opening that lies never
        // reaches a proof.
        let mut evaluations = Vec::with_capacity(claims);
        for ((table, point), value) in witness
            .tables
            .iter()
            .zip(&witness.points)
            .zip(&witness.values)
        {
            if evaluate_table(table, point).as_ref() != Some(value) {
                return Err(ProfileError::Member);
            }
            evaluations.push(EvaluationClaim {
                table: table.clone(),
                point: point.clone(),
                value: *value,
            });
        }
        Ok(Member {
            residuals: Vec::new(),
            evaluations,
        })
    }
}
