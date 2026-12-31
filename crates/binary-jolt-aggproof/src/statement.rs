//! The aggregate statement and its canonical transcript binding.
//!
//! The statement is everything the verifier holds before the proof: the
//! lane parameters, the stacked commitment's 32-byte digest, and the
//! members' claims — one evaluation point and one claimed value per
//! member. The binding order both sides absorb is canonical: the digest
//! rides as the challenger's session id (absorbed by the duplex's init,
//! before the domain label), then every member's point coordinates and
//! value, member-major. The twist's own head (its domain, the member and
//! cell counts) follows inside the walk.

use binary_jolt_twist::twist::Challenger;
use binary_jolt_twist::F128;
use binary_jolt_twist::MAX_LOG_MEMBERS;

use crate::packing::MIN_CELLS_LOG;

/// The label of the member-binding absorb, after the domain label.
pub const MEMBERS_LABEL: &[u8] = b"binary-jolt-aggproof/members/v1";

/// One member's claim: the table committed under the statement's digest
/// evaluates to `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberClaim {
    /// The claim's evaluation point, one coordinate per cube dimension.
    pub point: Vec<F128>,
    /// The claimed evaluation.
    pub value: F128,
}

/// The lane parameters the stacked commitment commits under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggParams {
    /// The flat commitment's module rank `κ`.
    pub kappa: usize,
    /// The members' common cube: every table holds `2^cells_log` cells.
    pub cells_log: usize,
    /// The flat matrices' 32-byte expansion seed — public, transparent.
    pub seed: [u8; 32],
}

/// The aggregate statement: the lane parameters, the stacked commitment's
/// digest, and the members' claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateStatement {
    /// The lane parameters.
    pub params: AggParams,
    /// The stacked kestrel commitment's digest — the transcript's session
    /// id.
    pub digest: [u8; 32],
    /// The members' claims, in binding order.
    pub members: Vec<MemberClaim>,
}

impl AggregateStatement {
    /// Absorbs the member binding into `challenger`: the label, then every
    /// member's point coordinates and value, member-major. Both the prover
    /// and the verifier call this between the challenger's construction
    /// and the twist walk — the canonical order the challenges below are a
    /// function of.
    pub fn bind_members<T: Challenger>(&self, challenger: &mut T) {
        challenger.observe_bytes(MEMBERS_LABEL);
        for member in &self.members {
            for coordinate in &member.point {
                challenger.observe(coordinate);
            }
            challenger.observe(&member.value);
        }
    }

    /// Checks the statement's shape: a power-of-two member count the twist
    /// admits, a cube at least one ring element wide, every point matching
    /// the cube.
    ///
    /// # Errors
    /// Returns [`StatementShapeError`] naming the violated dimension.
    pub fn check_shape(&self) -> Result<(), StatementShapeError> {
        let members = self.members.len();
        if members == 0 || !members.is_power_of_two() || members > 1 << MAX_LOG_MEMBERS {
            return Err(StatementShapeError::Members);
        }
        if self.params.cells_log < MIN_CELLS_LOG {
            return Err(StatementShapeError::Cells);
        }
        if self
            .members
            .iter()
            .any(|member| member.point.len() != self.params.cells_log)
        {
            return Err(StatementShapeError::Points);
        }
        Ok(())
    }
}

/// A statement dimension the shape check rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum StatementShapeError {
    /// The member count is zero, not a power of two, or past the twist's
    /// batching ceiling.
    #[error("the member count is not a batchable power of two")]
    Members,
    /// The cube is smaller than one ring element.
    #[error("the cube is smaller than one ring element")]
    Cells,
    /// A member's point does not match the cube.
    #[error("a member's point does not match the cube")]
    Points,
}
