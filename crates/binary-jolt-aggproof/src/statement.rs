//! The aggregate statement and its canonical transcript binding.
//!
//! The statement is everything the verifier holds before the proof: the
//! lane parameters, the reduction [`Profile`], the stacked commitment's
//! 32-byte digest, and the members' public claims — the evaluation points
//! and values. The residuals are the prover's witness: the statement says
//! only that they vanish, the shout proves it.
//!
//! The binding order both sides absorb is canonical: the digest rides as
//! the challenger's session id (absorbed by the duplex's init, before the
//! domain label), then the label, the member count and the profile's three
//! dimensions, then every member's evaluation points and values,
//! member-major. The shout's and the twist's own heads follow inside their
//! walks.

use binary_jolt_twist::twist::Challenger;
use binary_jolt_twist::F128;
use binary_jolt_twist::MAX_LOG_MEMBERS;

use crate::profile::Profile;

/// The label of the member-binding absorb, after the domain label.
pub const MEMBERS_LABEL: &[u8] = b"binary-jolt-aggproof/members/v2";

/// One member's public claims: the evaluation points and values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberPublic {
    /// The member's evaluation claims, in binding order.
    pub evaluations: Vec<EvaluationPublic>,
}

/// One evaluation claim's public part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationPublic {
    /// The evaluation point.
    pub point: Vec<F128>,
    /// The claimed evaluation.
    pub value: F128,
}

/// The lane parameters the stacked commitment commits under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggParams {
    /// The flat commitment's module rank `κ`.
    pub kappa: usize,
    /// The flat matrices' 32-byte expansion seed — public, transparent.
    pub seed: [u8; 32],
}

/// The aggregate statement: the lane parameters, the profile, the stacked
/// commitment's digest, and the members' public claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateStatement {
    /// The lane parameters.
    pub params: AggParams,
    /// The reduction shape every member shares.
    pub profile: Profile,
    /// The stacked kestrel commitment's digest — the transcript's session
    /// id.
    pub digest: [u8; 32],
    /// The members' public claims, in binding order.
    pub members: Vec<MemberPublic>,
}

impl AggregateStatement {
    /// Absorbs the statement's public part into `challenger`: the label,
    /// the member count and the profile, then every member's evaluation
    /// points and values. Both sides call this between the challenger's
    /// construction and the walks — the canonical order the challenges
    /// below are a function of.
    pub fn bind<T: Challenger>(&self, challenger: &mut T) {
        challenger.observe_bytes(MEMBERS_LABEL);
        challenger.observe(&F128::from_raw(self.members.len() as u128));
        challenger.observe(&F128::from_raw(self.profile.cells_log as u128));
        challenger.observe(&F128::from_raw(self.profile.residuals_per_member as u128));
        challenger.observe(&F128::from_raw(self.profile.evaluations_per_member as u128));
        for member in &self.members {
            for claim in &member.evaluations {
                for coordinate in &claim.point {
                    challenger.observe(coordinate);
                }
                challenger.observe(&claim.value);
            }
        }
    }

    /// The evaluation claims of the whole batch, in binding order.
    #[must_use]
    pub fn evaluation_claims(&self) -> Vec<&EvaluationPublic> {
        self.members
            .iter()
            .flat_map(|member| member.evaluations.iter())
            .collect()
    }

    /// Checks the statement's shape: a batchable power-of-two member count
    /// carrying the profile, every member's claims matching it.
    ///
    /// # Errors
    /// Returns [`StatementShapeError`] naming the violated dimension.
    pub fn check_shape(&self) -> Result<(), StatementShapeError> {
        let members = self.members.len();
        if members == 0 || !members.is_power_of_two() || members > 1 << MAX_LOG_MEMBERS {
            return Err(StatementShapeError::Members);
        }
        self.profile.check_shape()?;
        let fits = self.members.iter().all(|member| {
            member.evaluations.len() == self.profile.evaluations_per_member
                && member
                    .evaluations
                    .iter()
                    .all(|claim| claim.point.len() == self.profile.cells_log)
        });
        if !fits {
            return Err(StatementShapeError::Member);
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
    /// The profile is not batchable.
    #[error("the profile is not batchable")]
    Profile,
    /// A member's public claims do not match the profile.
    #[error("a member's claims do not match the profile")]
    Member,
}

impl From<crate::profile::ProfileError> for StatementShapeError {
    fn from(_: crate::profile::ProfileError) -> Self {
        Self::Profile
    }
}
