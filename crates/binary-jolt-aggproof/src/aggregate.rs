//! The aggregate protocol: the stacked kestrel commitment, the twist walk,
//! and the two verification modes.
//!
//! **Prove**: pack all members into the stacked flat-lattice witness and
//! commit — the transparent, O(1)-memory kestrel pass whose digest is the
//! statement's binding — then run the BinaryTwist walk over the members'
//! claims with the lane challenger, all `m` evaluation claims moving to
//! the walk's common bound point and folding into a single leftover
//! opening.
//!
//! **Verify**: rebuild the challenger from the statement (digest as the
//! session id, then the member binding), rebalance the twist walk, and —
//! per mode — close the binding:
//!
//! - [`Mode::Revealed`]: the proof carries the member tables; the verifier
//!   re-derives the stacked commitment from the reveal and requires the
//!   statement's digest (an MSIS collision otherwise), and requires every
//!   claimed value to be its revealed table's true evaluation. Complete
//!   and sound today.
//! - [`Mode::Succinct`]: the proof is the walk alone; the returned
//!   [`TwistClaims`] — one evaluation of the challenge-weighted member
//!   combination at the bound point — is the caller's to authenticate
//!   against the stacked commitment, the deferral contract this fork's
//!   reduction lanes carry. The closing piece is the kestrel
//!   folding/quotient sumcheck, this lane's priced roadmap item.

use binary_jolt_kestrel::{AjtaiPublic, Commitment};
use binary_jolt_twist::twist::{
    evaluate_table, prove_twist, verify_twist, TwistClaims, TwistProof,
};
use binary_jolt_twist::F128;

use crate::challenger::LaneChallenger;
use crate::packing::stacked_witness;
use crate::statement::{AggParams, AggregateStatement, StatementShapeError};

/// The verification mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The complete mode: the proof carries the member tables and the
    /// verifier closes the binding itself.
    Revealed,
    /// The reduction mode: the walk alone, the leftover returned for the
    /// caller's authentication.
    Succinct,
}

/// One aggregate proof: the twist walk, plus the member tables in the
/// revealed mode.
#[derive(Clone, Debug, PartialEq)]
pub struct AggregateProof {
    /// The batched walk: round messages, the member claims at the bound
    /// point, the fold weights and the folded value.
    pub twist: TwistProof,
    /// The member tables, revealed mode only.
    pub reveal: Option<Vec<Vec<F128>>>,
}

/// The prover's outcome: the proof and the stacked commitment it hangs
/// from (the root and digest are public material — the statement carries
/// the digest).
#[derive(Clone, Debug)]
pub struct ProveOutcome {
    /// The aggregate proof.
    pub proof: AggregateProof,
    /// The stacked commitment: the root and the digest.
    pub commitment: Commitment,
    /// The statement the proof answers: parameters, digest, member
    /// claims.
    pub statement: AggregateStatement,
}

/// A prover-side rejection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ProveError {
    /// The inputs' shapes do not form one batchable statement.
    #[error("the inputs' shapes do not form one batchable statement")]
    Shape,
    /// The twist walk rejected the claims — a claimed value is not its
    /// table's true evaluation.
    #[error("the twist walk rejected the claims")]
    Twist,
    /// The scheduler oracle rejected a push — a bookkeeping failure the
    /// streaming aggregator's static source cannot cause.
    #[error("the scheduler oracle rejected the push")]
    Scheduler,
}

impl From<StatementShapeError> for ProveError {
    fn from(_: StatementShapeError) -> Self {
        Self::Shape
    }
}

/// A verifier-side rejection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum VerifyError {
    /// The statement or proof's shape does not match.
    #[error("the statement or proof's shape does not match")]
    Shape,
    /// The twist walk's balance or claims failed.
    #[error("the twist walk rejected the proof")]
    Twist,
    /// The revealed tables do not re-derive the statement's commitment.
    #[error("the reveal does not match the statement's commitment")]
    CommitmentMismatch,
    /// A revealed table does not evaluate to its claimed value.
    #[error("a revealed table does not evaluate to its claim")]
    RevealMismatch,
}

impl From<StatementShapeError> for VerifyError {
    fn from(_: StatementShapeError) -> Self {
        Self::Shape
    }
}

/// Proves one aggregate over `tables`, `points` and `values` under
/// `params`, in the requested mode.
///
/// # Errors
/// Returns [`ProveError::Shape`] when the inputs do not form one
/// batchable statement, and [`ProveError::Twist`] when a claimed value is
/// not its table's true evaluation — in which case no proof exists.
pub fn prove(
    mode: Mode,
    tables: &[&[F128]],
    points: &[&[F128]],
    values: &[F128],
    params: &AggParams,
) -> Result<ProveOutcome, ProveError> {
    let members = tables.len();
    if points.len() != members || values.len() != members {
        return Err(ProveError::Shape);
    }
    if tables
        .iter()
        .any(|table| table.len() != 1_usize << params.cells_log)
    {
        return Err(ProveError::Shape);
    }
    let members_claims: Vec<_> = points
        .iter()
        .zip(values)
        .map(|(point, value)| crate::statement::MemberClaim {
            point: point.to_vec(),
            value: *value,
        })
        .collect();
    let statement = AggregateStatement {
        params: params.clone(),
        digest: [0; 32],
        members: members_claims,
    };
    statement.check_shape()?;

    // The commitment layer: the stacked kestrel pass, digest-bound.
    let (ajtai_params, columns) = stacked_witness(
        params.kappa,
        params.cells_log,
        members,
        params.seed,
        tables,
    );
    let public = AjtaiPublic::new(&ajtai_params);
    let commitment = public.commit_from_source(&columns, rayon::current_num_threads());

    let mut bound = statement;
    bound.digest = commitment.digest;
    let mut challenger = LaneChallenger::new(&commitment.digest);
    bound.bind_members(&mut challenger);
    let twist = prove_twist(&mut challenger, tables, points, values).map_err(|_| ProveError::Twist)?;

    let reveal = match mode {
        Mode::Revealed => Some(tables.iter().map(|table| table.to_vec()).collect()),
        Mode::Succinct => None,
    };
    Ok(ProveOutcome {
        proof: AggregateProof { twist, reveal },
        commitment,
        statement: bound,
    })
}

/// Verifies one aggregate proof against its statement, returning the
/// leftover the caller authenticates in the succinct mode.
///
/// # Errors
/// Returns [`VerifyError`] for a malformed shape, a failed twist balance,
/// a reveal that does not re-derive the statement's commitment, or a
/// revealed table that does not evaluate to its claim.
pub fn verify(
    statement: &AggregateStatement,
    proof: &AggregateProof,
) -> Result<TwistClaims, VerifyError> {
    statement.check_shape()?;
    let members = statement.members.len();
    if proof.twist.member_claims.len() != members
        || proof.twist.fold_weights.len() != members
        || proof.twist.round_messages.len() != statement.params.cells_log
    {
        return Err(VerifyError::Shape);
    }
    if let Some(reveal) = &proof.reveal {
        if reveal.len() != members
            || reveal
                .iter()
                .any(|table| table.len() != 1_usize << statement.params.cells_log)
        {
            return Err(VerifyError::Shape);
        }
    }

    let points: Vec<&[F128]> = statement
        .members
        .iter()
        .map(|member| member.point.as_slice())
        .collect();
    let values: Vec<F128> = statement.members.iter().map(|m| m.value).collect();

    let mut challenger = LaneChallenger::new(&statement.digest);
    statement.bind_members(&mut challenger);
    let claims = verify_twist(&mut challenger, &points, &values, &proof.twist)
        .map_err(|_| VerifyError::Twist)?;

    if let Some(reveal) = &proof.reveal {
        // The complete mode: the reveal must re-derive the statement's
        // commitment — the same packing, the same transparent pass — and
        // every claimed value must be its table's true evaluation.
        let tables: Vec<&[F128]> = reveal.iter().map(Vec::as_slice).collect();
        let (ajtai_params, columns) = stacked_witness(
            statement.params.kappa,
            statement.params.cells_log,
            members,
            statement.params.seed,
            &tables,
        );
        let public = AjtaiPublic::new(&ajtai_params);
        let commitment = public.commit_from_source(&columns, rayon::current_num_threads());
        if commitment.digest != statement.digest {
            return Err(VerifyError::CommitmentMismatch);
        }
        for ((table, member), point) in reveal.iter().zip(&statement.members).zip(&points) {
            if evaluate_table(table, point) != Some(member.value) {
                return Err(VerifyError::RevealMismatch);
            }
        }
    }
    Ok(claims)
}
