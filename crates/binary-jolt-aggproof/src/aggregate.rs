//! The aggregate protocol: the stacked kestrel commitment, the shout and
//! the twist walks over one transcript, and the two verification modes.
//!
//! **Prove**: stack every member's tables — the residuals, then the
//! evaluation tables, member-major — into the flat-lattice witness and
//! commit; the digest is the statement's binding. One lane challenger then
//! drives both walks in order: the shout over all `m·r` residual tables
//! (one degree-2 sum-check proving every residual vanishes) and the twist
//! over all `m·e` evaluation claims (one degree-2 sum-check moving every
//! claim to a common bound point and folding them into one leftover).
//!
//! **Verify**: rebuild the challenger from the statement and rebalance both
//! walks, then per mode:
//!
//! - [`Mode::Revealed`]: the proof carries the members; the verifier
//!   re-derives the stacked commitment and requires the statement's digest
//!   (an MSIS collision otherwise), requires every residual to vanish and
//!   every claimed value to be its table's true evaluation. Complete and
//!   sound today.
//! - [`Mode::Succinct`]: the proof is the two walks; the returned
//!   [`Leftover`] — the placed residuals' and the challenge-weighted
//!   combination's evaluations at their bound points — is the caller's to
//!   authenticate against the stacked commitment, the deferral contract
//!   this fork's reduction lanes carry. The closing piece is the kestrel
//!   folding/quotient sumcheck, the lane's priced roadmap item.

use binary_jolt_kestrel::{AjtaiPublic, Commitment};
use binary_jolt_twist::shout::{eq_table, prove_shout, verify_shout, ShoutClaims, ShoutProof};
use binary_jolt_twist::twist::{
    evaluate_table, prove_twist, verify_twist, TwistClaims, TwistProof,
};
use binary_jolt_twist::{F128, MAX_LOG_MEMBERS};

use crate::challenger::{LaneChallenger, Transcript};
use crate::packing::stacked_witness;
use crate::profile::{Member, Profile, ProfileError};
use crate::statement::{
    AggParams, AggregateStatement, EvaluationPublic, MemberPublic, StatementShapeError,
};
use crate::whir::{self, BindingError, LeftoverWeights, ReduceProof, TableWeight, WhirBinding};
use binary_jolt_twist::twist::Challenger as _;

/// The verification mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The complete mode: the proof carries the members and the verifier
    /// closes the binding itself.
    Revealed,
    /// The reduction mode: the walks alone, the leftovers returned for the
    /// caller's authentication.
    Succinct,
    /// The complete succinct mode: the witness bound with the fork's WHIR
    /// bits commitment, the leftovers closed through one bit-column
    /// opening.
    Whir,
}

/// The leftovers the succinct mode returns: one evaluation per walk, the
/// caller's to authenticate against the stacked commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leftover {
    /// The placed residuals' evaluation at the shout's bound point.
    pub shout: Option<ShoutClaims>,
    /// The challenge-weighted member combination's evaluation at the
    /// twist's bound point.
    pub twist: Option<TwistClaims>,
}

/// One aggregate proof: the shout and the twist walks, plus the members in
/// the revealed mode or the WHIR closing in the bound mode.
#[derive(Clone, Debug, PartialEq)]
pub struct AggregateProof {
    /// The sponge every challenge below was drawn from.
    pub transcript: Transcript,
    /// The batched vanishing walk, when the profile carries residuals.
    pub shout: Option<ShoutProof>,
    /// The batched evaluation walk, when the profile carries evaluation
    /// claims — the deferred succinct and the revealed modes.
    pub twist: Option<TwistProof>,
    /// The reducing sum-check — the WHIR mode.
    pub reduce: Option<ReduceProof>,
    /// The bits commitment and its opening — the WHIR mode.
    pub whir: Option<WhirBinding>,
    /// The members, revealed mode only.
    pub reveal: Option<Vec<Member>>,
}

/// The prover's outcome: the proof, the stacked commitment, and the
/// statement it answers.
#[derive(Clone, Debug)]
pub struct ProveOutcome {
    /// The aggregate proof.
    pub proof: AggregateProof,
    /// The stacked kestrel commitment — the deferred and revealed modes;
    /// the WHIR mode's binding rides its proof.
    pub commitment: Option<Commitment>,
    /// The statement the proof answers.
    pub statement: AggregateStatement,
}

/// A prover-side rejection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ProveError {
    /// The inputs' shapes do not form one batchable statement.
    #[error("the inputs' shapes do not form one batchable statement")]
    Shape,
    /// A residual does not vanish — no proof exists.
    #[error("a residual does not vanish")]
    Shout,
    /// An evaluation claim is not its table's true evaluation — no proof
    /// exists.
    #[error("an evaluation claim is not its table's true evaluation")]
    Twist,
    /// The scheduler oracle rejected a push — a bookkeeping failure the
    /// streaming aggregator's static source cannot cause.
    #[error("the scheduler oracle rejected the push")]
    Scheduler,
    /// The bits commitment or its opening rejected the witness.
    #[error("the bits binding rejected the witness")]
    Whir,
}

impl From<BindingError> for ProveError {
    fn from(_: BindingError) -> Self {
        Self::Whir
    }
}

impl From<StatementShapeError> for ProveError {
    fn from(_: StatementShapeError) -> Self {
        Self::Shape
    }
}

impl From<ProfileError> for ProveError {
    fn from(_: ProfileError) -> Self {
        Self::Shape
    }
}

/// A verifier-side rejection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum VerifyError {
    /// The statement or proof's shape does not match.
    #[error("the statement or proof's shape does not match")]
    Shape,
    /// The shout walk's balance failed.
    #[error("the shout walk rejected the proof")]
    Shout,
    /// The twist walk's balance or claims failed.
    #[error("the twist walk rejected the proof")]
    Twist,
    /// The revealed members do not re-derive the statement's commitment.
    #[error("the reveal does not match the statement's commitment")]
    CommitmentMismatch,
    /// A revealed residual does not vanish, or a revealed table does not
    /// evaluate to its claim.
    #[error("a revealed member does not satisfy its claims")]
    RevealMismatch,
    /// The reducing sum-check or the bits opening rejected the proof.
    #[error("the bits binding rejected the proof")]
    Whir,
    /// The bit-column claim does not close the leftovers.
    #[error("the bit-column claim does not close the leftovers")]
    LeftoverMismatch,
}

impl From<BindingError> for VerifyError {
    fn from(_: BindingError) -> Self {
        Self::Whir
    }
}

impl From<StatementShapeError> for VerifyError {
    fn from(_: StatementShapeError) -> Self {
        Self::Shape
    }
}

impl From<ProfileError> for VerifyError {
    fn from(_: ProfileError) -> Self {
        Self::Shape
    }
}

/// The public statement of a batch: the members' evaluation points and
/// values, member-major.
#[must_use]
pub fn public_of(members: &[Member]) -> Vec<MemberPublic> {
    members
        .iter()
        .map(|member| MemberPublic {
            evaluations: member
                .evaluations
                .iter()
                .map(|claim| EvaluationPublic {
                    point: claim.point.clone(),
                    value: claim.value,
                })
                .collect(),
        })
        .collect()
}

/// Every member's tables in binding order: residuals, then evaluation
/// tables, member-major.
#[must_use]
pub fn all_tables(members: &[Member]) -> Vec<&[F128]> {
    members.iter().flat_map(Member::tables).collect()
}

/// The commitment layer alone: the stacked kestrel pass over every
/// member's tables. Public for the stage-timed benchmarks.
#[must_use]
pub fn stack_and_commit(params: &AggParams, members: &[Member]) -> Commitment {
    let tables = all_tables(members);
    let (ajtai_params, columns) = stacked_witness(params.kappa, params.seed, &tables);
    let public = AjtaiPublic::new(&ajtai_params);
    public.commit_from_source(&columns, rayon::current_num_threads())
}

/// Proves one aggregate over `members` of `profile` under `params`, in the
/// requested mode.
///
/// # Errors
/// Returns [`ProveError::Shape`] when the inputs do not form one batchable
/// statement, [`ProveError::Shout`] when a residual does not vanish, and
/// [`ProveError::Twist`] when an evaluation claim is not its table's true
/// evaluation — in which case no proof exists.
pub fn prove(
    mode: Mode,
    profile: &Profile,
    members: &[Member],
    params: &AggParams,
) -> Result<ProveOutcome, ProveError> {
    prove_with(mode, profile, members, params, Transcript::Duplex)
}

/// [`prove`] under `transcript`; the proof records which sponge it used.
///
/// # Errors
/// As [`prove`].
pub fn prove_with(
    mode: Mode,
    profile: &Profile,
    members: &[Member],
    params: &AggParams,
    transcript: Transcript,
) -> Result<ProveOutcome, ProveError> {
    if mode == Mode::Whir {
        return prove_whir(profile, members, params, transcript);
    }
    let count = members.len();
    if count == 0 || !count.is_power_of_two() || count > 1 << MAX_LOG_MEMBERS {
        return Err(ProveError::Shape);
    }
    profile.check_shape()?;
    for member in members {
        member.check_shape(profile)?;
    }

    let commitment = stack_and_commit(params, members);
    let statement = AggregateStatement {
        params: params.clone(),
        profile: *profile,
        digest: commitment.digest,
        members: public_of(members),
    };

    let mut challenger = LaneChallenger::with(transcript, &commitment.digest);
    statement.bind(&mut challenger);

    let shout = if profile.residuals_per_member > 0 {
        let residuals: Vec<&[F128]> = members
            .iter()
            .flat_map(|member| member.residuals.iter().map(Vec::as_slice))
            .collect();
        Some(prove_shout(&mut challenger, &residuals).map_err(|_| ProveError::Shout)?)
    } else {
        None
    };

    let twist = if profile.evaluations_per_member > 0 {
        let claims: Vec<&crate::profile::EvaluationClaim> = members
            .iter()
            .flat_map(|member| member.evaluations.iter())
            .collect();
        let tables: Vec<&[F128]> = claims.iter().map(|claim| claim.table.as_slice()).collect();
        let points: Vec<&[F128]> = claims.iter().map(|claim| claim.point.as_slice()).collect();
        let values: Vec<F128> = claims.iter().map(|claim| claim.value).collect();
        Some(
            prove_twist(&mut challenger, &tables, &points, &values)
                .map_err(|_| ProveError::Twist)?,
        )
    } else {
        None
    };

    let reveal = match mode {
        Mode::Revealed => Some(members.to_vec()),
        Mode::Succinct | Mode::Whir => None,
    };
    Ok(ProveOutcome {
        proof: AggregateProof {
            transcript,
            shout,
            twist,
            reduce: None,
            whir: None,
            reveal,
        },
        commitment: Some(commitment),
        statement,
    })
}

/// The WHIR mode's prover: the stacked witness committed as bits, the
/// walks, the reducing sum-check and the bit-column opening.
fn prove_whir(
    profile: &Profile,
    members: &[Member],
    params: &AggParams,
    transcript: Transcript,
) -> Result<ProveOutcome, ProveError> {
    let count = members.len();
    let mut cells = whir::stacked_cells(profile, members);
    let rows = whir::cell_rows(&cells);
    let geometry = whir::geometry(profile, count);
    let (commitment, state, whir_transcript) = whir::commit_rows(geometry, &rows)?;

    let statement = AggregateStatement {
        params: params.clone(),
        profile: *profile,
        digest: commitment.root,
        members: public_of(members),
    };
    let mut challenger = LaneChallenger::with(transcript, &commitment.root);
    statement.bind(&mut challenger);

    // The batch's two properties as one functional of the committed witness.
    let selector_log = whir::selector_log(profile, count);
    let sigma = whir::draw_point(&mut challenger, selector_log);
    let tau = whir::draw_point(&mut challenger, profile.cells_log);
    let gamma = challenger.challenge();
    let beta = challenger.challenge();
    let weights = leftover_weights(
        profile,
        count,
        &sigma,
        &tau,
        gamma,
        beta,
        &statement.evaluation_claims(),
    );

    let (reduce, point) = whir::prove_reduce(&mut challenger, &mut cells, profile, &weights);
    let columns = whir::column_values(
        &rows,
        profile,
        &point[..profile.cells_log],
        &point[profile.cells_log..],
    );
    let opening = whir::open_columns(whir_transcript, state, geometry, &point[1..], &columns)?;

    Ok(ProveOutcome {
        proof: AggregateProof {
            transcript,
            shout: None,
            twist: None,
            reduce: Some(reduce),
            whir: Some(WhirBinding {
                commitment,
                columns,
                proof: opening,
            }),
            reveal: None,
        },
        commitment: None,
        statement,
    })
}

/// The batch's two properties as one functional of the stacked witness: the
/// residual tables vanish — the selector equality σ over their index, the
/// cell equality τ over every cell — and the evaluation claims hold, the
/// powers of β over the claims each at its own point; γ keeps the two
/// apart. The functional's public value is the claims' part alone.
fn leftover_weights(
    profile: &Profile,
    members: usize,
    sigma: &[F128],
    tau: &[F128],
    gamma: F128,
    beta: F128,
    claims: &[&EvaluationPublic],
) -> LeftoverWeights {
    let residuals = members * profile.residuals_per_member;
    let mut tables: Vec<TableWeight> = Vec::with_capacity(whir::padded_tables(profile, members));
    if residuals > 0 {
        tables.extend(eq_table(sigma).into_iter().map(|scalar| TableWeight {
            scalar,
            point: tau.to_vec(),
        }));
    }
    let (mut power, mut value) = (F128::from_raw(1), F128::from_raw(0));
    for claim in claims {
        tables.push(TableWeight {
            scalar: gamma * power,
            point: claim.point.clone(),
        });
        value += power * claim.value;
        power *= beta;
    }
    tables.resize_with(whir::padded_tables(profile, members), || TableWeight {
        scalar: F128::from_raw(0),
        point: tau.to_vec(),
    });
    LeftoverWeights {
        tables,
        initial: gamma * value,
    }
}

/// Verifies one aggregate proof against its statement, returning the
/// leftovers the caller authenticates in the succinct mode.
///
/// # Errors
/// Returns [`VerifyError`] for a malformed shape, a failed walk, a reveal
/// that does not re-derive the statement's commitment, or a revealed
/// member that does not satisfy its claims.
pub fn verify(
    statement: &AggregateStatement,
    proof: &AggregateProof,
) -> Result<Leftover, VerifyError> {
    statement.check_shape()?;
    if proof.whir.is_some() {
        return verify_whir(statement, proof);
    }
    let members = statement.members.len();
    let profile = statement.profile;
    if profile.residuals_per_member > 0 {
        let shout_rounds = profile.residuals_total(members).ilog2() as usize + profile.cells_log;
        match &proof.shout {
            Some(shout) if shout.messages.len() == shout_rounds => {}
            _ => return Err(VerifyError::Shape),
        }
    } else if proof.shout.is_some() {
        return Err(VerifyError::Shape);
    }
    let evaluations = profile.evaluations_total(members);
    if proof.reduce.is_some() {
        return Err(VerifyError::Shape);
    }
    if profile.evaluations_per_member > 0 {
        match &proof.twist {
            Some(twist)
                if twist.member_claims.len() == evaluations
                    && twist.fold_weights.len() == evaluations
                    && twist.round_messages.len() == profile.cells_log => {}
            _ => return Err(VerifyError::Shape),
        }
    } else if proof.twist.is_some() {
        return Err(VerifyError::Shape);
    }

    let mut challenger = LaneChallenger::with(proof.transcript, &statement.digest);
    statement.bind(&mut challenger);

    let shout = if profile.residuals_per_member > 0 {
        let proof_shout = proof.shout.as_ref().ok_or(VerifyError::Shape)?;
        Some(
            verify_shout(
                &mut challenger,
                profile.residuals_total(members),
                1_usize << profile.cells_log,
                proof_shout,
            )
            .map_err(|_| VerifyError::Shout)?,
        )
    } else {
        None
    };

    let twist = if profile.evaluations_per_member > 0 {
        let claims = statement.evaluation_claims();
        let points = claims
            .iter()
            .map(|claim| claim.point.as_slice())
            .collect::<Vec<&[F128]>>();
        let values: Vec<F128> = claims.iter().map(|claim| claim.value).collect();
        let proof_twist = proof.twist.as_ref().ok_or(VerifyError::Shape)?;
        Some(
            verify_twist(&mut challenger, &points, &values, proof_twist)
                .map_err(|_| VerifyError::Twist)?,
        )
    } else {
        None
    };

    if let Some(reveal) = &proof.reveal {
        // The complete mode: the reveal must carry the statement's shape,
        // satisfy its claims, and re-derive the statement's commitment.
        if reveal.len() != members {
            return Err(VerifyError::Shape);
        }
        for member in reveal {
            member.check_shape(&profile)?;
            if member
                .residuals
                .iter()
                .any(|residual| residual.iter().any(|cell| *cell != F128::from_raw(0)))
            {
                return Err(VerifyError::RevealMismatch);
            }
            for claim in &member.evaluations {
                if evaluate_table(&claim.table, &claim.point) != Some(claim.value) {
                    return Err(VerifyError::RevealMismatch);
                }
            }
        }
        let commitment = stack_and_commit(&statement.params, reveal);
        if commitment.digest != statement.digest {
            return Err(VerifyError::CommitmentMismatch);
        }
    }
    Ok(Leftover { shout, twist })
}

/// The WHIR mode's verifier: the binding's shape, the batch challenges, the
/// reducing sum-check, the bits binding and the closing claim.
fn verify_whir(
    statement: &AggregateStatement,
    proof: &AggregateProof,
) -> Result<Leftover, VerifyError> {
    let members = statement.members.len();
    let profile = statement.profile;
    let binding = proof.whir.as_ref().ok_or(VerifyError::Shape)?;
    let reduce_rounds = profile.cells_log + whir::padded_tables(&profile, members).ilog2() as usize;
    // The complete mode carries the binding and the reducing sum-check alone.
    let stray = proof.shout.is_some()
        || proof.twist.is_some()
        || proof.reveal.is_some()
        || proof
            .reduce
            .as_ref()
            .is_none_or(|reduce| reduce.rounds.len() != reduce_rounds)
        || binding.columns.len() != 256;
    if stray {
        return Err(VerifyError::Shape);
    }
    if binding.commitment.root != statement.digest {
        return Err(VerifyError::CommitmentMismatch);
    }

    let mut challenger = LaneChallenger::with(proof.transcript, &statement.digest);
    statement.bind(&mut challenger);
    let sigma = whir::draw_point(&mut challenger, whir::selector_log(&profile, members));
    let tau = whir::draw_point(&mut challenger, profile.cells_log);
    let gamma = challenger.challenge();
    let beta = challenger.challenge();
    let weights = leftover_weights(
        &profile,
        members,
        &sigma,
        &tau,
        gamma,
        beta,
        &statement.evaluation_claims(),
    );

    let (point, running, at_point) = whir::verify_reduce(
        &mut challenger,
        &profile,
        members,
        &weights,
        proof.reduce.as_ref().ok_or(VerifyError::Shape)?,
    )?;
    whir::verify_binding(
        whir::geometry(&profile, members),
        &binding.commitment,
        &point[1..],
        binding,
    )?;
    let parity = point.first().copied().ok_or(VerifyError::Shape)?;
    if whir::column_claim(&binding.columns, parity) * at_point != running {
        return Err(VerifyError::LeftoverMismatch);
    }
    Ok(Leftover {
        shout: None,
        twist: None,
    })
}
