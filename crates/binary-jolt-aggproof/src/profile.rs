//! The member model and the reducer seam: the shape every lane's reduction
//! has, so any lane can feed the aggregate.
//!
//! A lane — a Keccak-f[1600] permutation's GKR reduction, a BLS12-381
//! signature check, a zkVM chunk's final openings — leaves two kinds of
//! claims over multilinear tables of `2^k` cells:
//!
//! - **vanishing residuals**: tables the lane's constraints force to zero
//!   cell-by-cell (the zero-check's `a·b ⊕ c`), which the shout proves in
//!   one walk;
//! - **evaluation claims**: a table's value at a public point, the
//!   openings the lane's own reduction leaves, which the twist gathers
//!   into one walk.
//!
//! The [`Profile`] names that shape — the common cube, how many residuals
//! and evaluations one member carries — and a [`Member`] is one unit of
//! work in it. A lane plugs in by implementing [`StatementReducer`] for its
//! witness type; [`SyntheticReducer`] is the reference implementation the
//! tests and the benchmark ride.

use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

use crate::packing::MIN_CELLS_LOG;

/// One evaluation claim: the table evaluates to `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationClaim {
    /// The claimed table, `2^cells_log` cells.
    pub table: Vec<F128>,
    /// The evaluation point, one coordinate per cube dimension.
    pub point: Vec<F128>,
    /// The claimed evaluation.
    pub value: F128,
}

/// One member's reduction: the residuals its constraints leave — every
/// cell must vanish — and the evaluation claims its openings leave.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    /// The residual tables, each of `2^cells_log` cells, all vanishing.
    pub residuals: Vec<Vec<F128>>,
    /// The evaluation claims.
    pub evaluations: Vec<EvaluationClaim>,
}

impl Member {
    /// The member's tables in binding order: the residuals, then the
    /// evaluation tables — the order the stacked commitment and the
    /// reveal both read.
    #[must_use]
    pub fn tables(&self) -> Vec<&[F128]> {
        let mut tables: Vec<&[F128]> = self.residuals.iter().map(Vec::as_slice).collect();
        tables.extend(self.evaluations.iter().map(|claim| claim.table.as_slice()));
        tables
    }

    /// Checks the member against `profile`: the residual and evaluation
    /// counts, every table's cube, every point's dimensions.
    ///
    /// # Errors
    /// Returns [`ProfileError::Member`] on any mismatch.
    pub fn check_shape(&self, profile: &Profile) -> Result<(), ProfileError> {
        let cells = 1_usize << profile.cells_log;
        if self.residuals.len() != profile.residuals_per_member
            || self.evaluations.len() != profile.evaluations_per_member
            || self
                .residuals
                .iter()
                .any(|residual| residual.len() != cells)
            || self
                .evaluations
                .iter()
                .any(|claim| claim.table.len() != cells || claim.point.len() != profile.cells_log)
        {
            return Err(ProfileError::Member);
        }
        Ok(())
    }
}

/// The reduction shape every member of a batch shares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The common cube: every table holds `2^cells_log` cells.
    pub cells_log: usize,
    /// The residual tables one member carries.
    pub residuals_per_member: usize,
    /// The evaluation claims one member carries.
    pub evaluations_per_member: usize,
}

impl Profile {
    /// Checks the profile: a cube at least one ring element wide, batchable
    /// power-of-two counts, and at least one claim to prove.
    ///
    /// # Errors
    /// Returns [`ProfileError::Cells`] or [`ProfileError::Counts`].
    pub fn check_shape(&self) -> Result<(), ProfileError> {
        if self.cells_log < MIN_CELLS_LOG {
            return Err(ProfileError::Cells);
        }
        if !((self.residuals_per_member == 0 || self.residuals_per_member.is_power_of_two())
            && (self.evaluations_per_member == 0 || self.evaluations_per_member.is_power_of_two())
            && self.residuals_per_member + self.evaluations_per_member > 0)
        {
            return Err(ProfileError::Counts);
        }
        Ok(())
    }

    /// The residual tables a batch of `members` carries.
    #[must_use]
    pub const fn residuals_total(&self, members: usize) -> usize {
        members * self.residuals_per_member
    }

    /// The evaluation claims a batch of `members` carries.
    #[must_use]
    pub const fn evaluations_total(&self, members: usize) -> usize {
        members * self.evaluations_per_member
    }
}

/// A profile or member shape the lane rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ProfileError {
    /// The cube is smaller than one ring element.
    #[error("the cube is smaller than one ring element")]
    Cells,
    /// The residual or evaluation counts are not batchable powers of two,
    /// or the profile carries no claim.
    #[error("the claim counts are not batchable powers of two")]
    Counts,
    /// A member does not match its profile.
    #[error("a member does not match its profile")]
    Member,
}

/// The seam a lane plugs into: reduce a lane witness to a [`Member`] of
/// the lane's [`Profile`].
///
/// The reducer is host-side prover material — it sees the witness, the
/// proof never does. The aggregate validates what it returns: a residual
/// that does not vanish or a value that is not its table's evaluation
/// fails the prove, never the verify.
pub trait StatementReducer {
    /// The lane's witness type.
    type Witness;

    /// The reduction shape every member of the lane carries.
    fn profile(&self) -> Profile;

    /// Reduces one witness to its member.
    ///
    /// # Errors
    /// Returns [`ProfileError`] when the witness does not carry the
    /// profile's shape.
    fn reduce(&self, witness: &Self::Witness) -> Result<Member, ProfileError>;
}

/// A deterministic splitmix64 stream — the reference randomness of the
/// tests and the benchmark, with no dependency on a randomness crate. Not
/// cryptographically uniform; never a protocol input.
#[derive(Clone, Debug)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    /// The stream of `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    /// The next word.
    #[must_use]
    pub fn next_word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// The next field element.
    #[must_use]
    pub fn field(&mut self) -> F128 {
        F128::from_raw(u128::from(self.next_word()) | (u128::from(self.next_word()) << 64))
    }

    /// A table of `cells` field elements.
    #[must_use]
    pub fn table(&mut self, cells: usize) -> Vec<F128> {
        (0..cells).map(|_| self.field()).collect()
    }
}

/// The reference reducer: deterministic members of a profile, for the
/// tests and the benchmark.
///
/// Its residuals are derived, not written zero: `u ⊙ v + w` with
/// `w = u ⊙ v`, the zero-check's own shape, so a corrupted factor
/// surfaces as a non-vanishing residual. Its evaluation claims are true
/// evaluations of their tables.
#[derive(Clone, Debug)]
pub struct SyntheticReducer {
    profile: Profile,
    seed: u64,
}

impl SyntheticReducer {
    /// The reducer of `profile` under `seed`.
    #[must_use]
    pub const fn new(profile: Profile, seed: u64) -> Self {
        Self { profile, seed }
    }
}

impl StatementReducer for SyntheticReducer {
    type Witness = usize;

    fn profile(&self) -> Profile {
        self.profile
    }

    fn reduce(&self, witness: &usize) -> Result<Member, ProfileError> {
        self.profile.check_shape()?;
        let cells = 1_usize << self.profile.cells_log;
        let mut stream = SplitMix64::new(self.seed ^ ((*witness as u64) << 32));
        let mut residuals = Vec::with_capacity(self.profile.residuals_per_member);
        for _ in 0..self.profile.residuals_per_member {
            let u = stream.table(cells);
            let v = stream.table(cells);
            residuals.push(
                u.iter()
                    .zip(&v)
                    .map(|(u_i, v_i)| *u_i * *v_i + *u_i * *v_i)
                    .collect(),
            );
        }
        let mut evaluations = Vec::with_capacity(self.profile.evaluations_per_member);
        for _ in 0..self.profile.evaluations_per_member {
            let table = stream.table(cells);
            let point: Vec<F128> = (0..self.profile.cells_log)
                .map(|_| stream.field())
                .collect();
            let value = evaluate_table(&table, &point).ok_or(ProfileError::Member)?;
            evaluations.push(EvaluationClaim {
                table,
                point,
                value,
            });
        }
        Ok(Member {
            residuals,
            evaluations,
        })
    }
}
