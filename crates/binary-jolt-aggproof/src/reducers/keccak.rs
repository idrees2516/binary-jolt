//! One Keccak-f[1600] permutation as an aggregate member.
//!
//! The relation is the permutation itself, recomputed with the
//! `binary-jolt-keccak-f` primitive the whole fork rides
//! ([`binary_jolt_keccak_f::permute_one`]): the claimed output lanes
//! against the reference permutation of the claimed input lanes. A lie in
//! any lane — input or output — leaves a non-vanishing cell.
//!
//! The profile is fixed: the 32-cell cube (25 lanes, one word per cell,
//! zero-padded), one residual table (the permutation relation), two
//! evaluation claims (the claimed output and input lanes as tables).

use binary_jolt_keccak_f::permute_one;
use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

use crate::profile::{
    EvaluationClaim, Member, Profile, ProfileError, SplitMix64, StatementReducer,
};

/// One Keccak-f[1600] permutation's claimed material: the input lanes and
/// the claimed output lanes, one `u64` word each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakPermutationWitness {
    /// The claimed input lanes, `A[x, y]` in the lane order the
    /// permutation crate uses.
    pub pre: [u64; 25],
    /// The claimed output lanes.
    pub post: [u64; 25],
}

/// The Keccak-f permutation reducer: one real permutation per member.
///
/// The relation is recomputed from the fork's own Keccak-f primitive; the
/// claimed lanes ride the statement through the evaluation tables.
#[derive(Clone, Debug)]
pub struct KeccakPermutationReducer {
    profile: Profile,
    seed: u64,
}

impl KeccakPermutationReducer {
    /// The reducer's fixed profile: the 32-cell cube, one residual table
    /// (the permutation relation), two evaluation claims (output and input
    /// lanes).
    pub const PROFILE: Profile = Profile {
        cells_log: 5,
        residuals_per_member: 1,
        evaluations_per_member: 2,
    };

    /// The reducer under `seed`, the evaluation points' deterministic
    /// stream.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            profile: Self::PROFILE,
            seed,
        }
    }
}

impl StatementReducer for KeccakPermutationReducer {
    type Witness = KeccakPermutationWitness;

    fn profile(&self) -> Profile {
        self.profile
    }

    fn reduce(&self, witness: &KeccakPermutationWitness) -> Result<Member, ProfileError> {
        self.profile.check_shape()?;
        let cells = 1_usize << self.profile.cells_log;

        // The reference permutation of the claimed input.
        let mut reference = witness.pre;
        permute_one(&mut reference);

        // Residual — the permutation relation, one lane per cell for the
        // first 25 cells, zero-padded to the cube.
        let mut residual: Vec<F128> = vec![F128::from_raw(0); cells];
        for (index, claimed) in witness.post.iter().enumerate() {
            residual[index] = F128::from_raw(u128::from(claimed ^ reference[index]));
        }

        // The evaluation points' deterministic stream.
        let mut points = SplitMix64::new(self.seed);
        let post_point = (0..self.profile.cells_log)
            .map(|_| points.field())
            .collect::<Vec<_>>();
        let pre_point = (0..self.profile.cells_log)
            .map(|_| points.field())
            .collect::<Vec<_>>();

        // Claim 1 — the claimed output lanes as a table.
        let post_table = witness
            .post
            .iter()
            .map(|lane| F128::from_raw(u128::from(*lane)))
            .collect::<Vec<_>>();
        let post_table = {
            let mut table = post_table;
            table.resize(cells, F128::from_raw(0));
            table
        };
        let post_value = evaluate_table(&post_table, &post_point).ok_or(ProfileError::Member)?;

        // Claim 2 — the claimed input lanes as a table.
        let mut pre_table = witness
            .pre
            .iter()
            .map(|lane| F128::from_raw(u128::from(*lane)))
            .collect::<Vec<_>>();
        pre_table.resize(cells, F128::from_raw(0));
        let pre_value = evaluate_table(&pre_table, &pre_point).ok_or(ProfileError::Member)?;

        Ok(Member {
            residuals: vec![residual],
            evaluations: vec![
                EvaluationClaim {
                    table: post_table,
                    point: post_point,
                    value: post_value,
                },
                EvaluationClaim {
                    table: pre_table,
                    point: pre_point,
                    value: pre_value,
                },
            ],
        })
    }
}
