//! One Omelette hash-chain segment as an aggregate member.
//!
//! The relation is the chain the Omelette lane's own tagged compression
//! `H_t` ([`binary_jolt_omelette::hash::compress`]) defines: the claimed
//! links must satisfy `link_{i+1} = H_t(tag_i, link_i, block_i)` for the
//! claimed blocks, with the tag the lane's own slot-tree level selects. A
//! lie in any link or block leaves a non-vanishing cell in the relation
//! table.
//!
//! The profile is fixed: the 64-cell cube (one chain link per cell), one
//! residual table (the link relation), two evaluation claims (the claimed
//! links and the claimed blocks as tables).

use binary_jolt_omelette::field::F128 as OmeletteF128;
use binary_jolt_omelette::hash::{compress, Tag};
use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

use crate::profile::{
    EvaluationClaim, Member, Profile, ProfileError, SplitMix64, StatementReducer,
};

/// The chain length the reducer's fixed profile pins: 64 links, 63 blocks.
pub const CHAIN_LINKS: usize = 64;

/// One Omelette hash-chain's claimed material: 64 links and the 63 blocks
/// that carry them forward, all in the Omelette field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OmeletteChainWitness {
    /// The claimed links `link_0..link_63`, `link_0` the chain's head.
    pub links: Vec<OmeletteF128>,
    /// The claimed blocks `block_0..block_62`.
    pub blocks: Vec<OmeletteF128>,
}

/// The Omelette chain reducer: one real hash-chain segment per member.
///
/// The relation is recomputed with the Omelette lane's own tagged
/// compression; the claimed links and blocks ride the statement through
/// the evaluation tables.
#[derive(Clone, Debug)]
pub struct OmeletteChainReducer {
    profile: Profile,
    seed: u64,
}

impl OmeletteChainReducer {
    /// The reducer's fixed profile: the 64-cell cube, one residual table
    /// (the link relation), two evaluation claims (links and blocks).
    pub const PROFILE: Profile = Profile {
        cells_log: 6,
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

impl StatementReducer for OmeletteChainReducer {
    type Witness = OmeletteChainWitness;

    fn profile(&self) -> Profile {
        self.profile
    }

    fn reduce(&self, witness: &OmeletteChainWitness) -> Result<Member, ProfileError> {
        self.profile.check_shape()?;
        if witness.links.len() != CHAIN_LINKS || witness.blocks.len() != CHAIN_LINKS - 1 {
            return Err(ProfileError::Member);
        }
        let cells = 1_usize << self.profile.cells_log;

        // Residual — the link relation under the lane's own tagged
        // compression: one transition per cell for the first 63 cells,
        // zero-padded. The tag is the slot-tree level the link's depth
        // selects, the lane's own tagging discipline.
        let mut residual: Vec<F128> = vec![F128::from_raw(0); cells];
        for index in 0..CHAIN_LINKS - 1 {
            let tag = Tag::SlotNode((index % 8) as u8);
            let next = compress(&tag, witness.links[index], witness.blocks[index]);
            residual[index] = F128::from_raw(next.0 ^ witness.links[index + 1].0);
        }

        // The evaluation points' deterministic stream.
        let mut points = SplitMix64::new(self.seed);
        let link_point = (0..self.profile.cells_log)
            .map(|_| points.field())
            .collect::<Vec<_>>();
        let block_point = (0..self.profile.cells_log)
            .map(|_| points.field())
            .collect::<Vec<_>>();

        // Claim 1 — the claimed links as a table.
        let link_table = witness
            .links
            .iter()
            .map(|link| F128::from_raw(link.0))
            .collect::<Vec<_>>();
        let link_value = evaluate_table(&link_table, &link_point).ok_or(ProfileError::Member)?;

        // Claim 2 — the claimed blocks as a table, zero-padded to the cube.
        let mut block_table = witness
            .blocks
            .iter()
            .map(|block| F128::from_raw(block.0))
            .collect::<Vec<_>>();
        block_table.resize(cells, F128::from_raw(0));
        let block_value = evaluate_table(&block_table, &block_point).ok_or(ProfileError::Member)?;

        Ok(Member {
            residuals: vec![residual],
            evaluations: vec![
                EvaluationClaim {
                    table: link_table,
                    point: link_point,
                    value: link_value,
                },
                EvaluationClaim {
                    table: block_table,
                    point: block_point,
                    value: block_value,
                },
            ],
        })
    }
}
