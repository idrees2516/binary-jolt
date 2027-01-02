//! One SHA-256 compression as an aggregate member.
//!
//! The lane's real relation set, recomputed over the caller's claimed
//! words with the `binary-jolt-sha256-gkr` netlist crate's own reference
//! compression ([`binary_jolt_sha256_gkr::sha256::compress`]):
//!
//! - **the schedule induction** — rounds `0..16` anchor the claimed
//!   schedule to the block, rounds `16..64` carry the FIPS 180-4
//!   recursion `W_i = σ1(W_{i−2}) + W_{i−7} + σ0(W_{i−15}) + W_{i−16}`
//!   (mod 2^32), the words' own modular addition, so a claimed schedule
//!   that satisfies every cell is the compression's actual one by
//!   induction, whatever the caller says;
//! - **the digest relation** — the claimed output words against the
//!   reference compression of the claimed chaining value and block.
//!
//! The member's two evaluation claims carry the claimed schedule and the
//! claimed input words as tables, so the statement binds what the walks
//! then prove. The profile is fixed: a 64-cell cube (one cell per round),
//! two residual tables, two evaluation claims.

use binary_jolt_sha256_gkr::sha256::compress;
use binary_jolt_twist::twist::evaluate_table;
use binary_jolt_twist::F128;

use crate::profile::{
    EvaluationClaim, Member, Profile, ProfileError, SplitMix64, StatementReducer,
};

/// The schedule's small-sigma on a word: `rotr7 ⊕ rotr18 ⊕ shr3`.
fn sigma0(word: u32) -> u32 {
    word.rotate_right(7) ^ word.rotate_right(18) ^ (word >> 3)
}

/// The schedule's big-sigma on a word: `rotr17 ⊕ rotr19 ⊕ shr10`.
fn sigma1(word: u32) -> u32 {
    word.rotate_right(17) ^ word.rotate_right(19) ^ (word >> 10)
}

/// One SHA-256 compression's claimed material: the input, the caller's
/// claimed schedule, and the claimed output words.
///
/// An honest caller states the words the reference compression actually
/// produces; the reducer never takes the claim on faith — every relation
/// is recomputed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sha256Witness {
    /// The input chaining value.
    pub cv: [u32; 8],
    /// The message block, big-endian words.
    pub block: [u32; 16],
    /// The claimed message schedule `W_0..W_63`.
    pub claimed_w: [u32; 64],
    /// The claimed output words `H'_0..H'_7`.
    pub claimed_out: [u32; 8],
}

/// The SHA-256 compression reducer: one real compression per member.
///
/// The witness is the caller's claimed material; the relations are the
/// lane's, recomputed from the netlist crate's reference. A lie in any
/// claimed word surfaces as a non-vanishing residual cell and the
/// aggregate's prove fails on it.
#[derive(Clone, Debug)]
pub struct Sha256CompressionReducer {
    profile: Profile,
    seed: u64,
}

impl Sha256CompressionReducer {
    /// The reducer's fixed profile: the 64-cell cube, two residual tables
    /// (the schedule induction and the digest relation), two evaluation
    /// claims (the claimed schedule and the claimed input words).
    pub const PROFILE: Profile = Profile {
        cells_log: 6,
        residuals_per_member: 2,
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

impl StatementReducer for Sha256CompressionReducer {
    type Witness = Sha256Witness;

    fn profile(&self) -> Profile {
        self.profile
    }

    fn reduce(&self, witness: &Sha256Witness) -> Result<Member, ProfileError> {
        self.profile.check_shape()?;
        let cells = 1_usize << self.profile.cells_log;

        // Residual A — the schedule induction, one round per cell.
        let mut schedule: Vec<F128> = Vec::with_capacity(cells);
        for (round, claimed) in witness.claimed_w.iter().enumerate() {
            let residual = if round < 16 {
                witness.block[round] ^ claimed
            } else {
                // The FIPS 180-4 schedule words combine by modular
                // addition — the sums the netlist's carry relations check —
                // with all four addends: σ1 of two back, the seventh back,
                // σ0 of fifteen back, and the sixteenth.
                let recurrence = sigma1(witness.claimed_w[round - 2])
                    .wrapping_add(witness.claimed_w[round - 7])
                    .wrapping_add(sigma0(witness.claimed_w[round - 15]))
                    .wrapping_add(witness.claimed_w[round - 16]);
                *claimed ^ recurrence
            };
            schedule.push(F128::from_raw(u128::from(residual)));
        }

        // Residual B — the digest relation against the reference
        // compression, one output word per cell for the first eight cells.
        let reference = compress(&witness.cv, &witness.block);
        let mut digest: Vec<F128> = vec![F128::from_raw(0); cells];
        for (index, claimed) in witness.claimed_out.iter().enumerate() {
            digest[index] = F128::from_raw(u128::from(claimed ^ reference.out[index]));
        }

        // The evaluation points' deterministic stream, one coordinate per
        // cube dimension, member-independent under the seed.
        let mut points = SplitMix64::new(self.seed);
        let point = (0..self.profile.cells_log)
            .map(|_| points.field())
            .collect::<Vec<_>>();
        let input_point = (0..self.profile.cells_log)
            .map(|_| points.field())
            .collect::<Vec<_>>();

        // Claim 1 — the claimed schedule as a table, one word per cell.
        let schedule_table = witness
            .claimed_w
            .iter()
            .map(|word| F128::from_raw(u128::from(*word)))
            .collect::<Vec<_>>();
        let schedule_value =
            evaluate_table(&schedule_table, &point).ok_or(ProfileError::Member)?;

        // Claim 2 — the claimed input words: the chaining value, the
        // block, and the claimed digest, one word per cell, zero-padded.
        let mut input_table: Vec<F128> = Vec::with_capacity(cells);
        for word in witness
            .cv
            .iter()
            .chain(witness.block.iter())
            .chain(witness.claimed_out.iter())
        {
            input_table.push(F128::from_raw(u128::from(*word)));
        }
        input_table.resize(cells, F128::from_raw(0));
        let input_value = evaluate_table(&input_table, &input_point).ok_or(ProfileError::Member)?;

        Ok(Member {
            residuals: vec![schedule, digest],
            evaluations: vec![
                EvaluationClaim {
                    table: schedule_table,
                    point,
                    value: schedule_value,
                },
                EvaluationClaim {
                    table: input_table,
                    point: input_point,
                    value: input_value,
                },
            ],
        })
    }
}
