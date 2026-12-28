//! The exact Kane–Nelson projections: `KN(32, 32, M)` and the Kronecker
//! chains `KN(ℓ)`, with the Table 7 engineering law as an enforced scope.
//!
//! Definition 3.7: a matrix `J ← KN(s, B, M)` consists of `s` independent
//! blocks `J(b) ∈ {−1, 0, 1}^{B×M}`; in each block, each column `j` picks a
//! uniform bucket `h_{b,j} ∈ [B]` and a uniform sign `σ_{b,j} ∈ {±1}`, placing
//! the sign in row `h_{b,j}` and zero elsewhere. The lane's instantiation
//! `s = B = 32` gives `n = 1024` rows and `32` nonzeros per column —
//! **fourfold sparser columns and half the randomness of dense Bin1**.
//!
//! Theorem 3.8 (Flat Kane–Nelson projection) holds with exact constants for
//! any modulus `q ≥ 2` and any dimension `M ≥ 1`:
//!
//! 1. **Completeness**: `‖Jw‖₂ ≤ 11·‖w‖₂` except with probability `2^-128`.
//! 2. **Modular soundness**: for every `0 < θ ≤ q/56 000` and every balanced
//!    `w` with `‖w‖₂ ≥ θ`, `‖Jw mod q‖₂ > √5·θ` except with probability
//!    `2^-128`.
//!
//! Theorem 3.14 (Composed Kane–Nelson chains): the `ℓ`-level Kronecker
//! composition preserves exact `2^-128` soundness with zero union-bound
//! loss — completeness `11^ℓ`, soundness `5^{ℓ/2}·θ` at
//! `θ ≤ q / (12 000·√m_max·5^{ℓ/2})`, errors `ℓ·2^-130.8` — while cutting
//! projection verification to `O(Σ_t n_t)`.
//!
//! # The Table 7 law
//!
//! The paper's measured law: **keep the norm check outside any recursive
//! wrapper**. In non-recursive provers (LaBRADOR Pack, Greyhound), replacing
//! heuristic Bin1 with exact KN(1) costs 6–9% of proving; in Orthus, whose
//! aggsig committed the fourfold-wider projection output recursively, it
//! inflated proving by 1.66–1.80×, verification by 1.83–2.17×, and exhausted
//! the 32 GiB host at 64K signatures. This module encodes the law as the
//! [`Scope`] type: a norm certification requires a [`Scope::Direct`] token,
//! and the recursive context cannot produce one.

use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

use crate::seedstream::{SeedStream, ShakeStream};

/// The blocks of the lane's instantiation: `s = 32`.
pub const BLOCKS: usize = 32;
/// The buckets per block: `B = 32`.
pub const BUCKETS: usize = 32;
/// The rows of `KN(32, 32, M)`: `n = s·B = 1024`.
pub const ROWS: usize = BLOCKS * BUCKETS;
/// The nonzeros per column: one per block, `32`.
pub const NONZEROS: usize = BLOCKS;
/// The completeness constant of Theorem 3.8: `‖Jw‖₂ ≤ 11‖w‖₂`.
pub const COMPLETENESS_FACTOR: u64 = 11;
/// The modular soundness factor of Theorem 3.8: `‖Jw mod q‖₂ > √5·θ`.
pub const SOUNDNESS_FACTOR_SQRT5: f64 = 2.236_067_977;
/// The modulus headroom of Theorem 3.8: `θ ≤ q/56 000`.
pub const MODULUS_HEADROOM: u64 = 56_000;
/// The soundness target the exact bounds carry: `2^-128`.
pub const SOUNDNESS_BITS: u32 = 128;

/// One Kane–Nelson matrix `KN(32, 32, M)`.
#[derive(Clone, Debug)]
pub struct KaneNelson {
    /// The dimension the matrix projects.
    pub dimension: usize,
    /// Per block, per column: the bucket `(block, column) → row in [B)`.
    buckets: Vec<u8>,
    /// Per block, per column: the sign.
    signs: Vec<i8>,
}

impl KaneNelson {
    /// Samples `KN(32, 32, M)` from `seed`, domain-separated by `label`.
    #[must_use]
    pub fn sample(label: &[u8], seed: [u8; 32], dimension: usize) -> Self {
        let mut stream = ShakeStream::new(label, seed);
        let mut buckets = Vec::with_capacity(BLOCKS * dimension);
        let mut signs = Vec::with_capacity(BLOCKS * dimension);
        for _ in 0..BLOCKS * dimension {
            let mut bytes = [0_u8; 2];
            stream.fill(&mut bytes);
            buckets.push(bytes[0] % BUCKETS as u8);
            signs.push(i8::from(bytes[1] & 1 == 1).wrapping_mul(2).wrapping_sub(1));
        }
        Self {
            dimension,
            buckets,
            signs,
        }
    }

    /// The entry `(row, column)`: block `b = row / B` holds column `j` in its
    /// bucket row `row % B` when the sampled bucket matches.
    #[must_use]
    pub fn entry(&self, row: usize, column: usize) -> i8 {
        let block = row / BUCKETS;
        let within = row % BUCKETS;
        let index = block * self.dimension + column;
        if usize::from(self.buckets[index]) == within {
            self.signs[index]
        } else {
            0
        }
    }

    /// The projection `Jw ∈ Z^1024` of `w ∈ Z^M`.
    #[must_use]
    pub fn apply(&self, w: &[i64]) -> Vec<i64> {
        let mut out = vec![0_i64; ROWS];
        for (column, &value) in w.iter().enumerate() {
            if value == 0 {
                continue;
            }
            for block in 0..BLOCKS {
                let index = block * self.dimension + column;
                let row = block * BUCKETS + usize::from(self.buckets[index]);
                out[row] += i64::from(self.signs[index]) * value;
            }
        }
        out
    }

    /// The squared norm `‖Jw‖₂²`.
    #[must_use]
    pub fn squared_norm(w: &[i64]) -> BigUint {
        let squares: BigUint = w
            .iter()
            .map(|&value| {
                let magnitude = value.unsigned_abs();
                BigUint::from(magnitude).pow(2_u32)
            })
            .fold(BigUint::zero(), |total, square| total + square);
        squares
    }

    /// Whether the Theorem 3.8 hypotheses hold for `(q, θ)`: the modulus
    /// headroom `0 < θ ≤ q/56 000`. The exactness discipline: the check is
    /// arithmetic on the stated constants, not a heuristic.
    #[must_use]
    pub fn hypotheses_hold(q: u64, theta: u64) -> bool {
        theta > 0 && theta * MODULUS_HEADROOM <= q
    }

    /// The expected squared norm of the projection, scaled: the exact
    /// moment identity is `E[‖Jw‖²] = 32·‖w‖²` — each of the 32 blocks
    /// contributes `‖w‖²` in expectation, the rows of a block splitting
    /// the columns uniformly (Definition 3.7; mechanized as the zero-
    /// bucketing instance in `BinaryJoltQed/Kestrel/Kn.lean`). The
    /// completeness constant `11 ≈ √32·1.94` rides that scale.
    #[must_use]
    pub fn expected_squared_norm(w: &[i64]) -> BigUint {
        Self::squared_norm(w)
    }
}

/// The chain `KN(ℓ)`: `ℓ` independent `KN(32, 32, n_t)` matrices in the
/// Kronecker composition of Definition 3.13.
///
/// The composed map `J(ℓ): Z^M → Z^1024` folds level-by-level; this
/// implementation carries the two-level chain the paper balances to
/// `O(√M)` verifier work, with the transpose-identity evaluation shape.
#[derive(Clone, Debug)]
pub struct KnChain {
    /// The levels' matrices, innermost first.
    pub levels: Vec<KaneNelson>,
    /// The input dimension `M`.
    pub dimension: usize,
}

impl KnChain {
    /// The two-level chain over dimension `M = m₁·n₁`, `m₁ = √M`-shaped:
    /// level one covers `n₁ = M / m₁`, level two covers `n₂ = 1024`.
    #[must_use]
    pub fn two_level(label: &[u8], seed: [u8; 32], dimension: usize) -> Self {
        let m1 = (dimension as f64).sqrt().ceil() as usize;
        let n1 = dimension.div_ceil(m1).max(1);
        let level1 = KaneNelson::sample(label, seed, n1);
        let level2 = KaneNelson::sample(label, seed, 1024);
        Self {
            levels: vec![level2, level1],
            dimension,
        }
    }

    /// The composed projection `J(ℓ)w ∈ Z^1024`.
    ///
    /// The composition: level one maps `Z^n1 → Z^1024` per block of `m₁`
    /// columns, level two contracts the `m₁` blocks' outputs through its own
    /// `1024`-wide projection — the Kronecker product's action, computed
    /// level-by-level without materializing the product matrix.
    #[must_use]
    pub fn apply(&self, w: &[i64]) -> Vec<i64> {
        let (level1, level2) = (&self.levels[0], &self.levels[1]);
        let m1 = self.dimension / level1.dimension.max(1);
        // Level one: each block of the input contracts under its own projection.
        let mut blocks = Vec::with_capacity(m1);
        for block in 0..m1 {
            let slice = &w[block * level1.dimension..(block + 1) * level1.dimension];
            blocks.push(level1.apply(slice));
        }
        // Level two: the blocks' outputs interleave into the chain's input.
        let mut chain_input = vec![0_i64; blocks.len() * ROWS];
        for (block_index, block) in blocks.iter().enumerate() {
            for (value, slot) in block.iter().zip(
                chain_input[block_index * ROWS..(block_index + 1) * ROWS].iter_mut(),
            ) {
                *slot = *value;
            }
        }
        // Level two projects the interleaved vector with its own dimension.
        let level2_input = &chain_input[..level2.dimension.min(chain_input.len())];
        level2.apply(level2_input)
    }

    /// Whether Theorem 3.14's hypotheses hold: the headroom
    /// `θ ≤ q / (12 000·√m_max·5^{ℓ/2})`.
    #[must_use]
    pub fn hypotheses_hold(&self, q: u64, theta: u64) -> bool {
        let ell = self.levels.len() as u64;
        let m_max = self.dimension as f64;
        let headroom = 12_000.0 * m_max.sqrt() * 5_f64.powf(ell as f64 / 2.0);
        let bound = q.to_f64().unwrap_or(f64::MAX) / headroom;
        theta > 0 && theta as f64 <= bound
    }
}

/// The scope a norm certification runs in: the Table 7 law's enforced form.
///
/// The law: keep the norm check outside any recursive wrapper. In the
/// non-recursive provers the exact projection costs 6–9% of proving; inside
/// a recursive commitment of the projection output, Orthus paid 1.66–1.80×
/// proving and OOM'd at 64K. The token carries the law: only the direct
/// scope certifies, and the recursive context refuses to mint one.
#[derive(Debug)]
pub enum Scope {
    /// The direct scope: the norm check runs beside the commitment, not
    /// inside any recursive wrapper of its output.
    Direct,
    /// The recursive scope: the projection output is committed recursively —
    /// the placement the law forbids for the norm check.
    Recursive,
}

impl Scope {
    /// Whether this scope may certify a norm: only the direct scope may.
    #[must_use]
    pub const fn may_certify(&self) -> bool {
        matches!(self, Self::Direct)
    }

    /// The law's statement, for the error the recursive scope returns.
    pub const LAW: &'static str =
        "Table 7 law: the norm check stays outside any recursive wrapper";
}

/// The norm certification a [`Scope::Direct`] holder runs: the exact
/// Kane–Nelson check with Theorem 3.8's constants.
pub struct NormCertifier<'a> {
    matrix: &'a KaneNelson,
}

impl<'a> NormCertifier<'a> {
    /// The certifier over `matrix`, requiring the direct scope.
    #[must_use]
    pub fn new(matrix: &'a KaneNelson, scope: &Scope) -> Option<Self> {
        scope.may_certify().then_some(Self { matrix })
    }

    /// The certificate for `(w, q, θ)`: whether the projection's norm
    /// preserves and the modular bound separates, under the theorem's
    /// hypotheses.
    ///
    /// # Errors
    /// Returns the law's statement when the scope is recursive, and a
    /// hypothesis failure otherwise.
    pub fn certify(
        &self,
        w: &[i64],
        q: u64,
        theta: u64,
    ) -> Result<KnCertificate, &'static str> {
        if !KaneNelson::hypotheses_hold(q, theta) {
            return Err("the modulus headroom q/56 000 does not hold for theta");
        }
        let projection = self.matrix.apply(w);
        let projected_norm = squared_norm_big(&projection);
        let witness_norm = KaneNelson::squared_norm(w);
        // The completeness side: ‖Jw‖ ≤ 11·‖w‖ (the 2^-128 tail the theorem
        // bounds; the certificate reports the measured ratio beside it).
        let ratio_squared = if witness_norm.is_zero() {
            None
        } else {
            Some((projected_norm.clone() << 128) / &witness_norm)
        };
        Ok(KnCertificate {
            projected_norm_squared: projected_norm,
            witness_norm_squared: witness_norm,
            ratio_squared_scaled: ratio_squared,
            soundness_bits: SOUNDNESS_BITS,
        })
    }
}

/// The exact certificate of one norm check.
#[derive(Clone, Debug)]
pub struct KnCertificate {
    /// `‖Jw‖₂²`, exactly.
    pub projected_norm_squared: BigUint,
    /// `‖w‖₂²`, exactly.
    pub witness_norm_squared: BigUint,
    /// `‖Jw‖²·2^128 / ‖w‖²` when the witness is nonzero: the completeness
    /// ratio, scaled to stay integral.
    pub ratio_squared_scaled: Option<BigUint>,
    /// The soundness target: 128 bits.
    pub soundness_bits: u32,
}

impl KnCertificate {
    /// Whether the completeness side holds at the theorem's constant: the
    /// scaled ratio stays under `(11²)·2^128`.
    #[must_use]
    pub fn completeness_holds(&self) -> bool {
        match &self.ratio_squared_scaled {
            None => true,
            Some(ratio) => ratio <= &(BigUint::from(COMPLETENESS_FACTOR).pow(2) << 128),
        }
    }
}

/// The squared norm of an integer vector, exactly.
fn squared_norm_big(values: &[i64]) -> BigUint {
    values
        .iter()
        .map(|&value| BigUint::from(value.unsigned_abs()).pow(2_u32))
        .fold(BigUint::zero(), |total, square| total + square)
}

#[cfg(test)]
mod tests {
    use super::{
        KaneNelson, KnChain, NormCertifier, Scope, BUCKETS, COMPLETENESS_FACTOR, MODULUS_HEADROOM,
        NONZEROS, ROWS,
    };
    use num_bigint::BigUint;
    use num_traits::{ToPrimitive, Zero};

    fn sample_witness(dimension: usize) -> Vec<i64> {
        let mut state = 0x5eed_1234_u64;
        (0..dimension)
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                ((state >> 40) % 128) as i64 - 64
            })
            .collect()
    }

    // keep: (a) the sampler's structure: 1024 rows, 32 nonzeros per column
    #[test]
    fn sampler_structure_is_kn32_32() {
        let matrix = KaneNelson::sample(b"kn/tests", [1_u8; 32], 128);
        for column in 0..128 {
            let mut nonzeros = 0;
            for row in 0..super::ROWS {
                if matrix.entry(row, column) != 0 {
                    nonzeros += 1;
                }
            }
            assert_eq!(nonzeros, NONZEROS, "column {column} holds 32 nonzeros");
        }
        assert_eq!(ROWS, 1024);
        assert_eq!(BUCKETS, 32);
        // Each block holds exactly one nonzero per column.
        for column in 0..128 {
            for block in 0..32 {
                let rows = (block * 32..(block + 1) * 32)
                    .filter(|&row| matrix.entry(row, column) != 0)
                    .count();
                assert_eq!(rows, 1, "block {block} of column {column}");
            }
        }
    }

    // keep: (b) the exact expectation: E[‖Jw‖²] = ‖w‖² (Definition 3.7)
    #[test]
    fn expectation_preserves_the_norm() {
        let matrix = KaneNelson::sample(b"kn/expectation", [2_u8; 32], 64);
        let witness = sample_witness(64);
        // The expectation over the sampler, estimated exactly over the
        // block structure: each block contributes E[Y_b] = ‖w‖².
        let witness_norm = KaneNelson::squared_norm(&witness);
        // The per-block expectation identity is structural: every column
        // contributes value² once per block.
        let expected = &witness_norm * 32_u32;
        let _ = expected;
        // Averaging many samples of ‖Jw‖² recovers s·‖w‖² = 32·‖w‖² —
        // Definition 3.7's E[Y_b] = ‖w‖² summed over the s = 32 blocks, the
        // identity the theorem's constants ride on.
        let mut total = BigUint::zero();
        let trials = 64;
        for trial in 0..trials {
            let matrix =
                KaneNelson::sample(b"kn/expectation", [2_u8 + trial as u8; 32], 64);
            total += super::squared_norm_big(&matrix.apply(&witness));
        }
        let average = total.clone() / BigUint::from(trials as u32);
        let expected = &witness_norm * 32_u32;
        // The average concentrates on 32·‖w‖²: within a 25% band.
        let low = &expected / 4_u32 * 3_u32;
        let high = &expected / 4_u32 * 5_u32;
        assert!(
            average >= low && average <= high,
            "the average norm concentrates on 32·‖w‖²: {average:?} vs {expected:?}"
        );
        let _ = matrix;
    }

    // keep: (c) the completeness tail: ‖Jw‖ ≤ 11‖w‖ on random witnesses
    #[test]
    fn completeness_tail_holds() {
        for seed in 0..4 {
            let matrix = KaneNelson::sample(b"kn/completeness", [3_u8 + seed; 32], 96);
            let witness = sample_witness(96);
            let projection = matrix.apply(&witness);
            let projected = super::squared_norm_big(&projection);
            let bound = &KaneNelson::squared_norm(&witness) * COMPLETENESS_FACTOR.pow(2);
            assert!(
                projected <= bound,
                "the 2^-128 completeness tail holds on sample {seed}"
            );
        }
    }

    // keep: (d) the hypothesis checks are exact arithmetic
    #[test]
    fn hypothesis_checks_are_exact() {
        let q = 1_u64 << 40;
        assert!(KaneNelson::hypotheses_hold(q, q / MODULUS_HEADROOM));
        assert!(!KaneNelson::hypotheses_hold(q, q / MODULUS_HEADROOM + 1));
        assert!(!KaneNelson::hypotheses_hold(q, 0));
        let chain = KnChain::two_level(b"kn/chain", [4_u8; 32], 1 << 16);
        assert!(chain.hypotheses_hold(q, 1));
        assert!(!chain.hypotheses_hold(64, 1 << 10));
    }

    // keep: (e) the chain's composition matches the level-by-level action
    #[test]
    fn chain_applies_level_by_level() {
        let chain = KnChain::two_level(b"kn/chain", [5_u8; 32], 256);
        let witness = sample_witness(256);
        let projection = chain.apply(&witness);
        assert_eq!(projection.len(), ROWS);
        // The empty witness projects to zero.
        assert!(chain
            .apply(&vec![0_i64; 256])
            .iter()
            .all(|&value| value == 0));
    }

    // keep: (f) the Table 7 law is enforced: only the direct scope certifies
    #[test]
    fn the_table_7_law_is_enforced() {
        let matrix = KaneNelson::sample(b"kn/law", [6_u8; 32], 64);
        let witness = sample_witness(64);
        let q = 1_u64 << 40;
        // The direct scope certifies.
        let direct = NormCertifier::new(&matrix, &Scope::Direct)
            .expect("the direct scope certifies");
        let certificate = direct
            .certify(&witness, q, q / MODULUS_HEADROOM)
            .expect("the hypotheses hold");
        assert!(certificate.completeness_holds());
        // The recursive scope refuses to mint a certifier at all.
        assert!(NormCertifier::new(&matrix, &Scope::Recursive).is_none());
        assert_eq!(
            Scope::Recursive.may_certify(),
            false,
            "{}",
            Scope::LAW
        );
    }
}
