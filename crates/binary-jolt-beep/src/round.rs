//! The BEEP fold round and the ladder that chains it.
//!
//! One level of the ladder holds the table `f` of `2^d` words, the weight
//! `W` of `2^d` words and the claim `v = <f, W>`. [`BeepLevel`] runs the
//! level's rounds — one round per variable, the lowest first — each round
//! the BEEP reduction of the paper's Section 4: the DEEP answers before the
//! fold challenge, the round polynomial as `[h(0), h_2]`, the fold and the
//! batching challenges from one squeeze, and the folded state. After
//! `d` rounds the table is one word; [`BeepProof`] carries the rounds'
//! records and the final word, and the caller authenticates the final word
//! against its commitment.
//!
//! The prover's pass folds the table and the weight in one sweep per round
//! and computes the round polynomial's coefficients in the same sweep, the
//! one-pass-per-round layout of the reference implementation's `rounds_fast`;
//! this crate's honest path is the reference-shaped pass, whose messages the
//! tests pin against the stated protocol.

use crate::budget::LadderBudget;
use crate::evader::{deep_answers, eq_table};
use crate::F128;
pub use binary_jolt_sha256_gkr::sumcheck::Challenger;

/// The fold answer of one DEEP point: the folded word's multilinear
/// extension at the point, `(1 + r) b_0 + r b_1 = b_0 + r (b_0 + b_1)` in
/// characteristic two.
#[must_use]
pub fn folded_answer(b0: F128, b1: F128, r: F128) -> F128 {
    b0 + r * (b0 + b1)
}

/// `h(r)` for the round polynomial `[h(0), h_2]` of a claim
/// `v = h(0) + h(1)`: in characteristic two the claim's middle coefficient
/// is `v + h_2`, so `h(r) = h(0) + r (v + h_2) + r^2 h_2`.
#[must_use]
pub fn round_value(claim: F128, msg: [F128; 2], r: F128) -> F128 {
    msg[0] + r * (claim + msg[1]) + r * r * msg[1]
}

/// One round's record: the DEEP answers and the round polynomial.
///
/// The answers are flattened `b_{1,0}, b_{1,1}, b_{2,0}, …, b_{m,1}`; the
/// round polynomial is `[h(0), h_2]`, the constant and quadratic
/// coefficients of `h(X) = <f_0 + X (f_0 + f_1), W_0 + X (W_0 + W_1)>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundRecord {
    /// The `2m` DEEP answers of the round's points.
    pub answers: Vec<F128>,
    /// The round polynomial's `[h(0), h_2]`.
    pub message: [F128; 2],
}

/// The ladder's final word and the claim the rounds reduced to.
///
/// After the last fold the table is one word `f_final` and the claim reads
/// `v_final = f_final · W_final`: the prover returns the word, and the
/// caller checks the word against its commitment under the weight the
/// challenges determine — the check that Theorem 3.4's soundness analysis
/// reduces to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalWord {
    /// The ladder's folded word.
    pub word: F128,
    /// The final claim the rounds reduced to, `v_final`.
    pub claim: F128,
}

/// The whole ladder's proof: one record per round and the final word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BeepProof {
    /// The rounds' records, one per variable of the table.
    pub rounds: Vec<RoundRecord>,
    /// The final word and its claim.
    pub final_word: FinalWord,
}

/// The prover's state of one level: the table, the weight and the claim.
struct Level {
    table: Vec<F128>,
    weight: Vec<F128>,
    claim: F128,
}

impl Level {
    fn new(table: Vec<F128>, weight: Vec<F128>, claim: F128) -> Self {
        Self {
            table,
            weight,
            claim,
        }
    }

    /// The one-pass fold of one round: the DEEP answers, the round
    /// polynomial's coefficients, then the folded table and weight at `r`
    /// with the DEEP weights absorbed, all in one sweep over the table.
    fn round(&mut self, points: &[Vec<F128>], r: F128, zetas: &[F128]) -> RoundRecord {
        let answers = deep_answers(&self.table, points);
        let half = self.table.len() / 2;
        let mut h0 = zero();
        let mut h2 = zero();
        for q in 0..half {
            let f0 = self.table[2 * q];
            let f1 = self.table[2 * q + 1];
            let w0 = self.weight[2 * q];
            let w1 = self.weight[2 * q + 1];
            h0 += f0 * w0;
            h2 += (f0 + f1) * (w0 + w1);
        }
        for q in 0..half {
            let f0 = self.table[2 * q];
            let f1 = self.table[2 * q + 1];
            self.table[q] = f0 + r * (f0 + f1);
        }
        for q in 0..half {
            let w0 = self.weight[2 * q];
            let w1 = self.weight[2 * q + 1];
            let mut w = w0 + r * (w0 + w1);
            for (i, point) in points.iter().enumerate() {
                w += zetas[i] * vertex_weight(point, q);
            }
            self.weight[q] = w;
        }
        self.table.truncate(half);
        self.weight.truncate(half);
        self.claim = round_value(self.claim, [h0, h2], r)
            + zetas
                .iter()
                .zip(answers.chunks(2))
                .map(|(&zeta, pair)| zeta * folded_answer(pair[0], pair[1], r))
                .fold(zero(), |acc, term| acc + term);
        RoundRecord {
            answers,
            message: [h0, h2],
        }
    }
}

/// The eq weight of the vertex `q` under a point, the evader's per-vertex
/// factor the weight pass uses.
fn vertex_weight(point: &[F128], q: usize) -> F128 {
    let mut weight = one();
    for (j, &z) in point.iter().enumerate() {
        weight *= if (q >> j) & 1 == 1 { z } else { one() + z };
    }
    weight
}

/// The BEEP ladder over one table: the reduction of a multilinear
/// evaluation claim to the final word.
pub struct BeepLevel;

impl BeepLevel {
    /// Prove the reduction of `v = <f, eq(rho)>` on a `2^log_words` table,
    /// drawing the DEEP points, fold challenges and batching coefficients
    /// from the challenger, per the budget's sample counts.
    ///
    /// # Errors
    /// Returns [`String`] when the table's length is not a power of two, the
    /// point does not match it, or the budget's level count does not cover
    /// the ladder.
    pub fn prove<T: Challenger>(
        challenger: &mut T,
        table: &[F128],
        point: &[F128],
        value: F128,
        budget: &LadderBudget,
    ) -> Result<BeepProof, String> {
        if table.is_empty() || table.len() > 1 << 20 {
            return Err(format!(
                "table of {} words outside the ladder's range",
                table.len()
            ));
        }
        let log_words = table.len().trailing_zeros() as usize;
        if table.len() != 1 << log_words {
            return Err(format!(
                "table of {} words is not a power of two",
                table.len()
            ));
        }
        if point.len() != log_words {
            return Err("point does not match the table's variables".to_string());
        }
        let mut level = Level::new(table.to_vec(), eq_table(point, log_words), value);
        let mut records = Vec::with_capacity(log_words);
        let mut remaining = log_words;
        while remaining > 0 {
            let m = budget.samples_for(remaining);
            let points: Vec<Vec<F128>> = (0..m)
                .map(|_| (0..remaining - 1).map(|_| challenger.challenge()).collect())
                .collect();
            let r = challenger.challenge();
            let zetas: Vec<F128> = (0..m).map(|_| challenger.challenge()).collect();
            let record = level.round(&points, r, &zetas);
            records.push(record);
            remaining -= 1;
        }
        let word = level.table[0];
        Ok(BeepProof {
            rounds: records,
            final_word: FinalWord {
                word,
                claim: level.claim,
            },
        })
    }

    /// Verify the ladder's reduction, folding the claim alongside the
    /// proof's records, and return the final word's claim pair for the
    /// caller's commitment check.
    ///
    /// The verifier never touches the table: every record's round polynomial
    /// and answers fold the claim through [`round_value`] and
    /// [`folded_answer`], and the returned pair is the check against the
    /// committed word.
    ///
    /// # Errors
    /// Returns [`String`] when the proof's shape does not match the
    /// ladder's or its final claim does not match the folded rounds.
    pub fn verify<T: Challenger>(
        challenger: &mut T,
        point: &[F128],
        value: F128,
        proof: &BeepProof,
        budget: &LadderBudget,
    ) -> Result<FinalWord, String> {
        let log_words = point.len();
        if proof.rounds.len() != log_words || log_words == 0 {
            return Err("proof's rounds do not match the claim's variables".to_string());
        }
        let mut claim = value;
        let mut final_claim = None;
        for (j, record) in proof.rounds.iter().enumerate() {
            let remaining = log_words - j;
            let m = budget.samples_for(remaining);
            if record.answers.len() != 2 * m {
                return Err("round's answers do not match the budget's samples".to_string());
            }
            let points: Vec<Vec<F128>> = (0..m)
                .map(|_| (0..remaining - 1).map(|_| challenger.challenge()).collect())
                .collect();
            let r = challenger.challenge();
            let zetas: Vec<F128> = (0..m).map(|_| challenger.challenge()).collect();
            let _ = points;
            let h = round_value(claim, record.message, r);
            let folded: F128 = zetas
                .iter()
                .zip(record.answers.chunks(2))
                .map(|(&zeta, pair)| zeta * folded_answer(pair[0], pair[1], r))
                .fold(zero(), |acc, term| acc + term);
            claim = h + folded;
            if remaining == 1 {
                final_claim = Some(claim);
            }
        }
        let final_claim = final_claim.ok_or("ladder ended before the final word")?;
        if proof.final_word.claim != final_claim {
            return Err("final claim does not match the folded rounds".to_string());
        }
        Ok(proof.final_word.clone())
    }
}

fn zero() -> F128 {
    F128::from_raw(0)
}

fn one() -> F128 {
    F128::from_raw(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The round itself maintains the invariant `<f', W'> = v'`.
    #[test]
    fn round_maintains_the_invariant_in_place() {
        let mut rng = 0x4321u64;
        let mut word = || -> F128 {
            rng = rng
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            F128::from_raw(u128::from(rng) << 64 | u128::from(rng ^ rng >> 31))
        };
        let log_words = 3;
        let table: Vec<F128> = (0..1 << log_words).map(|_| word()).collect();
        let point: Vec<F128> = (0..log_words).map(|_| word()).collect();
        let weight = crate::evader::eq_table(&point, log_words);
        let claim = crate::evader::mle_at(&table, &point);
        let mut level = Level::new(table, weight, claim);
        let mut remaining = log_words;
        while remaining > 0 {
            let points: Vec<Vec<F128>> = vec![vec![word(); remaining - 1]];
            let r = word();
            let zetas = vec![word()];
            let _ = level.round(&points, r, &zetas);
            let dot: F128 = level
                .table
                .iter()
                .zip(level.weight.iter())
                .map(|(a, b)| *a * *b)
                .fold(zero(), |acc, t| acc + t);
            assert_eq!(level.claim, dot, "the invariant after a round");
            remaining -= 1;
        }
        assert_eq!(level.table.len(), 1);
        assert_eq!(level.claim, level.table[0] * level.weight[0]);
    }

    /// The round maintains the claim invariant `<f, W> = v`, checked piece
    /// by piece: the direct evaluation of `h` at `r`, the folded answers,
    /// and the folded dot product.
    #[test]
    fn round_keeps_the_claim_invariant() {
        let mut rng = 0x1234u64;
        let mut word = || -> F128 {
            rng = rng
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            F128::from_raw(u128::from(rng) << 64 | u128::from(rng ^ rng >> 31))
        };
        let log_words = 3;
        let table: Vec<F128> = (0..1 << log_words).map(|_| word()).collect();
        let point: Vec<F128> = (0..log_words).map(|_| word()).collect();
        let weight = crate::evader::eq_table(&point, log_words);
        let claim = crate::evader::mle_at(&table, &point);
        let points: Vec<Vec<F128>> = vec![vec![word(); log_words - 1]];
        let r = word();
        let zetas = vec![word()];

        // The pieces by hand.
        let half = table.len() / 2;
        let mut h_direct = zero();
        let mut h0 = zero();
        let mut h2 = zero();
        for q in 0..half {
            let f0 = table[2 * q];
            let f1 = table[2 * q + 1];
            let w0 = weight[2 * q];
            let w1 = weight[2 * q + 1];
            h0 += f0 * w0;
            h2 += (f0 + f1) * (w0 + w1);
            h_direct += (f0 + r * (f0 + f1)) * (w0 + r * (w0 + w1));
        }
        let via_round_value = round_value(claim, [h0, h2], r);
        assert_eq!(h_direct, via_round_value, "h(r) by direct evaluation");

        let answers = deep_answers(&table, &points);
        let folded: F128 = zetas
            .iter()
            .zip(answers.chunks(2))
            .map(|(&zeta, pair)| zeta * folded_answer(pair[0], pair[1], r))
            .fold(zero(), |acc, t| acc + t);

        let mut new_table = vec![zero(); half];
        let mut new_weight = vec![zero(); half];
        for q in 0..half {
            let f0 = table[2 * q];
            let f1 = table[2 * q + 1];
            new_table[q] = f0 + r * (f0 + f1);
            let w0 = weight[2 * q];
            let w1 = weight[2 * q + 1];
            new_weight[q] = w0 + r * (w0 + w1);
        }
        for (i, point) in points.iter().enumerate() {
            for q in 0..half {
                new_weight[q] += zetas[i] * vertex_weight(point, q);
            }
        }
        let dot: F128 = new_table
            .iter()
            .zip(new_weight.iter())
            .map(|(a, b)| *a * *b)
            .fold(zero(), |acc, t| acc + t);
        assert_eq!(dot, via_round_value + folded, "the folded dot product");
    }
}
