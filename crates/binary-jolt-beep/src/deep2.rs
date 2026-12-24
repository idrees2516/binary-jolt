//! The BEEP v2 IOR over the binary tower: "DEEP Revisited", the pinned
//! order.
//!
//! This module implements the paper's Construction — the IOR from
//! `R_(C^(=k))` to `R_C` — over Binary Jolt's `F_2^128` tables, in the
//! order the BEEP update fixes: `m` DEEP sample points are drawn once per
//! stage and serve every fold of the stage, the DEEP claims travel through
//! the rounds by the zero-evader link checks instead of being batched
//! into the sumcheck claim, and all other linear claims — the previous
//! stage's sumcheck claim and its `m` DEEP claims — are batched into the
//! next stage's single input claim by one squeeze of `gamma` per stage
//! boundary.
//!
//! # The stage
//!
//! A stage holds a table `f` of `2^(r + d)` words, a weight `W` of as
//! many words and the claim `v = <f, W>`; it folds the `k = 2^r` rows of
//! the table — the first `r` variables, the point coordinates the chain
//! consumes one per round — down to a table of `2^d` words:
//!
//! 1. the verifier draws the stage's pinned points `z_1, …, z_m`, each
//!    in `F^(r + d)` — the full space of the stage's table — and the
//!    prover answers `b_0,i = MLE(f)(z_i)`;
//! 2. at the stage boundary — after the previous stage's answers are all
//!    in — the verifier draws `gamma_0, …, gamma_m` and folds the
//!    previous claims into the stage's claim: the previous sumcheck claim
//!    under its folded weight and the previous `m` DEEP claims under the
//!    eq tensors of the previous points' tails;
//! 3. each fold round `j` splits the current table into its two halves
//!    `f_{j-1,1*}` and `f_{j-1,2*}` (the first variable's even and odd
//!    lanes), and the prover sends, for every point, the answer of one
//!    half at the tail `z_i^(j)` — `b_{j,1,i}` when the consumed
//!    coordinate `z_{i,j}` is nonzero, `b_{j,2,i}` when it is zero, the
//!    link's half-eval optimization — plus the round polynomial's
//!    `[h(0), h_2]`; the verifier derives the other half from the link
//!    `b_{j-1,i} = (1 + z_{i,j}) b_{j,1,i} + z_{i,j} b_{j,2,i}`, checks
//!    the sumcheck identity `h_j(0) + h_j(1) = mu_{j-1}` through the
//!    claim's fold, and answers the fold challenge `alpha_j`;
//! 4. both sides move to `f_j = (1 + alpha_j) f_{j-1,1*} +
//!    alpha_j f_{j-1,2*}`, the weight likewise, `mu_j = h_j(alpha_j)`,
//!    and `b_j = (1 + alpha_j) b_{j,1} + alpha_j b_{j,2}`.
//!
//! After the last stage the table is one word; the DEEP claims say each
//! final answer equals it — `phi_z^(r)` of a single word is the word —
//! and the verifier checks the `m` equalities itself, returning the word
//! and the claim for the caller's commitment check, the check the
//! paper's Theorem reduces to.
//!
//! # The counts
//!
//! The prover sends `m` values in the sample round and `m` values in
//! each fold round — the half-eval optimization of the paper's remark
//! after the construction — so a stage of arity `k = 2^r` costs
//! `m (r + 1) = m (log k + 1)` DEEP evaluations: the count the BEEP
//! update states, against the `m` fresh points of every round of the
//! first version ([`crate::round`], which stays the v1 lane).
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol
//! without a Fiat-Shamir analysis: the [`Challenger`] contract is the
//! caller's, as in the other lanes of this crate. The profiles of
//! [`crate::profiles`] carry the error accounting and the security-basis
//! annotation of the stage plan the caller hands over; the codeswitch
//! rounds — the optional new oracle and the `Q` queries of the
//! commitment side — are the caller's, as the v1 lane's final word
//! authentication is.

use crate::evader::{deep_answers, eq_table, mle_at, vertex_weight};
use crate::profiles::StagePlan;
use crate::round::round_value;
use crate::F128;
pub use binary_jolt_sha256_gkr::sumcheck::Challenger;
use jolt_field::Field;

/// One fold round's record: one DEEP answer per point — the half the link
/// does not already determine — and the round polynomial.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundRecord {
    /// `b_{j,g_i,i}` for every point: the first half's answer when the
    /// consumed coordinate `z_{i,j}` is nonzero, the second half's when
    /// it is zero.
    pub answer: Vec<F128>,
    /// The round polynomial's `[h(0), h_2]`: the constant and quadratic
    /// coefficients of `h_j(X) = <(1 + X) f_{j-1,1*} + X f_{j-1,2*},
    /// (1 + X) W_{j-1,1*} + X W_{j-1,2*}>`.
    pub message: [F128; 2],
}

/// One stage's record: the answers to the pinned points and the rounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageRecord {
    /// `b_0`: the `m` answers to the pinned points, the multilinear
    /// extensions of the stage's whole table at them.
    pub initial: Vec<F128>,
    /// One record per fold round: the stage's `r = log k` rounds.
    pub rounds: Vec<RoundRecord>,
}

/// The ladder's final word and the claims the caller authenticates.
///
/// After the last stage the table is one word and the claim reads
/// `v_final = f_final * W_final`: the caller checks the word against its
/// commitment under the weight the challenges determine. The final
/// answers are the last stage's DEEP claims, which over a single word
/// say each answer equals it — the verifier checks the equalities
/// itself, and returns the word and the claim for the commitment check,
/// exactly the v1 lane's [`crate::round::FinalWord`] contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalWord {
    /// The ladder's folded word.
    pub word: F128,
    /// The final sumcheck claim `v_final`.
    pub claim: F128,
    /// The last stage's final DEEP answers, `b_final`.
    pub answers: Vec<F128>,
}

/// The whole ladder's proof: one record per stage and the final word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deep2Proof {
    /// The stages' records, one per stage of the plan.
    pub stages: Vec<StageRecord>,
    /// The final word and its claims.
    pub final_word: FinalWord,
}

/// The DEEP evaluations the prover sends in a proof: `m (r + 1)` per
/// stage — the count the BEEP update states.
#[must_use]
pub fn deep_evals(plan: &[StagePlan]) -> usize {
    plan.iter().map(StagePlan::evals).sum()
}

/// The pair of a round's answers, derived from the sent half by the
/// link: with `z != 0` the first half's answer is sent and the second is
/// `(b_{j-1} + (1 + z) b_{j,1}) / z`; with `z = 0` the link is
/// `b_{j-1} = b_{j,1}` and the second half's answer is sent.
fn link_pair(z: F128, sent: F128, previous: F128) -> Result<(F128, F128), String> {
    if z == zero() {
        Ok((previous, sent))
    } else {
        let one_z = one() + z;
        let Some(inverse) = z.inverse() else {
            return Err("a nonzero coordinate has no inverse".to_string());
        };
        let other = (previous + one_z * sent) * inverse;
        Ok((sent, other))
    }
}

/// The prover's state of one stage: the table, the weight and the claim.
struct Stage {
    table: Vec<F128>,
    weight: Vec<F128>,
    claim: F128,
}

impl Stage {
    /// The stage's one-pass round: the two lanes' answers at the pinned
    /// points' tails, the round polynomial, then the folded table,
    /// weight and answers — the answers of both lanes computed in full,
    /// the sent value one per point, the folded chain returned.
    fn round(
        &mut self,
        points: &[Vec<F128>],
        consumed: usize,
        alpha: F128,
    ) -> (RoundRecord, Vec<F128>) {
        let half = self.table.len() / 2;
        let tails: Vec<Vec<F128>> = points
            .iter()
            .map(|point| point[consumed + 1..].to_vec())
            .collect();
        // The two lanes' answers `b_{j,1,i}` and `b_{j,2,i}`: the even and
        // odd lanes of the current table — the first variable's halves —
        // at the tail `z_i^(j)`.
        let lanes = deep_answers(&self.table, &tails);
        let mut answer = Vec::with_capacity(points.len());
        let mut folded = Vec::with_capacity(points.len());
        for (i, point) in points.iter().enumerate() {
            let b1 = lanes[2 * i];
            let b2 = lanes[2 * i + 1];
            let z = point[consumed];
            answer.push(if z == zero() { b2 } else { b1 });
            folded.push(b1 + alpha * (b1 + b2));
        }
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
            self.table[q] = f0 + alpha * (f0 + f1);
        }
        for q in 0..half {
            let w0 = self.weight[2 * q];
            let w1 = self.weight[2 * q + 1];
            self.weight[q] = w0 + alpha * (w0 + w1);
        }
        self.table.truncate(half);
        self.weight.truncate(half);
        self.claim = round_value(self.claim, [h0, h2], alpha);
        (
            RoundRecord {
                answer,
                message: [h0, h2],
            },
            folded,
        )
    }
}

/// The BEEP v2 ladder over one table: the reduction of a multilinear
/// evaluation claim to the final word, in the pinned order.
pub struct Deep2Ladder;

impl Deep2Ladder {
    /// Prove the reduction of `v = MLE(f)(rho)` on a `2^log_words`-word
    /// table under the stage plan: one tuple of pinned points per stage,
    /// the link-checked fold rounds, and the boundary batching of every
    /// linear claim but the fresh DEEP ones.
    ///
    /// # Errors
    /// Returns [`String`] when the table's length is not a power of two,
    /// the plan does not cover it, or a stage asks for no points.
    pub fn prove<T: Challenger>(
        challenger: &mut T,
        table: &[F128],
        point: &[F128],
        value: F128,
        plan: &[StagePlan],
    ) -> Result<Deep2Proof, String> {
        let log_words = table.len().trailing_zeros() as usize;
        if table.is_empty() || table.len() != 1 << log_words {
            return Err(format!(
                "table of {} words is not a power of two",
                table.len()
            ));
        }
        if point.len() != log_words {
            return Err("point does not match the table's variables".to_string());
        }
        Self::check_plan(log_words, plan)?;
        let mut stage = Stage {
            table: table.to_vec(),
            weight: eq_table(point, log_words),
            claim: value,
        };
        let mut records: Vec<StageRecord> = Vec::with_capacity(plan.len());
        let mut previous: Option<(Vec<F128>, Vec<Vec<F128>>, usize)> = None;
        for stage_plan in plan {
            let vars = stage.table.len().trailing_zeros() as usize;
            let m = stage_plan.samples;
            // Round 1: the pinned points of the stage, drawn once, and
            // the prover's answers to them.
            let points: Vec<Vec<F128>> = (0..m)
                .map(|_| (0..vars).map(|_| challenger.challenge()).collect())
                .collect();
            let initial: Vec<F128> = points.iter().map(|z| mle_at(&stage.table, z)).collect();
            // Round 3: the batching of the previous stage's claims — its
            // sumcheck claim under the folded weight and its DEEP claims
            // under the eq tensors of its points' tails — into this
            // stage's single input claim.
            if let Some((answers, prev_points, prev_folds)) = previous.take() {
                let gammas: Vec<F128> = (0..=answers.len())
                    .map(|_| challenger.challenge())
                    .collect();
                let mut claim = gammas[0] * stage.claim;
                let tails: Vec<Vec<F128>> = prev_points
                    .iter()
                    .map(|p| p[prev_folds..].to_vec())
                    .collect();
                stage.weight = stage
                    .weight
                    .iter()
                    .enumerate()
                    .map(|(q, w)| {
                        let mut weight = gammas[0] * *w;
                        for (i, tail) in tails.iter().enumerate() {
                            weight += gammas[i + 1] * vertex_weight(tail, q);
                        }
                        weight
                    })
                    .collect();
                for (i, b) in answers.iter().enumerate() {
                    claim += gammas[i + 1] * *b;
                }
                stage.claim = claim;
            }
            let mut record = StageRecord {
                initial,
                rounds: Vec::with_capacity(stage_plan.folds),
            };
            let mut answers = record.initial.clone();
            for consumed in 0..stage_plan.folds {
                let alpha = challenger.challenge();
                let (round, folded) = stage.round(&points, consumed, alpha);
                record.rounds.push(round);
                answers = folded;
            }
            previous = Some((answers, points, stage_plan.folds));
            records.push(record);
        }
        let (final_answers, _, _) = previous.ok_or("the plan has a stage")?;
        let word = stage.table[0];
        Ok(Deep2Proof {
            stages: records,
            final_word: FinalWord {
                word,
                claim: stage.claim,
                answers: final_answers,
            },
        })
    }

    /// Verify the ladder's reduction, folding the claim alongside the
    /// proof's records, deriving the links, and checking the final word's
    /// DEEP claims itself.
    ///
    /// # Errors
    /// Returns [`String`] when the proof's shape does not match the plan,
    /// a round's records are inconsistent with the link chain, or the
    /// final answers do not match or equal the final word.
    pub fn verify<T: Challenger>(
        challenger: &mut T,
        point: &[F128],
        value: F128,
        proof: &Deep2Proof,
        plan: &[StagePlan],
    ) -> Result<FinalWord, String> {
        let log_words = point.len();
        if log_words == 0 || proof.stages.len() != plan.len() {
            return Err("the proof's stages do not match the plan".to_string());
        }
        Self::check_plan(log_words, plan)?;
        let mut claim = value;
        let mut previous: Option<Vec<F128>> = None;
        let mut vars = log_words;
        for (stage_plan, record) in plan.iter().zip(proof.stages.iter()) {
            let m = stage_plan.samples;
            if record.initial.len() != m || record.rounds.len() != stage_plan.folds {
                return Err("a stage's records do not match the plan".to_string());
            }
            // Round 1: the same pinned points, drawn from the same
            // challenger state.
            let points: Vec<Vec<F128>> = (0..m)
                .map(|_| (0..vars).map(|_| challenger.challenge()).collect())
                .collect();
            // Round 3: the boundary batching of the previous claims.
            if let Some(answers) = previous.take() {
                let gammas: Vec<F128> = (0..=answers.len())
                    .map(|_| challenger.challenge())
                    .collect();
                let mut batched = gammas[0] * claim;
                for (i, b) in answers.iter().enumerate() {
                    batched += gammas[i + 1] * *b;
                }
                claim = batched;
            }
            let mut b = record.initial.clone();
            for (consumed, round) in record.rounds.iter().enumerate() {
                if round.answer.len() != m {
                    return Err("a round's answers do not match the plan's samples".to_string());
                }
                let alpha = challenger.challenge();
                claim = round_value(claim, round.message, alpha);
                let mut folded = Vec::with_capacity(m);
                for (i, z) in points.iter().enumerate() {
                    let (b1, b2) = link_pair(z[consumed], round.answer[i], b[i])?;
                    folded.push(b1 + alpha * (b1 + b2));
                }
                b = folded;
            }
            previous = Some(b);
            vars -= stage_plan.folds;
        }
        let final_answers = previous.ok_or("the ladder ended before the final word")?;
        if proof.final_word.answers != final_answers {
            return Err("the final answers do not match the folded rounds".to_string());
        }
        if proof.final_word.claim != claim {
            return Err("the final claim does not match the folded rounds".to_string());
        }
        for answer in &final_answers {
            if *answer != proof.final_word.word {
                return Err("a final DEEP answer does not equal the final word".to_string());
            }
        }
        Ok(proof.final_word.clone())
    }

    /// The plan's shape checks: every stage folds at least one variable
    /// with at least one point, and the folds cover the ladder exactly.
    fn check_plan(log_words: usize, plan: &[StagePlan]) -> Result<(), String> {
        if plan.iter().any(|s| s.samples == 0 || s.folds == 0) {
            return Err("a stage of the plan draws no points or folds nothing".to_string());
        }
        if plan.iter().map(|s| s.folds).sum::<usize>() != log_words {
            return Err("the plan's folds do not cover the table's variables".to_string());
        }
        Ok(())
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

    /// The link pair of a nonzero coordinate recovers the other half,
    /// and a zero coordinate takes the second half's answer as sent.
    #[test]
    fn link_pair_derives_the_other_half() {
        let mut rng = 0x5_e_edu64;
        let mut word = || -> F128 {
            rng = rng
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            F128::from_raw(u128::from(rng) << 64 | u128::from(rng ^ rng >> 31))
        };
        let z = one() + word();
        let b1 = word();
        let b2 = word();
        let previous = (one() + z) * b1 + z * b2;
        let (derived1, derived2) = link_pair(z, b1, previous).unwrap();
        assert_eq!(derived1, b1);
        assert_eq!(derived2, b2);
        let (zero_first, zero_second) = link_pair(zero(), b2, b1).unwrap();
        assert_eq!(zero_first, b1);
        assert_eq!(zero_second, b2);
    }
}
