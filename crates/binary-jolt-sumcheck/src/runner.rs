//! The prover and verifier drivers, round hooks, and challenge sources.

use crate::layout::Layout;
use crate::member::{SumcheckMember, WeightedClaim};
use jolt_field::{One, Zero, F128};
use thiserror::Error;

/// Where challenges come from: a Fiat–Shamir transcript adapter in the
/// wired protocol, a seeded RNG in tests.
///
/// The runner never samples challenges itself, so it cannot silently
/// change an existing transcript's bytes (guardrail G3): the absorption
/// order lives in the adapter.
pub trait ChallengeSource {
    /// Produces the next round's challenge.
    fn next_challenge(&mut self) -> F128;
}

/// Observers at the round boundary: transcript absorption, grinding
/// windows, and profile bookkeeping attach here.
pub trait RoundHooks {
    /// Called before the round's message is computed.
    fn on_round_started(&mut self, _round: usize, _layout: Layout) {}

    /// Called once the prover's combined round message is known.
    fn on_message(&mut self, _round: usize, _coefficients: &[F128]) {}

    /// Called once the round's challenge has been drawn.
    fn on_challenge(&mut self, _round: usize, _challenge: F128) {}
}

/// The no-op hooks.
#[derive(Default, Debug, Clone, Copy)]
pub struct NoHooks;

impl RoundHooks for NoHooks {}

/// Everything the unified runner can fail on.
#[derive(Debug, Error)]
pub enum Error {
    /// A member folds in a different variable order than the runner.
    #[error("member layout {member:?} disagrees with the runner's {runner:?}")]
    LayoutMismatch {
        /// The runner's layout.
        runner: Layout,
        /// The offending member's layout.
        member: Layout,
    },
    /// A member has a different round count than the batch.
    #[error("member has {member} variables, the batch has {batch}")]
    VarCountMismatch {
        /// The batch's variable count.
        batch: usize,
        /// The offending member's variable count.
        member: usize,
    },
    /// The batch needs one weight per member.
    #[error("{members} members carry {weights} weights")]
    WeightCount {
        /// Members in the batch.
        members: usize,
        /// Weights supplied.
        weights: usize,
    },
    /// A round message exceeded the declared degree.
    #[error("round {round} message has {actual} coefficients, degree bound allows {allowed}")]
    DegreeExceeded {
        /// The offending round.
        round: usize,
        /// Coefficient count actually sent.
        actual: usize,
        /// One more than the allowed degree.
        allowed: usize,
    },
    /// A round message failed the claim check `P(0) + P(1) = claim`.
    #[error("round {round} message sums to {summed} but the claim is {claim}")]
    ClaimMismatch {
        /// The offending round.
        round: usize,
        /// The claim carried into the round.
        claim: F128,
        /// `P(0) + P(1)` of the message received.
        summed: F128,
    },
    /// The honest-run endpoint check failed.
    #[error("combined final claim {combined} disagrees with the members' {members}")]
    FinishMismatch {
        /// The runner's combined final claim.
        combined: F128,
        /// The sum of weighted member evaluations.
        members: F128,
    },
}

/// The prover side of one batched run.
pub struct Prover {
    layout: Layout,
    members: Vec<Box<dyn SumcheckMember>>,
    weights: Vec<F128>,
    round: usize,
}

impl Prover {
    /// Assembles a batch of weighted members under one layout.
    ///
    /// Every member must fold the same number of variables in the same
    /// order; the runner batches them into one challenge sequence.
    pub fn new(
        layout: Layout,
        members: Vec<Box<dyn SumcheckMember>>,
        weights: Vec<F128>,
    ) -> Result<Self, Error> {
        if members.len() != weights.len() {
            return Err(Error::WeightCount {
                members: members.len(),
                weights: weights.len(),
            });
        }
        let batch = members.first().map_or(0, |member| member.num_vars());
        for member in &members {
            if member.layout() != layout {
                return Err(Error::LayoutMismatch {
                    runner: layout,
                    member: member.layout(),
                });
            }
            if member.num_vars() != batch {
                return Err(Error::VarCountMismatch {
                    batch,
                    member: member.num_vars(),
                });
            }
        }
        Ok(Self {
            layout,
            members,
            weights,
            round: 0,
        })
    }

    /// The number of rounds the batch runs.
    pub fn num_rounds(&self) -> usize {
        self.members.first().map_or(0, |member| member.num_vars())
    }

    /// The largest degree across the batch: the verifier's message-length
    /// bound.
    pub fn degree(&self) -> usize {
        self.members
            .iter()
            .map(|member| member.degree())
            .max()
            .unwrap_or(0)
    }

    /// The combined claim `Σ_i w_i · Σ_x g_i(x)`.
    pub fn combined_claim(&self) -> F128 {
        self.members
            .iter()
            .zip(&self.weights)
            .map(|(member, weight)| member.claim() * *weight)
            .fold(F128::zero(), |acc, term| acc + term)
    }

    /// The per-member weighted claims, for the verifier's initial state.
    pub fn weighted_claims(&self) -> Vec<WeightedClaim> {
        self.members
            .iter()
            .zip(&self.weights)
            .map(|(member, weight)| WeightedClaim {
                claim: member.claim(),
                weight: *weight,
            })
            .collect()
    }

    /// The combined round polynomial's coefficients.
    ///
    /// Member messages are padded to the batch's widest degree and summed
    /// with their weights.
    pub fn round(&mut self) -> Vec<F128> {
        let width = self.degree() + 1;
        let mut combined = vec![F128::zero(); width];
        for (member, weight) in self.members.iter_mut().zip(&self.weights) {
            for (slot, value) in combined.iter_mut().zip(member.round_message()) {
                *slot = *slot + (value * *weight);
            }
        }
        combined
    }

    /// Folds every member to the round's challenge.
    pub fn bind(&mut self, challenge: F128) {
        for member in &mut self.members {
            member.bind(challenge);
        }
        self.round += 1;
    }

    /// Consumes the prover once every variable is bound.
    pub fn finish(self) -> ProverRun {
        let Self {
            layout,
            members,
            weights,
            round,
        } = self;
        let evaluations: Vec<F128> = members.iter().map(|member| member.finish()).collect();
        let final_claim = evaluations
            .iter()
            .zip(&weights)
            .map(|(evaluation, weight)| *evaluation * *weight)
            .fold(F128::zero(), |acc, term| acc + term);
        ProverRun {
            layout,
            rounds: round,
            final_claim,
            evaluations,
        }
    }
}

/// What an honest prover run produces.
#[derive(Debug, Clone)]
pub struct ProverRun {
    /// The variable order that was run.
    pub layout: Layout,
    /// Rounds actually executed.
    pub rounds: usize,
    /// `Σ_i w_i · g_i(bound point)`.
    pub final_claim: F128,
    /// Each member's evaluation at the bound point.
    pub evaluations: Vec<F128>,
}

/// The verifier's per-round state machine.
#[derive(Debug, Clone)]
pub struct VerifierState {
    layout: Layout,
    rounds_left: usize,
    degree: usize,
    running_claim: F128,
    challenges: Vec<F128>,
}

impl VerifierState {
    /// Prepares a verifier for a batch with the given combined claim.
    pub fn new(
        layout: Layout,
        num_vars: usize,
        degree: usize,
        combined_claim: F128,
    ) -> Self {
        Self {
            layout,
            rounds_left: num_vars,
            degree,
            running_claim: combined_claim,
            challenges: Vec::with_capacity(num_vars),
        }
    }

    /// Checks one round message and draws the round's challenge.
    ///
    /// Returns the challenge so the prover side can bind with the same
    /// value. Fails the round if the message exceeds the degree bound or
    /// `P(0) + P(1)` does not reproduce the running claim.
    pub fn absorb_round(
        &mut self,
        coefficients: &[F128],
        source: &mut dyn ChallengeSource,
    ) -> Result<F128, Error> {
        let round = self.challenges.len();
        if coefficients.len() > self.degree + 1 || coefficients.is_empty() {
            return Err(Error::DegreeExceeded {
                round,
                actual: coefficients.len(),
                allowed: self.degree + 1,
            });
        }
        let p_zero = coefficients[0];
        let p_one = coefficients
            .iter()
            .fold(F128::zero(), |acc, value| acc + *value);
        if p_zero + p_one != self.running_claim {
            return Err(Error::ClaimMismatch {
                round,
                claim: self.running_claim,
                summed: p_zero + p_one,
            });
        }
        let challenge = source.next_challenge();
        // The bound claim is P(c) = Σ_j a_j · c^j — the coefficients scale
        // the challenge's powers, not the other way around.
        let bound = coefficients
            .iter()
            .enumerate()
            .fold(F128::zero(), |acc, (power, value)| {
                acc + (*value * pow_small(challenge, power as u64))
            });
        self.running_claim = bound;
        self.challenges.push(challenge);
        self.rounds_left -= 1;
        Ok(challenge)
    }

    /// The state after the last round: the random point and the final
    /// claim the next reduction receives.
    pub fn finish(self) -> VerifierRun {
        let point = self.layout.point(&self.challenges);
        VerifierRun {
            point,
            final_claim: self.running_claim,
        }
    }
}

/// What a verified run leaves the next reduction with.
#[derive(Debug, Clone)]
pub struct VerifierRun {
    /// The random evaluation point, in the member's natural variable order.
    pub point: Vec<F128>,
    /// The combined evaluation claim `Σ w_i · g_i(point)`.
    pub final_claim: F128,
}

/// `value^power` by repeated squaring over `u64` powers.
fn pow_small(value: F128, mut power: u64) -> F128 {
    let mut base = value;
    let mut out = F128::one();
    while power > 0 {
        if power & 1 == 1 {
            out = out * base;
        }
        base = base * base;
        power >>= 1;
    }
    out
}

/// Runs an honest prover and the verifier to completion against one
/// challenge source, with the hooks observing every boundary.
///
/// This is the wiring Phase 1's transcript adapter plugs into; the
/// endpoint check mirrors what the next reduction (PCS or auxiliary
/// argument) enforces on the final claims.
pub fn drive(
    prover: Prover,
    source: &mut dyn ChallengeSource,
    hooks: &mut dyn RoundHooks,
) -> Result<(ProverRun, VerifierRun), Error> {
    let layout = prover.layout;
    let rounds = prover.num_rounds();
    let degree = prover.degree();
    let mut prover = prover;
    let mut verifier =
        VerifierState::new(layout, rounds, degree, prover.combined_claim());
    for round in 0..rounds {
        hooks.on_round_started(round, layout);
        let message = prover.round();
        hooks.on_message(round, &message);
        let challenge = verifier.absorb_round(&message, source)?;
        hooks.on_challenge(round, challenge);
        prover.bind(challenge);
    }
    let prover_run = prover.finish();
    let verifier_run = verifier.finish();
    if prover_run.final_claim != verifier_run.final_claim {
        return Err(Error::FinishMismatch {
            combined: verifier_run.final_claim,
            members: prover_run.final_claim,
        });
    }
    Ok((prover_run, verifier_run))
}

#[cfg(test)]
mod tests {
    use super::{Error, NoHooks, Prover};
    use crate::accumulator::EqMulMember;
    use crate::layout::Layout;
    use crate::runner::{ChallengeSource, VerifierState};
    use jolt_field::{Field, One, Zero, F128};
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    struct SeededSource {
        rng: ChaCha8Rng,
    }

    impl ChallengeSource for SeededSource {
        fn next_challenge(&mut self) -> F128 {
            F128::random(&mut self.rng)
        }
    }

    fn source() -> SeededSource {
        SeededSource {
            rng: ChaCha8Rng::seed_from_u64(0x5EED_C0DE),
        }
    }

    fn member(layout: Layout, tau: Vec<F128>, table: Vec<F128>) -> Box<dyn crate::member::SumcheckMember> {
        Box::new(EqMulMember::new(layout, &tau, vec![table]))
    }

    #[test]
    fn one_member_completes_and_the_point_checks_out() {
        for layout in [Layout::Msb, Layout::Lsb] {
            let n = 4;
            let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut ChaCha8Rng::seed_from_u64(0x0777))).collect();
            let table: Vec<F128> = (0..(1 << n))
                .map(|_| F128::random(&mut ChaCha8Rng::seed_from_u64(0x0999)))
                .collect();
            let mut prover = Prover::new(
                layout,
                vec![member(layout, tau.clone(), table.clone())],
                vec![F128::one()],
            )
            .unwrap();
            let claim = prover.combined_claim();
            let (prover_run, verifier_run) =
                super::drive(prover, &mut source(), &mut NoHooks).unwrap();
            // The claimed total: eq(tau, x) dotted with the table.
            let eq = crate::accumulator::eq_table(&tau);
            let expected: F128 = eq
                .iter()
                .zip(&table)
                .map(|(e, t)| *e * *t)
                .fold(F128::zero(), |a, b| a + b);
            assert_eq!(claim, expected);
            // The member evaluation is eq(tau, point) times the table's MLE
            // at the verifier's point.
            let evaluation = crate::accumulator::eq_eval(&tau, &verifier_run.point)
                * mle_at(&table, &verifier_run.point);
            assert_eq!(prover_run.evaluations[0], evaluation);
            assert_eq!(prover_run.final_claim, evaluation);
        }
    }

    #[test]
    fn two_members_batch_into_one_challenge_sequence() {
        let layout = Layout::Msb;
        let n = 3;
        let mut rng = ChaCha8Rng::seed_from_u64(0x0333);
        let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
        let t1: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let t2: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let w1 = F128::random(&mut rng);
        let w2 = F128::random(&mut rng);
        let prover = Prover::new(
            layout,
            vec![
                member(layout, tau.clone(), t1.clone()),
                member(layout, tau.clone(), t2.clone()),
            ],
            vec![w1, w2],
        )
        .unwrap();
        let (prover_run, verifier_run) =
            super::drive(prover, &mut source(), &mut NoHooks).unwrap();
        let eq_at_point = crate::accumulator::eq_eval(&tau, &verifier_run.point);
        let expected = eq_at_point * (mle_at(&t1, &verifier_run.point) * w1 + mle_at(&t2, &verifier_run.point) * w2);
        assert_eq!(prover_run.final_claim, expected);
        assert_eq!(verifier_run.final_claim, expected);
    }

    #[test]
    fn a_tampered_round_message_is_rejected() {
        let layout = Layout::Msb;
        let n = 2;
        let mut rng = ChaCha8Rng::seed_from_u64(0x0555);
        let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
        let table: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let mut prover = Prover::new(
            layout,
            vec![member(layout, tau, table)],
            vec![F128::one()],
        )
        .unwrap();
        let claim = prover.combined_claim();
        let mut verifier = VerifierState::new(layout, n, prover.degree(), claim);
        let message = prover.round();
        // Corrupt the round polynomial so P(0) + P(1) no longer reproduces
        // the claim (in characteristic two, a_0 cancels, so add to a_1).
        let mut bad = message.clone();
        bad[1] = bad[1] + F128::one();
        let err = verifier
            .absorb_round(&bad, &mut source())
            .unwrap_err();
        assert!(matches!(err, Error::ClaimMismatch { .. }));
    }

    /// The multilinear extension of `values` at `point`, by direct
    /// evaluation.
    fn mle_at(values: &[F128], point: &[F128]) -> F128 {
        let eq = crate::accumulator::eq_table(point);
        eq.iter()
            .zip(values)
            .map(|(e, v)| *e * *v)
            .fold(F128::zero(), |a, b| a + b)
        // eq(point, x) over x indexes the same rows as the MLE identity:
        // mle(values)(point) = Σ_x eq(point, x) · values[x].
    }
}
