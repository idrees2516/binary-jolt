//! Native compressed rounds in challenge order. The admitted degrees fix every span.

use super::*;
use crate::{
    bitz::bridge::ports::prefix::{ExitShape, PortExit},
    domain::StageDomain,
    error::BinaryJoltVerifierError,
    grinding::GrindBits,
    proof::stream::{Channel, Source},
    stages::{append_output_values, hosted::PrefixExit},
    transcript::absorb_send,
};
use binary_jolt_transcript::event::{Encoding, EventId, Message};
use jolt_verifier::VerifierError;

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// The single exit of all router prefix members, and the continued native claim.
pub struct SlotReduction<V = F128> {
    pub point: Vec<F128>,
    pub value: V,
    pub residual: V,
    pub exit: V,
    pub port_exit: PortExit<V>,
}

struct Reduction<V> {
    point: Vec<F128>,
    claim: V,
    coefficients: Vec<F128>,
    encoding: Encoding,
    member: usize,
}

impl<V> Reduction<V> {
    fn new(rounds: usize, claim: V) -> Read<Self> {
        let mut point = Vec::new();
        point
            .try_reserve_exact(rounds)
            .map_err(|_| ProofDecodeError::Length)?;
        Ok(Self {
            point,
            claim,
            coefficients: Vec::new(),
            encoding: Encoding::ScheduledRound,
            member: 0,
        })
    }
}

impl<'a, S: Source<'a>, T: FieldTranscript<F128>> Channel<'a, S, T> {
    pub fn reduce_rounds_in<D: StageDomain>(
        &mut self,
        stage: &str,
        degrees: &DegreeSchedule,
        claimed_sum: D::Value,
        domain: &mut D,
    ) -> Read<(Vec<F128>, D::Value)> {
        self.reduce_framed_in(stage, None, degrees, claimed_sum, domain)
    }

    /// Reads rounds that bind as scheduled rounds, or as `New(stage-send, V)`
    /// sends of member `m` when `vector` is `Some(m)`.
    pub(crate) fn reduce_framed_in<D: StageDomain>(
        &mut self,
        stage: &str,
        vector: Option<usize>,
        degrees: &DegreeSchedule,
        claimed_sum: D::Value,
        domain: &mut D,
    ) -> Read<(Vec<F128>, D::Value)> {
        let mut state = Reduction::new(degrees.num_rounds(), claimed_sum)?;
        if let Some(member) = vector {
            state.encoding = Encoding::Vector;
            state.member = member;
        }
        self.reduce_window(stage, &mut state, degrees.degrees(), domain)?;
        Ok((state.point, state.claim))
    }

    /// Reads the head rounds, the exit (`c_native`, then `c_mem` and the
    /// increments when `shape` has memory) and the tail rounds.
    pub fn reduce_prefix_in<D: StageDomain>(
        &mut self,
        stage: &str,
        schedule: &PrefixExit,
        claimed_sum: D::Value,
        shape: ExitShape,
        domain: &mut D,
    ) -> Read<SlotReduction<D::Value>> {
        let mut state = Reduction::new(schedule.degrees().len(), claimed_sum)?;
        let (head, tail) = schedule
            .degrees()
            .split_at_checked(schedule.exit())
            .ok_or(ProofDecodeError::ProofShape)?;
        self.reduce_window(stage, &mut state, head.iter().copied(), domain)?;

        domain.receive(&EventId {
            stage,
            message: Message::Exit,
            member: 0,
            occurrence: 0,
            encoding: Encoding::Claims,
            width: shape.width(),
        });
        let exit = self.private_scalar(domain)?;
        let residual = domain.add(&state.claim, &exit);
        let port_exit = if !shape.memory {
            PortExit {
                memory: None,
                deltas: Vec::new(),
            }
        } else {
            let memory = self.private_scalar(domain)?;
            let deltas = self.stream.vector(shape.increments)?;
            append_output_values(&mut self.transcript, &deltas);
            PortExit {
                memory: Some(memory),
                deltas: domain.private_vector(deltas)?.values,
            }
        };
        state.claim = exit.clone();
        self.reduce_window(stage, &mut state, tail.iter().copied(), domain)?;
        Ok(SlotReduction {
            point: state.point,
            value: state.claim,
            residual,
            exit,
            port_exit,
        })
    }

    fn reduce_window<D: StageDomain>(
        &mut self,
        stage: &str,
        state: &mut Reduction<D::Value>,
        widths: impl Iterator<Item = usize>,
        domain: &mut D,
    ) -> Read<()> {
        let error = |source: SumcheckError<F128>| VerifierError::StageClaimSumcheckFailed {
            stage: stage.to_owned(),
            reason: source.to_string(),
        };
        let mut previous = None;
        for width in widths {
            if width == 0 {
                return Err(ProofDecodeError::ProofShape.into());
            }
            let (bits, grind) = match previous {
                Some((last, price)) if last == width => price,
                _ => {
                    let bits = round_pow_bits::<F128, T>(width).map_err(error)?;
                    let grind = if bits == 0 {
                        None
                    } else {
                        Some(
                            GrindBits::new(bits)
                                .ok_or(ProofDecodeError::GrindingDifficulty { bits })?,
                        )
                    };
                    previous = Some((width, (bits, grind)));
                    (bits, grind)
                }
            };
            let (fields, nonce) = self.stream.round(width, grind)?;
            let coefficients = &mut state.coefficients;
            coefficients.clear();
            coefficients
                .try_reserve_exact(width)
                .map_err(|_| ProofDecodeError::Length)?;
            coefficients.extend(fields.lanes().map(F128::from_raw));
            if matches!(state.encoding, Encoding::Vector) {
                absorb_send(&mut self.transcript, coefficients);
            } else {
                append_scheduled_round(&mut self.transcript, coefficients);
            }
            self.transcript
                .check_public_grind(bits, nonce.map(u64::from))
                .map_err(|_| {
                    error(SumcheckError::ProofOfWorkRejected {
                        round: state.point.len(),
                    })
                })?;
            let challenge = self
                .transcript
                .challenge()
                .map_err(|source| error(source.into()))?;
            domain.receive(&EventId {
                stage,
                message: Message::Round,
                member: state.member,
                occurrence: state.point.len(),
                encoding: state.encoding,
                width,
            });
            let sent = domain.coefficients(coefficients)?;
            state.claim = round::evaluate(
                domain,
                WireFormat::Compressed,
                &sent,
                &state.claim,
                challenge,
            )
            .ok_or(ProofDecodeError::ProofShape)?;
            state.point.push(challenge);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
