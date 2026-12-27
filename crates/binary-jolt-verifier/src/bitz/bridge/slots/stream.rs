//! The slot batch on the engine, in prefix mode when the bridge registered
//! gathers: the five native router folds and the gathers share one reduction.

use super::{error, SlotsShape, GATHER_DEGREES, STAGE};
use crate::{
    bitz::bridge::{claims::SourceGather, weights::WORD_BITS},
    commitment::BitsCommitmentScheme,
    domain::{affine, cell, StageDomain, Sum},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    ids::{OpeningId, RelationId, VirtualPolynomial},
    proof::stream::{Channel, Source},
    stages::{
        engine::{self, Batch, Checked, Evidence, Instance, Mode, Wire},
        memory::read::ports::RamMemoryRead,
        router::slots::{
            verify::{lane_inputs, output_point, slot_batch, Output, OutputClaims},
            RouterShortChallenges, RouterShortLaneInputClaims, RouterShortOutputClaims,
            RouterSlotsBatchOutputClaims, RouterSlotsBatchOutputPoints, RouterSlotsBatchSumchecks,
        },
        spartan::lane::{SpartanLaneBatchOutputPoints, SpartanOuterOutputClaims},
        wire::{Part, Plan},
    },
    statement::CheckedInputs,
    verifier::PrefixContinuation,
};
use binary_jolt_transcript::event::Action;
use jolt_field::F128;
use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_sumcheck::BatchPrelude;
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::{stages::relations::ConcreteSumcheck, VerifierError};

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// The prepared slot batch. The plan follows `shape`; `gathers` are the
/// registered gathers in shape order.
pub struct Slots<'a, V> {
    pub batch: &'a RouterSlotsBatchSumchecks<F128>,
    pub inputs: RouterShortLaneInputClaims<V>,
    pub challenges: RouterShortChallenges<F128>,
    pub shape: &'a SlotsShape,
    pub gathers: &'a [SourceGather<V>],
}

/// The batch's plan and mode for `shape`, from public data alone.
pub fn plan(batch: &RouterSlotsBatchSumchecks<F128>, shape: &SlotsShape) -> Read<(Plan, Mode)> {
    let slots = Slots {
        batch,
        inputs: RouterShortLaneInputClaims::default(),
        challenges: RouterShortChallenges {
            lane_a: F128::default(),
            lane_b: F128::default(),
        },
        shape,
        gathers: &[],
    };
    let mode = <Slots<'_, F128> as Batch<ClearDomain>>::mode(&slots);
    let plan = Instance::<_, ClearDomain>::new(&slots)?.plan().clone();
    Ok((plan, mode))
}

impl<D: StageDomain> Batch<D> for Slots<'_, D::Value> {
    const STAGE: &'static str = STAGE;
    type Inputs = ();
    type Points = RouterSlotsBatchOutputPoints<F128>;
    type Outputs = RouterShortOutputClaims<D::Value>;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        Ok(self.batch.geometry()?)
    }

    /// The native input and the gathers are derived; the five folds are sent.
    fn parts(&self) -> Read<(Part, Part)> {
        let gathers = self.shape.gathers();
        let mut events = vec![(Action::Skip, 1)];
        if gathers != 0 {
            events.push((Action::Skip, gathers));
        }
        let inputs = Part {
            reads: Vec::new(),
            events,
        };
        let outputs = Part {
            reads: vec![5],
            events: vec![(Action::Send, 5)],
        };
        Ok((inputs, outputs))
    }

    fn mode(&self) -> Mode {
        match self.shape.gathers() {
            0 => Mode::Ordinary,
            members => Mode::Prefix {
                shape: self.shape.exit,
                members,
                degrees: &GATHER_DEGREES,
            },
        }
    }

    fn gathers(&self, (): &()) -> Read<Vec<D::Value>> {
        Ok(self.gathers.iter().map(|g| g.value.clone()).collect())
    }

    fn inputs<E: Evidence<D>>(&self, wire: &mut Wire<'_, D, E>) -> Read<((), Vec<D::Value>)> {
        let (member, challenges, inputs) =
            (&self.batch.router_short, &self.challenges, &self.inputs);
        record!(scalar("lane_a", challenges.lane_a));
        record!(scalar("lane_b", challenges.lane_b));
        let outer = |id: &OpeningId| {
            [
                (VirtualPolynomial::Az, &inputs.az),
                (VirtualPolynomial::Bz, &inputs.bz),
                (VirtualPolynomial::Cz, &inputs.cz),
            ]
            .into_iter()
            .find_map(|(polynomial, value)| {
                (*id == OpeningId::virtual_polynomial(polynomial, RelationId::SpartanOuter))
                    .then(|| value.clone())
            })
        };
        let expression = member.symbolic().input_expression();
        let input = affine(wire.domain(), &expression, outer, challenges, |id| {
            member.derive_input_term(id, challenges)
        })?;
        Ok(((), vec![input]))
    }

    fn points(&self, native_point: &[F128]) -> Read<Self::Points> {
        let inputs = self.batch.input_points();
        Ok(self.batch.derive_opening_points(native_point, &inputs)?)
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        (): &(),
        _points: &Self::Points,
    ) -> Read<Self::Outputs> {
        let fields: [F128; 5] = wire
            .read(5)?
            .try_into()
            .map_err(|_| ProofDecodeError::ProofShape)?;
        let encoded = RouterSlotsBatchOutputClaims {
            router_short: fields.into(),
        };
        self.batch.validate_output_claims(&encoded)?;
        self.batch.validate_aliases(&encoded)?;
        record!(openings(&encoded, _points));
        Ok(wire.decode_array::<5>()?.into())
    }

    fn native_terminal(
        &self,
        values: &Self::Outputs,
        points: &Self::Points,
        domain: &mut D,
    ) -> Read<Vec<Sum<D::Value>>> {
        let (member, challenges) = (&self.batch.router_short, &self.challenges);
        let inputs = member.input_points();
        let expression = member.symbolic().output_expression();
        let term = affine(
            domain,
            &expression,
            |id| cell(values, id),
            challenges,
            |id| member.derive_output_term(id, &inputs, &points.router_short, challenges),
        )?;
        domain.record_scalar("claim.output", &term);
        Ok(vec![Sum::new(term)])
    }

    fn mismatch(&self) -> BinaryJoltVerifierError {
        if self.shape.gathers() == 0 {
            VerifierError::StageClaimOutputMismatch { stage: 3 }.into()
        } else {
            error("the reduced claim disagrees with the native outputs".to_owned()).into()
        }
    }
}

/// The short point, the five folds and, with gathers, the continuation that
/// `router.cycles` consumes.
pub type Verified<V> = (
    Vec<F128>,
    RouterShortOutputClaims<V>,
    Option<PrefixContinuation<V>>,
);

/// Verifies `router.slots` from the outer lane values and the registered
/// gathers in `shape` order.
pub fn verify_stream<'a, B: BitsCommitmentScheme, S: Source<'a>, T: FieldTranscript<F128>, D>(
    checked: &CheckedInputs<'_, B>,
    channel: &mut Channel<'a, S, T>,
    outer: &SpartanOuterOutputClaims<D::Value>,
    points: &SpartanLaneBatchOutputPoints<F128>,
    shape: &SlotsShape,
    gathers: &[SourceGather<D::Value>],
    domain: &mut D,
) -> Read<Verified<D::Value>>
where
    D: StageDomain,
{
    let batch = checked
        .preprocessing()
        .route_tensors(checked.layout(), checked.families().has_straddle_load())
        .and_then(|routes| slot_batch(checked, points, routes))
        .map_err(|source| error(source.to_string()))?;
    if !shape.admits(gathers) {
        return Err(ProofDecodeError::ProofShape.into());
    }
    let challenges = batch.draw_challenges(&mut channel.transcript)?.router_short;
    let slots = Slots {
        batch: &batch,
        inputs: lane_inputs(outer),
        challenges,
        shape,
        gathers,
    };
    let verified = engine::verify(Instance::new(&slots)?, channel, domain)?;
    let zero = domain.constant(F128::default());
    finish(verified, shape, zero)
}

/// Checks that the prefix ends at the native word-bit point and packages it.
fn finish<V: Clone>(
    checked: Checked<(), RouterShortOutputClaims<V>, RouterSlotsBatchOutputPoints<F128>, V>,
    shape: &SlotsShape,
    zero: V,
) -> Read<Verified<V>> {
    let x = output_point(&checked.points).map_err(|source| error(source.to_string()))?;
    let prefix = match checked.prefix {
        None => None,
        Some(prefix) => {
            let r_bit =
                (checked.batch_point.get(..WORD_BITS)).ok_or(ProofDecodeError::ProofShape)?;
            if x.get(..WORD_BITS) != Some(r_bit) {
                let reason = "the prefix endpoint is not the native word-bit point";
                return Err(error(reason.to_owned()).into());
            }
            Some(PrefixContinuation::new(shape, r_bit.to_vec(), prefix, zero))
        }
    };
    Ok((x, checked.outputs, prefix))
}

/// The output, whose RAM target is the port exit's memory field.
pub fn output<V: Clone>(
    (x, claims, prefix): Verified<V>,
    zero: V,
) -> (Output<V>, Option<PrefixContinuation<V>>) {
    let memory = prefix.as_ref().and_then(|p| p.port_exit.memory.clone());
    let output = Output {
        x,
        claims: OutputClaims {
            router_short: claims,
        },
        memory: memory.map(|target| RamMemoryRead {
            fold: zero,
            target,
            words: Vec::new(),
        }),
    };
    (output, prefix)
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "fixed lane shape and honest zero rounds"
)]
mod tests {
    use super::*;
    use crate::{
        bitz::bridge::{claims::SourceId, weights::Omega},
        proof::stream::Stream,
        public::routes::{RouteTensors, SHORT_VARIABLES},
        stages::router::slots::RouterSlotsBatchInputClaims,
        transcript::recorded_fixture,
    };
    use binary_jolt_arith::{Configuration, Layout, LANE_ROW_VARIABLES};
    use binary_jolt_transcript::sumcheck::append_scheduled_round;
    use jolt_sumcheck::grind_round;
    use jolt_transcript::{ClearDomain, Transcript};
    use jolt_verifier::stages::relations::ConcreteSumcheck;
    use std::sync::Arc;

    // keep: (d) the shared exit interrupts the rounds once, only with active gathers
    #[test]
    fn router_slots_stream_binds_gathers_and_port_exit_once() {
        let zero = F128::default();
        let layout = Layout::new_with_configuration(4, 5, 1 << 31, Configuration::RV64I).unwrap();
        let routes = Arc::new(RouteTensors::lane(&layout, false).unwrap());
        for (count, providers) in [(0, 0), (1, 0), (2, 2)] {
            let batch = RouterSlotsBatchSumchecks::new(
                vec![zero; LANE_ROW_VARIABLES],
                vec![zero],
                Arc::clone(&routes),
                &layout,
            )
            .unwrap();
            let mut prover = recorded_fixture(b"slots-stream");
            let challenges = batch.draw_challenges(&mut prover).unwrap();
            let mut claims = RouterSlotsBatchInputClaims {
                router_short: Default::default(),
            };
            claims.router_short.cz = batch
                .router_short
                .input_claim(&claims.router_short, &challenges.router_short)
                .unwrap();
            let _coefficient = prover.challenge().unwrap();
            let gathers = [SourceId::RamPre, SourceId::RamPost]
                .into_iter()
                .take(count)
                .map(|source| SourceGather {
                    source,
                    omega: Omega::default(),
                    value: zero,
                })
                .collect::<Vec<_>>();
            let alphas = if count == 0 {
                Vec::new()
            } else {
                vec![prover.challenge().unwrap(); count]
            };
            let mut bytes = Vec::new();
            let mut point = Vec::new();
            let memory = F128::from_raw(13);
            let deltas = [F128::from_raw(23), F128::from_raw(47)];
            for round in 0..SHORT_VARIABLES {
                if round == WORD_BITS && count != 0 {
                    for field in [zero, memory, deltas[0], deltas[1]]
                        .into_iter()
                        .take(if providers == 0 { 1 } else { 4 })
                    {
                        bytes.extend(field.to_raw().to_le_bytes());
                        prover.append(&field);
                    }
                }
                bytes.extend([0; 32]);
                append_scheduled_round(&mut prover, &[zero; 2]);
                let mut nonces = Vec::new();
                grind_round::<F128, _>(2, round, &mut nonces, &mut prover).unwrap();
                for nonce in nonces {
                    bytes.extend(nonce.to_le_bytes());
                }
                point.push(prover.challenge().unwrap());
            }
            for _ in 0..5 {
                bytes.extend([0; 16]);
                prover.append(&zero);
            }
            let mut channel = Channel {
                stream: Stream::new(&bytes, 72),
                transcript: recorded_fixture(b"slots-stream"),
            };
            let challenges = batch.draw_challenges(&mut channel.transcript).unwrap();
            let shape = SlotsShape {
                bigint: count,
                exit: providers.into(),
                ..SlotsShape::default()
            };
            let slots = Slots {
                batch: &batch,
                inputs: claims.router_short,
                challenges: challenges.router_short,
                shape: &shape,
                gathers: &gathers,
            };
            let instance = Instance::new(&slots).unwrap();
            let verified = engine::verify(instance, &mut channel, &mut ClearDomain).unwrap();
            let (output, prefix) = output(finish(verified, &shape, zero).unwrap(), zero);
            channel.stream.finish().unwrap();
            assert_eq!(channel.transcript.events(), prover.events());
            assert_eq!(output.x, point);
            assert_eq!(
                output.memory.map(|m| m.target),
                (providers != 0).then_some(memory)
            );
            assert_eq!(prefix.is_some(), count != 0);
            if let Some(prefix) = prefix {
                let bigint = prefix.bigint.unwrap();
                assert_eq!(bigint.alphas, alphas);
                assert_eq!(prefix.residual, zero);
                assert_eq!(bigint.r_bit, point.split_at(WORD_BITS).0);
                assert_eq!(prefix.port_exit.deltas, deltas.split_at(providers).0);
            }
        }
    }
}
