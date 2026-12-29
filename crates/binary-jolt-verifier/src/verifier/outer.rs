//! Batch `spartan.outer`: the lane relation, with the sparse, auxiliary and
//! product members hosted in its tail rounds.

use crate::{
    bitz::{
        auxiliary::reduce::{AuxDraw, AuxHost},
        sparse::{EndpointValues, MemberShape, SparseGeometry, SparseHost, SparseMember},
    },
    domain::{StageDomain, Sum},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    grinding::StreamPhases,
    proof::stream::{Channel, Source},
    stages::{
        engine::{self, Batch, Evidence, Instance, Members, Verified, Wire},
        hosted::{
            gf::{self, ProductHost},
            Fields,
        },
        reduce::cycles::columns::PARTIALS,
        spartan::lane::{
            spartan_outer::EQ_TAU,
            verify::{self, LaneValues},
            SpartanLaneBatchChallenges, SpartanLaneBatchInputPoints, SpartanLaneBatchOutputPoints,
            SpartanLaneBatchSumchecks, SpartanOuterOutputClaims,
        },
        wire::{Part, Plan},
    },
};
use binary_jolt_arith::family::capacity::{RecordEntries, Reservations};
use binary_jolt_arith::FamilyKind;
use binary_jolt_transcript::event::Action;
use jolt_field::F128;
use jolt_sumcheck::BatchPrelude;
use jolt_transcript::FieldTranscript;
use jolt_verifier::stages::relations::ConcreteSumcheck;

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// The groups `spartan.outer` hosts, in member order: the sparse members,
/// the auxiliary member when an auxiliary commitment exists, and one product
/// member per product family with records.
pub struct OuterShape<'s, V> {
    pub sparse: &'s [SparseMember<V>],
    pub auxiliary: Option<&'s AuxDraw<'s, V>>,
    pub records: &'s Reservations,
}

/// The outer batch after its draws, with its hosted groups.
pub struct Outer<'s, V> {
    batch: SpartanLaneBatchSumchecks<F128>,
    challenges: SpartanLaneBatchChallenges<F128>,
    input_points: SpartanLaneBatchInputPoints<F128>,
    shape: OuterShape<'s, V>,
    /// Each product family with its own point and its degrees.
    products: Vec<(FamilyKind, Vec<F128>, Vec<usize>)>,
}

/// The native triple, and every hosted member's fields in member order.
pub struct OuterOutputs<V> {
    pub claims: SpartanOuterOutputClaims<V>,
    pub hosted: Vec<Vec<V>>,
}

impl<V> Fields<V> for OuterOutputs<V> {
    fn fields(&self, member: usize) -> Option<&[V]> {
        self.hosted.get(member).map(Vec::as_slice)
    }
}

impl<'s, V: Clone> Outer<'s, V> {
    /// Draws the outer and product points, then the batch challenges.
    pub fn draw<'a, S: Source<'a>, T: FieldTranscript<F128>>(
        log_T: usize,
        shape: OuterShape<'s, V>,
        channel: &mut Channel<'a, S, T>,
        phases: &mut StreamPhases,
    ) -> Read<Self> {
        let rounds = gf::rounds(shape.records)
            .map(|(_, n)| n)
            .collect::<Vec<_>>();
        let (batch, taus) = phases.with(
            &mut channel.stream,
            &mut channel.transcript,
            |transcript, vectors| verify::draw_outer(log_T, &rounds, transcript, vectors),
        )?;
        let challenges = batch.draw_challenges(&mut channel.transcript)?;
        Self::new(batch, challenges, taus, shape)
    }

    /// The batch with its drawn challenges and product points.
    pub fn new(
        batch: SpartanLaneBatchSumchecks<F128>,
        challenges: SpartanLaneBatchChallenges<F128>,
        taus: Vec<Vec<F128>>,
        shape: OuterShape<'s, V>,
    ) -> Read<Self> {
        let families = gf::rounds(shape.records).collect::<Vec<_>>();
        if families.len() != taus.len() {
            return Err(ProofDecodeError::ProofShape.into());
        }
        let products = families
            .into_iter()
            .zip(taus)
            .map(|((family, rounds), tau)| (family, tau, gf::degrees(rounds)))
            .collect();
        Ok(Self {
            input_points: batch.empty_input_points(),
            batch,
            challenges,
            shape,
            products,
        })
    }

    fn hosted_widths(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        let sparse = self.shape.sparse.iter();
        sparse
            .map(|member| member.endpoint_shape().values().len())
            .chain(self.shape.auxiliary.map(|_| PARTIALS))
            .chain(self.products.iter().map(|_| 4))
    }
}

/// Verifies `spartan.outer` from the stream. The caller registers the
/// hosted endpoints with the checked fields.
pub fn verify_outer_stream<'a, 's, S: Source<'a>, T: FieldTranscript<F128>, D: StageDomain>(
    log_T: usize,
    shape: OuterShape<'s, D::Value>,
    channel: &mut Channel<'a, S, T>,
    phases: &mut StreamPhases,
    domain: &mut D,
) -> Read<Verified<Outer<'s, D::Value>, D>> {
    let outer = Outer::draw(log_T, shape, channel, phases)?;
    let checked = engine::verify(Instance::new(&outer)?, channel, domain)?;
    Ok(checked)
}

/// A hosted member of `spartan.outer` as the statement fixes it: a sparse
/// member's shape, the auxiliary member's degrees, or a product family's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OuterMember {
    Sparse(MemberShape),
    Auxiliary(Vec<usize>),
    Product(FamilyKind, Vec<usize>),
}

impl OuterMember {
    /// The member's degrees and output width, which are what the plan reads.
    pub fn window(&self) -> (&[usize], usize) {
        match self {
            Self::Sparse(shape) => (shape.degrees(), shape.endpoint().values().len()),
            Self::Auxiliary(degrees) => (degrees, PARTIALS),
            Self::Product(_, degrees) => (degrees, 4),
        }
    }
}

/// The hosted members of `spartan.outer` by group in member order: sparse,
/// auxiliary, products. The statement fixes them, so the prover checks its
/// queues against them before the batch.
pub type OuterGroups = [Vec<OuterMember>; 3];

/// The hosted groups of a statement with this sparse geometry and records.
pub fn outer_groups(sparse: Option<&SparseGeometry>, records: &RecordEntries) -> OuterGroups {
    let members = sparse.map_or(&[][..], SparseGeometry::members);
    let degrees = sparse.into_iter().flat_map(SparseGeometry::degrees);
    [
        members.iter().cloned().map(OuterMember::Sparse).collect(),
        (degrees.skip(members.len()))
            .map(|degrees| OuterMember::Auxiliary(degrees.to_vec()))
            .collect(),
        (gf::rounds(records))
            .map(|(family, rounds)| OuterMember::Product(family, gf::degrees(rounds)))
            .collect(),
    ]
}

/// The plan of `spartan.outer` over hosted members of these degrees and
/// output widths, in member order, which the prover's recorders walk.
pub fn outer_plan<'m>(
    batch: &SpartanLaneBatchSumchecks<F128>,
    members: impl Iterator<Item = (&'m [usize], usize)> + Clone,
) -> Read<Plan> {
    let degrees = members
        .clone()
        .map(|(degrees, _)| degrees)
        .collect::<Vec<_>>();
    let parts = parts(members.map(|(_, width)| width))?;
    engine::plan("spartan.outer", &batch.geometry()?, &degrees, parts)
}

fn parts(widths: impl Iterator<Item = usize> + Clone) -> Read<(Part, Part)> {
    let skips = [(Action::Skip, 1), (Action::Skip, widths.clone().count())];
    let events = skips.into_iter().filter(|&(_, width)| width != 0).collect();
    let inputs = Part {
        reads: Vec::new(),
        events,
    };
    let mut outputs = Part {
        reads: std::iter::once(3).chain(widths).collect(),
        events: Vec::new(),
    };
    let width = outputs.width().ok_or(ProofDecodeError::Length)?;
    outputs.events.push((Action::Send, width));
    Ok((inputs, outputs))
}

impl<D: StageDomain> Batch<D> for Outer<'_, D::Value> {
    const STAGE: &'static str = "spartan.outer";
    type Inputs = ();
    type Points = SpartanLaneBatchOutputPoints<F128>;
    type Outputs = OuterOutputs<D::Value>;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        Ok(self.batch.geometry()?)
    }

    fn parts(&self) -> Read<(Part, Part)> {
        parts(self.hosted_widths())
    }

    fn hosted(&self) -> Read<Members<'_, Self, D>> {
        let mut hosted: Members<'_, Self, D> = Vec::with_capacity(self.hosted_widths().count());
        for member in self.shape.sparse {
            let index = hosted.len();
            hosted.push(Box::new(SparseHost { member, index }));
        }
        if let Some(draw) = self.shape.auxiliary {
            let index = hosted.len();
            hosted.push(Box::new(AuxHost { draw, index }));
        }
        for (_, tau, degrees) in &self.products {
            let index = hosted.len();
            hosted.push(Box::new(ProductHost {
                tau,
                degrees,
                index,
            }));
        }
        Ok(hosted)
    }

    fn inputs<E: Evidence<D>>(&self, wire: &mut Wire<'_, D, E>) -> Read<((), Vec<D::Value>)> {
        let outer = &self.batch.spartan_outer;
        let claim = outer.input_claim(&Default::default(), &self.challenges.spartan_outer)?;
        Ok(((), vec![wire.domain().constant(claim)]))
    }

    fn points(&self, native_point: &[F128]) -> Read<Self::Points> {
        Ok(self
            .batch
            .derive_opening_points(native_point, &self.input_points)?)
    }

    #[cfg_attr(
        not(all(feature = "test-utils", not(target_os = "zkvm"))),
        expect(
            unused_variables,
            reason = "only the opening recorder reads the points"
        )
    )]
    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        &(): &(),
        points: &Self::Points,
    ) -> Read<OuterOutputs<D::Value>> {
        let [az, bz, cz]: [F128; 3] = wire
            .read(3)?
            .try_into()
            .map_err(|_| ProofDecodeError::Length)?;
        let encoded = verify::expand(&LaneValues { az, bz, cz });
        self.batch.validate_aliases(&encoded)?;
        record!(openings(&encoded, points));
        let [az, bz, cz] = wire.decode_array()?;
        let mut hosted = Vec::with_capacity(self.hosted_widths().count());
        for (index, width) in self.hosted_widths().enumerate() {
            let fields = wire.read(width)?;
            if let Some(member) = self.shape.sparse.get(index) {
                let _: EndpointValues = member.endpoint_shape().from_values(fields)?;
            }
            hosted.push(wire.decode(width)?);
        }
        Ok(OuterOutputs {
            claims: SpartanOuterOutputClaims { az, bz, cz },
            hosted,
        })
    }

    fn native_terminal(
        &self,
        outputs: &OuterOutputs<D::Value>,
        points: &Self::Points,
        domain: &mut D,
    ) -> Read<Vec<Sum<D::Value>>> {
        let weight = self.batch.spartan_outer.derive_output_term(
            &EQ_TAU,
            &self.input_points.spartan_outer,
            &points.spartan_outer,
            &self.challenges.spartan_outer,
        )?;
        let claims = &outputs.claims;
        let mut term = Sum::new(claims.cz.clone());
        term.add_product(domain, claims.az.clone(), claims.bz.clone())?;
        let term = term.scale(domain, weight);
        domain.record_scalar("claim.output", &term.affine);
        Ok(vec![term])
    }
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "fixed seven-round zero relation")]
mod tests {
    use super::*;
    use crate::{
        grinding::{GroupKind, PhaseGroups, PhaseSite, PhaseTable, PlannedPhase, VectorProver},
        proof::stream::Stream,
        transcript::{recorded_fixture, RecordedTranscript},
    };
    use binary_jolt_transcript::sumcheck::append_scheduled_round;
    use jolt_sumcheck::grind_round;
    use jolt_transcript::{ClaimDomain, ClaimMismatch, ClearDomain, Transcript};
    use std::cell::Cell;

    fn outer_proof(a: F128) -> (Vec<PlannedPhase>, Vec<u8>, RecordedTranscript) {
        let mut phase = PhaseGroups::new(PhaseSite::F2);
        phase.push(GroupKind::Point { len: 7 }, 0);
        let plan = PhaseTable::for_phases([phase]).unwrap().planned_phases();
        let mut prover = recorded_fixture(b"outer-stream");
        let mut vectors = VectorProver::for_statement(plan.clone());
        let mut bytes = Vec::new();
        let batch = verify::from_log_T(
            1,
            &mut prover,
            &mut vectors.writing(|word| bytes.extend(word.to_le_bytes())),
        )
        .unwrap();
        let _challenges = batch.draw_challenges(&mut prover).unwrap();
        let zero = F128::default();
        let _weight = prover.challenge().unwrap();
        for round in 0..7 {
            bytes.extend([0; 48]);
            append_scheduled_round(&mut prover, &[zero; 3]);
            let mut nonces = Vec::new();
            grind_round::<F128, _>(3, round, &mut nonces, &mut prover).unwrap();
            for nonce in nonces {
                bytes.extend(nonce.to_le_bytes());
            }
            let _challenge = prover.challenge().unwrap();
        }
        for value in [a, a, a * a] {
            bytes.extend(value.to_raw().to_le_bytes());
            prover.append(&value);
        }
        (plan, bytes, prover)
    }

    /// A value with no extraction, arithmetic or equality outside its domain.
    #[derive(Clone)]
    struct Value(F128);

    #[derive(Default, Debug, PartialEq)]
    struct Counts {
        reads: usize,
        affine: Cell<usize>,
        products: usize,
        checks: usize,
    }

    impl ClaimDomain<F128> for Counts {
        type Value = Value;
        type Error = ClaimMismatch;
        fn constant(&self, x: F128) -> Value {
            self.affine.update(|n| n + 1);
            Value(x)
        }
        fn add(&self, x: &Value, y: &Value) -> Value {
            self.constant(x.0 + y.0)
        }
        fn scale(&self, x: &Value, y: F128) -> Value {
            self.constant(x.0 * y)
        }
        fn define_auxiliary(&mut self, x: Value) -> Result<Value, ClaimMismatch> {
            self.affine.update(|n| n + 1);
            Ok(x)
        }
        fn product(&mut self, x: Value, y: Value) -> Result<Value, ClaimMismatch> {
            self.products += 1;
            Ok(Value(x.0 * y.0))
        }
        fn products_into(
            &mut self,
            first: (Value, Value),
            rest: Vec<(Value, Value)>,
            target: Value,
        ) -> Result<(), ClaimMismatch> {
            let mut total = target.0;
            for (x, y) in std::iter::once(first).chain(rest) {
                total += self.product(x, y)?.0;
            }
            self.check_zero(Value(total))
        }
        fn check_zero(&mut self, value: Value) -> Result<(), ClaimMismatch> {
            self.checks += 1;
            ClearDomain.check_zero(value.0)
        }
    }

    impl StageDomain for Counts {
        fn private(&mut self, wire: F128) -> Result<Value, BinaryJoltVerifierError> {
            self.reads += 1;
            Ok(Value(wire))
        }
        fn error(
            _: ClaimMismatch,
            mismatch: impl FnOnce() -> BinaryJoltVerifierError,
        ) -> BinaryJoltVerifierError {
            mismatch()
        }
    }

    // keep: (c) private lane values cannot change the outer read or operation counts
    #[test]
    fn outer_work_depends_only_on_shape() {
        let count = |a| {
            let (plan, bytes, prover) = outer_proof(a);
            let mut channel = Channel {
                stream: Stream::new(&bytes, 48),
                transcript: recorded_fixture(b"outer-stream"),
            };
            let mut phases = StreamPhases::new(plan);
            let mut counts = Counts::default();
            let shape = OuterShape {
                sparse: &[],
                auxiliary: None,
                records: &RecordEntries::default(),
            };
            let output =
                verify_outer_stream(1, shape, &mut channel, &mut phases, &mut counts).unwrap();
            phases.finish().unwrap();
            channel.stream.finish().unwrap();
            assert_eq!(channel.transcript.events(), prover.events());
            assert_eq!(output.outputs.claims.az.0, a);
            assert_eq!((counts.reads, counts.products, counts.checks), (24, 1, 1));
            counts
        };
        assert_eq!(count(F128::default()), count(F128::from_raw(17)));
    }

    // keep: (d) F2, coefficients, round grinds and single-field output absorbs share one cursor
    #[test]
    fn outer_stream_replays_zero_relation() {
        let zero = F128::default();
        let (plan, mut bytes, prover) = outer_proof(zero);
        let read = |bytes: &[u8]| {
            let mut channel = Channel {
                stream: Stream::new(bytes, 48),
                transcript: recorded_fixture(b"outer-stream"),
            };
            let mut phases = StreamPhases::new(plan.clone());
            let shape = OuterShape {
                sparse: &[],
                auxiliary: None,
                records: &RecordEntries::default(),
            };
            let output =
                verify_outer_stream(1, shape, &mut channel, &mut phases, &mut ClearDomain)?;
            phases.finish()?;
            channel.stream.finish()?;
            assert_eq!(output.outputs.claims.az, zero);
            assert_eq!(channel.transcript.events(), prover.events());
            Ok::<_, BinaryJoltVerifierError>(())
        };
        read(&bytes).unwrap();
        let _ = bytes.pop();
        assert!(matches!(read(&bytes), Err(BinaryJoltVerifierError::Wire {
            at, error: ProofDecodeError::Truncated
        }) if at == bytes.len() + 1));
    }
}
