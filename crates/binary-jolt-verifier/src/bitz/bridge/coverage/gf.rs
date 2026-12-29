//! Binary product membership, coverage and committed word openings.

use super::{
    failure, BinaryJoltVerifierError, FieldTranscript, Fields128, GrindingError, GroupKind,
    MirrorCoefficients, Omega, PhaseGroups, PhaseSite, RouterCycleValues, SourceGather,
    TensorClaim, VectorChallenges, VerifierError, F128,
};
use crate::bitz::bridge::gf::{register_with, sources, SOURCES, ZBC_SOURCES};
use crate::domain::StageDomain;
use crate::stages::hosted::gf::ProductEndpoint;
use crate::stages::link::binary::{
    self,
    gf::{packed_claim, RecordReduction as ProductReduction},
    BinaryRecordShape,
};
use crate::statement::FamilyDescriptor;
use binary_jolt_arith::family::capacity::{Declared, RecordEntries};
use binary_jolt_arith::FamilyKind;

pub struct RegisteredProduct<V = F128> {
    gathers: Vec<SourceGather<V>>,
    family: FamilyKind,
    point: Vec<F128>,
    high: V,
    live: usize,
}

impl<V> RegisteredProduct<V> {
    pub fn family(&self) -> FamilyKind {
        self.family
    }

    pub fn rounds(&self) -> usize {
        self.point.len()
    }
    pub fn live(&self) -> usize {
        self.live
    }
    pub fn gathers(&self) -> &[SourceGather<V>] {
        &self.gathers
    }
}

pub(crate) fn gf_record_phase(shape: &BinaryRecordShape) -> PhaseGroups {
    let mut phase = PhaseGroups::new(PhaseSite::BinaryRecords);
    phase.push(
        GroupKind::Linear {
            len: if shape.is_gf() {
                SOURCES.len() + 2
            } else {
                ZBC_SOURCES.len() + 1
            },
        },
        0,
    );
    phase.push(
        GroupKind::Point {
            len: shape.rounds(),
        },
        0,
    );
    phase.push(
        GroupKind::Linear {
            len: MirrorCoefficients::draws(shape.pointer()),
        },
        0,
    );
    phase
}

impl<V: Clone> RegisteredProduct<V> {
    pub fn register<T: FieldTranscript<F128>, D: StageDomain<Value = V>, E: Declared>(
        domain: &D,
        records: &RecordEntries<E>,
        endpoint: &ProductEndpoint<V>,
        (transcript, vectors): (&mut T, &mut impl VectorChallenges<T>),
    ) -> Result<Self, BinaryJoltVerifierError> {
        let (tau, coefficients) = vectors.phase(transcript, PhaseSite::BinaryGather, |draws| {
            let point = draws.point_scalars(endpoint.point.len())?;
            Ok::<_, GrindingError>((point, draws.gather_lambdas::<5>()?))
        })?;
        let mut coefficients = coefficients.into_iter();
        let [a, b, p, high] = &endpoint.values;
        let family = endpoint.family;
        let values = [a, b, p].map(V::clone);
        let gathers = register_with(
            domain,
            family,
            records,
            &endpoint.point,
            values,
            &tau,
            || {
                coefficients
                    .next()
                    .ok_or_else(|| failure("missing product coefficient"))
            },
        )?;
        if !gathers
            .iter()
            .map(|g| g.source)
            .eq(sources(family).iter().copied())
        {
            return Err(failure("binary product gather source order").into());
        }
        let live = records
            .class_tiles(family)
            .map_err(|e| failure(e.to_string()))?
            .live() as usize;
        Ok(Self {
            gathers,
            family,
            point: endpoint.point.clone(),
            high: high.clone(),
            live,
        })
    }

    /// Binds the `sent` count before checking the remaining families against
    /// the residual of the `count`.
    pub fn residual<D: StageDomain<Value = V>>(
        domain: &D,
        values: &RouterCycleValues<V>,
        (count, sent): (&V, &[F128]),
        transcript: &mut impl FieldTranscript<F128>,
    ) -> Result<RouterCycleValues<V>, VerifierError> {
        transcript.append(&Fields128::new(sent, 1).map_err(|e| failure(e.to_string()))?);
        let mut residual = values.clone();
        let advice = residual
            .advice
            .as_mut()
            .ok_or_else(|| failure("binary product requires advice coverage"))?;
        *advice = domain.add(advice, count);
        Ok(residual)
    }

    pub fn prepare<T: FieldTranscript<F128>, D: StageDomain<Value = V>, E: Declared>(
        &self,
        domain: &mut D,
        families: &FamilyDescriptor,
        records: &RecordEntries<E>,
        (pushed, count, inc_hi): (&[V], &V, Option<&V>),
        points: (&[F128], &[F128], &[F128]),
        (transcript, vectors): (&mut T, &mut impl VectorChallenges<T>),
    ) -> Result<ProductClaims<V>, BinaryJoltVerifierError> {
        let shape = binary::shapes(families)?
            .into_iter()
            .find(|s| s.kind() == self.family().code())
            .ok_or_else(|| failure("missing binary product shape"))?;
        let rects = &families
            .binary()
            .iter()
            .find(|f| f.kind == shape.kind())
            .ok_or_else(|| failure("missing binary product placement"))?
            .rects;
        if pushed.len() != self.gathers.len() {
            return Err(failure("missing binary product weights").into());
        }
        let (coefficients, tau, mirror) =
            vectors.phase(transcript, PhaseSite::BinaryRecords, |draws| {
                Ok::<_, GrindingError>((
                    draws.linear_scalars(pushed.len() + 1 + usize::from(shape.is_gf()))?,
                    draws.point_scalars(shape.rounds())?,
                    draws.linear_scalars(MirrorCoefficients::draws(shape.pointer()))?,
                ))
            })?;
        let (mix, tail) = coefficients
            .split_at_checked(pushed.len())
            .ok_or_else(|| failure("missing product coefficients"))?;
        let (beta, write, mut input) = match *tail {
            [beta, write] if shape.is_gf() => {
                let inc_hi = inc_hi.ok_or_else(|| failure("missing high increment"))?;
                let input = domain.add_scaled(&domain.scale(count, beta), inc_hi, write);
                (beta, write, input)
            }
            [beta] if !shape.is_gf() => (beta, F128::default(), domain.scale(count, beta)),
            _ => return Err(failure("wrong binary record coefficients").into()),
        };
        let mut omega = Omega::default();
        for ((gather, weight), &coefficient) in self.gathers.iter().zip(pushed).zip(mix) {
            omega.add_scaled(coefficient, &gather.omega);
            input = domain.add_scaled(&input, weight, coefficient);
        }
        let high = self.high.clone();
        let packed = packed_claim(domain, &shape, rects, &self.point, high, records)?;
        let record = ProductReduction::new(
            shape,
            rects.clone(),
            self.live,
            points,
            (omega, beta, write),
            input,
            tau,
            &mirror,
        )?;
        Ok(ProductClaims { record, packed })
    }
}

pub struct ProductClaims<V = F128> {
    pub record: ProductReduction<V>,
    packed: TensorClaim<V>,
}

impl<V: Clone> ProductClaims<V> {
    pub fn finish<D: StageDomain<Value = V>>(
        &self,
        domain: &D,
        point: &[F128],
        values: &[V],
    ) -> Result<Vec<TensorClaim<V>>, VerifierError> {
        let mut claims = self.record.claims(domain, point, values)?;
        claims.push(self.packed.clone());
        Ok(claims)
    }
}
