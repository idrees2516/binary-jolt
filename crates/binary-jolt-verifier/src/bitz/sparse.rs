//! Sparse members of the Spartan outer sumcheck.

mod codec;
mod decoder;
mod endpoints;
#[cfg(feature = "test-utils")]
mod projection;
#[cfg(feature = "test-utils")]
pub use projection::SparseRankCosts;
#[cfg(feature = "test-utils")]
pub(crate) use projection::{bridge_schedules, visit_domain_schedules};

pub use decoder::{
    decoder_source, DecoderBitWeights, DecoderCoefficientGroup, DecoderPositionWeights,
    DecoderRecordSupport, DecoderSource, DecoderWeights,
};

use super::auxiliary::{reduce::DEGREE, AuxSource};
use super::bridge::claims::SourceId;
use crate::{
    domain::{StageDomain, Sum},
    error::BinaryJoltVerifierError,
};
use binary_jolt_arith::family::capacity::check_capacity;
use binary_jolt_arith::integer::{Comparison, LessThan, MOpcode};
use jolt_field::{One, Zero, F128};
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;
use std::ops::Range;
use thiserror::Error;

use super::bridge::weights::Omega;
use super::bridge::weights::MAX_TERMS;
use super::leaves::{BoundPiece, PieceClass, PieceWeight, PrimitiveEndpoint, SparseEndpoints};
use super::piop::{Block, ClassKind, IntegerLayout, RecordCounts};
use super::plan::IntegerClass as CatalogClass;
use crate::points::{eq, eq_index};
use crate::stages::{engine::Hosted, hosted::Fields};
use crate::{error::ProofDecodeError, grinding::phase_bits};

pub const PROLOGUE_TAG: &[u8] = b"bitz.sparse.hosted.v1";

#[derive(Debug, Error)]
pub enum SparseError {
    #[error("sparse member dimensions differ from the public layout")]
    Shape,
    #[error("a sparse public weight exceeds its planned geometry")]
    Weight,
    #[error("the sparse transcript rejected a draw or grind")]
    Transcript,
}

/// Endpoint order is L(b), R(b), R(k), D0, D1, K, z, then s_B for signed DIV.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EndpointValues<V = F128> {
    Comparison([V; 7]),
    SignedComparison([V; 8]),
    /// Wbar(t), D0, D1.
    Decoder([V; 3]),
}

impl<V> EndpointValues<V> {
    pub fn values(&self) -> &[V] {
        match self {
            Self::Comparison(v) => v,
            Self::SignedComparison(v) => v,
            Self::Decoder(v) => v,
        }
    }

    /// The seven comparison values `l, r, rk, d0, d1, k, z`, and the sign of
    /// `rs2` for a signed target.
    pub fn comparison_values(
        &self,
        target: LessThan,
    ) -> Result<(&[V; 7], Option<&V>), SparseError> {
        match (self, target) {
            (Self::Comparison(v), LessThan::Divisor) => Ok((v, None)),
            (Self::SignedComparison([v @ .., sign]), LessThan::SignedDivisor) => {
                Ok((v, Some(sign)))
            }
            (Self::Comparison(_) | Self::SignedComparison(_) | Self::Decoder(_), _) => {
                Err(SparseError::Shape)
            }
        }
    }
}

impl EndpointValues {
    pub fn degrees(&self, opcode: MOpcode, log_capacity: usize) -> Vec<usize> {
        let (bits, bit_degree, record_degree) = match self {
            Self::Comparison(_) | Self::SignedComparison(_) => (6, 3, 5),
            Self::Decoder(_) => (opcode.width().bits().ilog2() as usize, 2, 4),
        };
        [
            vec![bit_degree; bits],
            vec![2; 6],
            vec![record_degree; log_capacity],
        ]
        .concat()
    }

    pub fn comparison(values: [F128; 8], target: LessThan) -> Self {
        let [l, r, rk, d0, d1, k, z, _sign] = values;
        match target {
            LessThan::Divisor => Self::Comparison([l, r, rk, d0, d1, k, z]),
            LessThan::SignedDivisor => Self::SignedComparison(values),
        }
    }
}

/// One catalog comparison, including its independently drawn body/target weights.
#[derive(Clone, Debug)]
pub struct ComparisonRelation {
    pub comparison: Comparison,
    pub tau: Vec<F128>,
    pub xi: [F128; 6],
    pub alpha: F128,
    pub beta: F128,
}

/// MLEs of the Boolean tables [b<k] and [b=k], low coordinate first.
fn comparison_indicators(b: &[F128], k: &[F128]) -> (F128, F128) {
    let mut equal = F128::one();
    let mut less = F128::zero();
    for (&b, &k) in b.iter().zip(k).rev() {
        less += equal * (F128::one() + b) * k;
        equal *= F128::one() + b + k;
    }
    (less, equal)
}

/// Weights of the comparison body, output and zero position.
pub fn comparison_factors<T: Copy>(
    [alpha, beta]: [T; 2],
    [body, bit_zero, position_zero]: [T; 3],
    mul: impl Fn(T, T) -> T,
) -> [T; 3] {
    [mul(alpha, body), mul(beta, bit_zero), position_zero]
}

/// Adds one normalized decoder piece to the public input claim.
pub fn decoder_claim<T: Copy>(
    value: T,
    coefficient: T,
    piece: T,
    add: impl Fn(T, T) -> T,
    mul: impl Fn(T, T) -> T,
) -> T {
    add(value, mul(coefficient, piece))
}

impl ComparisonRelation {
    pub fn bind_bits(
        &self,
        b: &[F128],
        position: &[F128],
    ) -> Result<ComparisonCoefficients, SparseError> {
        if b.len() != 6 || position.len() != 6 {
            return Err(SparseError::Shape);
        }
        let (less, equal) = comparison_indicators(b, position);
        let [body, output, position_zero] = comparison_factors(
            [self.alpha, self.beta],
            [
                eq(&self.xi, b).map_err(|_| SparseError::Shape)?,
                eq_index(b, 0).map_err(|_| SparseError::Shape)?,
                eq_index(position, 0).map_err(|_| SparseError::Shape)?,
            ],
            |a, b| a * b,
        );
        Ok(ComparisonCoefficients::from_factors(
            self.comparison.target,
            ComparisonFactors {
                indicators: [less, equal],
                body,
                output,
                position_zero,
            },
        ))
    }

    /// All source factors are separate MLEs; the target is never a free table endpoint.
    pub fn evaluate(
        &self,
        b: &[F128],
        position: &[F128],
        record_equality: F128,
        values: &[F128; 8],
    ) -> Result<F128, SparseError> {
        Ok(self
            .bind_bits(b, position)?
            .evaluate(record_equality, values))
    }
}

/// The less and equal indicators depend on both axes, body and output depend
/// on bits, and the zero indicator depends on position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComparisonFactors {
    pub indicators: [F128; 2],
    pub body: F128,
    pub output: F128,
    pub position_zero: F128,
}

/// Public prefix coefficients, reused for every record pair in a round kernel.
pub struct ComparisonCoefficients {
    target: LessThan,
    factors: ComparisonFactors,
}

impl ComparisonCoefficients {
    /// Evaluates the catalogue target with independently restricted public factors.
    pub fn from_factors(target: LessThan, factors: ComparisonFactors) -> Self {
        Self { target, factors }
    }

    pub fn factors(&self) -> ComparisonFactors {
        self.factors
    }

    pub fn evaluate(&self, record_equality: F128, values: &[F128; 8]) -> F128 {
        let [left, right, right_k, d0, d1, k, z, sign] = *values;
        self.evaluate_selected(
            record_equality,
            &[left, right, right_k, d0, d1, k, z, sign],
            d0 * d1,
            self.factors.position_zero,
        )
    }

    /// Boolean record positions select one remaining suffix. Its folded
    /// indicator mass and the independently summed [k=0] target stay separate.
    pub fn evaluate_selected(
        &self,
        record_equality: F128,
        values: &[F128; 8],
        position_mass: F128,
        zero_mass: F128,
    ) -> F128 {
        let ComparisonFactors {
            indicators: [less, equal],
            body,
            output,
            ..
        } = self.factors;
        comparison_selected(
            self.target == LessThan::SignedDivisor,
            F128::one(),
            [record_equality, position_mass, zero_mass],
            [less, equal, body, output],
            *values,
            |left, right| left + right,
            |left, right| left * right,
        )
    }
}

/// Evaluates the comparison expression with concrete field values or symbolic
/// operands for CUDA code generation. The three masses are record equality,
/// the selected position, and position zero, in that order.
#[inline]
pub fn comparison_selected<T: Copy>(
    signed: bool,
    one: T,
    [record_equality, position_mass, zero_mass]: [T; 3],
    [less, equal, body, output]: [T; 4],
    [left, right, right_k, _, _, k, z, sign]: [T; 8],
    add: impl Fn(T, T) -> T,
    mul: impl Fn(T, T) -> T,
) -> T {
    let difference = add(left, right);
    let nonzero = add(one, z);
    let target = if signed {
        mul(nonzero, add(one, mul(sign, add(one, k))))
    } else {
        nonzero
    };
    let body = mul(
        mul(body, position_mass),
        add(mul(k, add(mul(less, difference), equal)), difference),
    );
    let output = mul(
        output,
        add(mul(mul(position_mass, k), right_k), mul(zero_mass, target)),
    );
    mul(record_equality, add(body, output))
}

#[derive(Clone, Debug)]
pub enum MemberKind {
    Comparison(ComparisonRelation),
    Decoder(DecoderWeights),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MemberBlock {
    opcode: MOpcode,
    records: u64,
    capacity: u32,
    log_capacity: usize,
    offset: u64,
}

impl MemberBlock {
    fn from_block(layout: &IntegerLayout, block: Block) -> Result<Self, SparseError> {
        let opcode = block.opcode().ok_or(SparseError::Shape)?;
        let capacity = layout.class_capacity(CatalogClass::of_opcode(opcode));
        if capacity.checked_sub(1).map(u32::bit_width) != Some(block.log_capacity as u32)
            || block.records > u64::from(capacity)
        {
            return Err(SparseError::Shape);
        }
        Ok(Self {
            opcode,
            capacity,
            records: block.records,
            log_capacity: block.log_capacity,
            offset: block.offset,
        })
    }

    fn into_block(self) -> Block {
        Block {
            kind: ClassKind::M(self.opcode),
            records: self.records,
            log_capacity: self.log_capacity,
            offset: self.offset,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberShape {
    block: MemberBlock,
    degrees: Vec<usize>,
    endpoint: EndpointValues,
}

impl MemberShape {
    fn new(block: MemberBlock, endpoint: EndpointValues) -> Self {
        let degrees = endpoint.degrees(block.opcode, block.log_capacity);
        Self {
            block,
            degrees,
            endpoint,
        }
    }

    pub fn opcode(&self) -> MOpcode {
        self.block.opcode
    }

    pub fn block(&self) -> Block {
        self.block.into_block()
    }

    pub fn degrees(&self) -> &[usize] {
        &self.degrees
    }

    pub fn endpoint(&self) -> &EndpointValues {
        &self.endpoint
    }

    pub fn bit_rounds(&self) -> usize {
        self.degrees.len() - 6 - self.block.log_capacity
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseGeometry {
    members: Vec<MemberShape>,
    draws: Vec<Range<usize>>,
    auxiliary: Option<Vec<usize>>,
    loss: usize,
    coordinates: usize,
}

impl SparseGeometry {
    pub fn members(&self) -> &[MemberShape] {
        &self.members
    }

    pub fn new(
        layout: &IntegerLayout,
        decoder_count: usize,
        auxiliary_variables: Option<usize>,
    ) -> Result<Self, SparseError> {
        let mut loss = usize::from(decoder_count != 0 || auxiliary_variables.is_some());
        let mut coordinates = 0;
        let mut decoder_draws = 0;
        let mut draws = Vec::new();
        let mut members = Vec::new();
        for (opcode, &block) in layout.m_blocks() {
            let block = MemberBlock::from_block(layout, block)?;
            let class = opcode.class();
            if let Some(comparison) = class.comparison() {
                loss = loss.max(block.log_capacity + 7);
                let start = coordinates;
                coordinates += block.log_capacity + 8;
                members.push(MemberShape::new(
                    block,
                    EndpointValues::comparison([F128::zero(); 8], comparison.target),
                ));
                draws.push(start..coordinates);
            }
            if CatalogClass::of_opcode(opcode).descriptor().decoder {
                let start = coordinates;
                // The combined original tensor has one quotient and one gap per decoder.
                if decoder_count != 0 {
                    decoder_draws += 2;
                    coordinates += 2;
                }
                members.push(MemberShape::new(
                    block,
                    EndpointValues::Decoder(Default::default()),
                ));
                draws.push(start..coordinates);
            }
            if class.sign_extension().is_some() {
                loss = loss.max(block.log_capacity + 6);
                coordinates += block.log_capacity + 6;
            }
        }
        if decoder_draws != decoder_count {
            return Err(SparseError::Shape);
        }
        let auxiliary = auxiliary_variables.map(|variables| vec![DEGREE; variables]);
        Ok(Self {
            members,
            draws,
            auxiliary,
            loss,
            coordinates,
        })
    }

    pub(crate) fn bind_counts(&mut self, counts: &RecordCounts) -> Result<(), ProofDecodeError> {
        for member in &mut self.members {
            let records = *counts
                .get(member.block.opcode as usize)
                .ok_or(ProofDecodeError::ProofShape)?;
            check_capacity(
                member.block.capacity,
                u32::try_from(records).map_err(|_| ProofDecodeError::RecordCountBucket)?,
            )
            .map_err(|_| ProofDecodeError::RecordCountBucket)?;
            member.block.records = records;
        }
        Ok(())
    }

    pub fn degrees(&self) -> impl Iterator<Item = &[usize]> {
        self.members
            .iter()
            .map(|member| member.degrees.as_slice())
            .chain(self.auxiliary.iter().map(Vec::as_slice))
    }

    pub fn prologue_loss(&self) -> usize {
        self.loss
    }

    /// The ranges skip sign-extension draws, which have no hosted member.
    pub fn member_draws(&self) -> impl Iterator<Item = (&MemberShape, Range<usize>)> {
        self.members.iter().zip(self.draws.iter().cloned())
    }

    pub fn prologue_draws(&self, auxiliary: Option<&AuxSource>) -> usize {
        self.coordinates + auxiliary.map_or(0, |s| s.layout().tables().len())
    }

    /// The prologue's draws other than the auxiliary coefficients, one per auxiliary claim.
    pub fn sparse_coordinates(&self) -> usize {
        self.coordinates
    }

    pub fn prologue_bits(&self) -> Result<u32, ProofDecodeError> {
        Ok(phase_bits(self.loss as u64)?.map_or(0, |bits| u32::from(bits.get())))
    }
}

#[derive(Clone, Debug)]
pub struct SparseMember<V = F128> {
    shape: MemberShape,
    input_claim: V,
    kind: MemberKind,
}

struct MemberPoint<'a> {
    bit: &'a [F128],
    position: &'a [F128],
    record: &'a [F128],
}

impl<V: Clone> SparseMember<V> {
    pub fn shape(&self) -> &MemberShape {
        &self.shape
    }

    pub fn opcode(&self) -> MOpcode {
        self.shape.opcode()
    }

    pub fn block(&self) -> Block {
        self.shape.block()
    }

    pub fn kind(&self) -> &MemberKind {
        &self.kind
    }

    pub fn degrees(&self) -> &[usize] {
        self.shape.degrees()
    }

    pub fn endpoint_shape(&self) -> &EndpointValues {
        self.shape.endpoint()
    }

    pub fn input_claim(&self) -> V {
        self.input_claim.clone()
    }

    fn points<'a>(&self, point: &'a [F128]) -> Result<MemberPoint<'a>, SparseError> {
        let (bit, rest) = point
            .split_at_checked(self.shape.bit_rounds())
            .ok_or(SparseError::Shape)?;
        let (position, record) = rest.split_at_checked(6).ok_or(SparseError::Shape)?;
        if record.len() != self.shape.block.log_capacity {
            return Err(SparseError::Shape);
        }
        Ok(MemberPoint {
            bit,
            position,
            record,
        })
    }
}

/// A sparse member hosted at `index` among its batch's hosted members.
pub struct SparseHost<'a, V> {
    pub member: &'a SparseMember<V>,
    pub index: usize,
}

impl<V: Clone, D: StageDomain<Value = V>, I, O: Fields<V>> Hosted<D, I, O> for SparseHost<'_, V> {
    fn degrees(&self) -> &[usize] {
        self.member.degrees()
    }

    fn input(&self, _: &I, _: &mut D) -> Result<V, BinaryJoltVerifierError> {
        Ok(self.member.input_claim())
    }

    fn terminal(
        &self,
        outputs: &O,
        point: &[F128],
        domain: &mut D,
    ) -> Result<Option<Sum<V>>, BinaryJoltVerifierError> {
        let fields = outputs
            .fields(self.index)
            .ok_or(ProofDecodeError::ProofShape)?;
        self.member.terminal_in(domain, point, fields).map(Some)
    }
}

fn sparse_failure(error: impl ToString) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "spartan.outer".to_owned(),
        reason: error.to_string(),
    }
}

impl<V: Clone> SparseMember<V> {
    pub fn terminal_in<D: StageDomain<Value = V>>(
        &self,
        domain: &mut D,
        point: &[F128],
        endpoint: &[V],
    ) -> Result<Sum<V>, BinaryJoltVerifierError> {
        let MemberPoint {
            bit,
            position,
            record,
        } = self.points(point).map_err(sparse_failure)?;
        let product = |domain: &mut D, x, y| {
            domain
                .product(x, y)
                .map_err(|e| D::error(e, || sparse_failure(SparseError::Shape).into()))
        };
        let mut sum = Sum::new(domain.constant(F128::zero()));
        match &self.kind {
            MemberKind::Comparison(relation) => {
                let [left, right, right_k, d0, d1, k, z, rest @ ..] = endpoint else {
                    return Err(sparse_failure(SparseError::Shape).into());
                };
                let eq_record =
                    eq(&relation.tau, record).map_err(|_| sparse_failure(SparseError::Shape))?;
                let factors = relation
                    .bind_bits(bit, position)
                    .map_err(sparse_failure)?
                    .factors();
                let [less, equal] = factors.indicators;
                let mass = product(domain, d0.clone(), d1.clone())?;
                let difference = domain.add(left, right);
                let selected =
                    domain.add(&domain.scale(&difference, less), &domain.constant(equal));
                let gated = product(domain, k.clone(), selected)?;
                let body = domain.scale(&domain.add(&gated, &difference), eq_record * factors.body);
                sum.add_product(domain, mass.clone(), body)?;
                let selected_k = product(domain, mass, k.clone())?;
                let output = eq_record * factors.output;
                let right = domain.scale(right_k, output);
                sum.add_product(domain, selected_k, right)?;
                let one = domain.constant(F128::one());
                let nonzero = domain.add(&one, z);
                let scale = output * factors.position_zero;
                match (relation.comparison.target, rest) {
                    (LessThan::Divisor, []) => sum.add_scaled(domain, &nonzero, scale),
                    (LessThan::SignedDivisor, [sign]) => {
                        let complement = domain.add(&one, k);
                        let signed = product(domain, sign.clone(), complement)?;
                        let target = domain.scale(&domain.add(&one, &signed), scale);
                        sum.add_product(domain, nonzero, target)?;
                    }
                    _ => return Err(sparse_failure(SparseError::Shape).into()),
                }
            }
            MemberKind::Decoder(weights) => {
                let [word, d0, d1] = endpoint else {
                    return Err(sparse_failure(SparseError::Shape).into());
                };
                let scale = weights
                    .evaluate(record, bit, position)
                    .map_err(sparse_failure)?;
                let prefix = product(domain, word.clone(), d0.clone())?;
                let digit = domain.scale(d1, scale);
                sum.add_product(domain, prefix, digit)?;
            }
        }
        Ok(sum)
    }
}

#[derive(Clone, Debug)]
pub struct SparsePrologue<V = F128> {
    members: Vec<SparseMember<V>>,
    sign_extensions: Vec<PrimitiveEndpoint<V>>,
}

impl SparsePrologue {
    pub fn verify<'a, T: FieldTranscript<F128>>(
        layout: &IntegerLayout,
        geometry: &SparseGeometry,
        decoder: impl Iterator<Item = &'a BoundPiece> + Clone,
        nonce: Option<u64>,
        transcript: &mut T,
    ) -> Result<Self, SparseError> {
        Self::verify_in(layout, geometry, decoder, nonce, transcript, &ClearDomain)
    }

    pub fn draw<'a, T: FieldTranscript<F128>>(
        layout: &IntegerLayout,
        geometry: &SparseGeometry,
        decoder: impl Iterator<Item = &'a BoundPiece> + Clone,
        transcript: &mut T,
    ) -> Result<Self, SparseError> {
        Self::draw_in(layout, geometry, decoder, transcript, &ClearDomain)
    }
}

impl<V: Clone> SparsePrologue<V> {
    pub fn verify_in<'a, T: FieldTranscript<F128>>(
        layout: &IntegerLayout,
        geometry: &SparseGeometry,
        decoder: impl Iterator<Item = &'a BoundPiece<V>> + Clone,
        nonce: Option<u64>,
        transcript: &mut T,
        domain: &impl StageDomain<Value = V>,
    ) -> Result<Self, SparseError>
    where
        V: 'a,
    {
        let bits = geometry
            .prologue_bits()
            .map_err(|_| SparseError::Transcript)?;
        if nonce.is_some() != (bits != 0) {
            return Err(SparseError::Shape);
        }
        if geometry.prologue_loss() != 0 {
            transcript.append_bytes(PROLOGUE_TAG);
            transcript
                .check_public_grind(bits, nonce)
                .map_err(|_| SparseError::Transcript)?;
        }
        Self::draw_in(layout, geometry, decoder, transcript, domain)
    }

    fn draw_in<'a, T: FieldTranscript<F128>>(
        layout: &IntegerLayout,
        geometry: &SparseGeometry,
        decoder: impl Iterator<Item = &'a BoundPiece<V>> + Clone,
        transcript: &mut T,
        domain: &impl StageDomain<Value = V>,
    ) -> Result<Self, SparseError>
    where
        V: 'a,
    {
        for input in decoder.clone() {
            let opcode = match input.piece.class {
                PieceClass::Quotient(op) | PieceClass::Gap(op) => op,
                PieceClass::Native { .. }
                | PieceClass::Advice(_)
                | PieceClass::BigintAdvice { .. }
                | PieceClass::BigintNative { .. }
                | PieceClass::Auxiliary(_)
                | PieceClass::Pads => return Err(SparseError::Shape),
            };
            let Some((_, block)) = layout.m_blocks().find(|&(op, _)| {
                op == opcode && CatalogClass::of_opcode(opcode).descriptor().decoder
            }) else {
                return Err(SparseError::Shape);
            };
            let PieceWeight::Original(weight) = &input.piece.weight else {
                return Err(SparseError::Weight);
            };
            if !weight.fits(block.log_capacity) || weight.term_count() > MAX_TERMS {
                return Err(SparseError::Weight);
            }
        }
        let mut members = Vec::new();
        let mut shapes = geometry.members.iter();
        let mut sign_extensions = Vec::new();
        for (_, &block) in layout.m_blocks() {
            let block = MemberBlock::from_block(layout, block)?;
            let opcode = block.opcode;
            let class = opcode.class();
            if let Some(&comparison) = class.comparison() {
                let tau = transcript
                    .challenge_vector(block.log_capacity)
                    .map_err(|_| SparseError::Transcript)?;
                let xi = transcript
                    .challenge_vector(6)
                    .map_err(|_| SparseError::Transcript)?
                    .try_into()
                    .map_err(|_| SparseError::Shape)?;
                let relation = ComparisonRelation {
                    comparison,
                    tau,
                    xi,
                    alpha: transcript
                        .challenge()
                        .map_err(|_| SparseError::Transcript)?,
                    beta: transcript
                        .challenge()
                        .map_err(|_| SparseError::Transcript)?,
                };
                members.push(SparseMember {
                    shape: shapes
                        .next()
                        .filter(|shape| shape.block == block)
                        .ok_or(SparseError::Shape)?
                        .clone(),
                    input_claim: domain.constant(F128::zero()),
                    kind: MemberKind::Comparison(relation),
                });
            }
            if CatalogClass::of_opcode(opcode).descriptor().decoder {
                let mut q = Omega::default();
                let mut g = Omega::default();
                let mut value = domain.constant(F128::zero());
                for input in decoder.clone().filter(|input| matches!(input.piece.class, PieceClass::Quotient(op) | PieceClass::Gap(op) if op == opcode)) {
                    let PieceWeight::Original(weight) = &input.piece.weight else { return Err(SparseError::Weight); };
                    let coefficient = transcript.challenge().map_err(|_| SparseError::Transcript)?;
                    value = domain.add(&value, &domain.scale(&input.value, coefficient));
                    match input.piece.class {
                        PieceClass::Quotient(_) => q.add_scaled(coefficient, weight),
                        PieceClass::Gap(_) => g.add_scaled(coefficient, weight),
                        PieceClass::Native { .. }
                        | PieceClass::Advice(_)
                        | PieceClass::BigintAdvice { .. }
                        | PieceClass::BigintNative { .. }
                        | PieceClass::Auxiliary(_)
                | PieceClass::Pads => return Err(SparseError::Shape),
                    }
                }
                members.push(SparseMember {
                    shape: shapes
                        .next()
                        .filter(|shape| shape.block == block)
                        .ok_or(SparseError::Shape)?
                        .clone(),
                    input_claim: value,
                    kind: MemberKind::Decoder(DecoderWeights::new(
                        q,
                        g,
                        class.width().bits() as usize,
                        block.log_capacity,
                    )?),
                });
            }
            if let Some(extension) = class.sign_extension() {
                let tau = transcript
                    .challenge_vector(block.log_capacity)
                    .map_err(|_| SparseError::Transcript)?;
                let xi = transcript
                    .challenge_vector(6)
                    .map_err(|_| SparseError::Transcript)?;
                let zero = domain.constant(F128::zero());
                let extension = (opcode, extension.sign_bit);
                sign_extensions.push(endpoints::sign_extension(extension, &tau, &xi, zero)?);
            }
        }
        if shapes.next().is_some() {
            return Err(SparseError::Shape);
        }
        Ok(Self {
            members,
            sign_extensions,
        })
    }

    pub fn members(&self) -> &[SparseMember<V>] {
        &self.members
    }

    /// The members' endpoints over `domain`, after the sign-extension claims.
    pub fn register<'a, D: StageDomain<Value = V>>(
        &self,
        points: impl ExactSizeIterator<Item = &'a [F128]>,
        endpoints: &[EndpointValues<V>],
        domain: &D,
    ) -> Result<SparseEndpoints<V>, SparseError> {
        if points.len() != self.members.len() || endpoints.len() != self.members.len() {
            return Err(SparseError::Shape);
        }
        let mut out = SparseEndpoints {
            native: self.sign_extensions.clone(),
            advice: Vec::new(),
            positions: Vec::new(),
        };
        for ((member, endpoint), point) in self.members.iter().zip(endpoints).zip(points) {
            // The three variants have distinct widths.
            if member.shape.endpoint.values().len() != endpoint.values().len() {
                return Err(SparseError::Shape);
            }
            let MemberPoint {
                bit,
                position,
                record,
            } = member.points(point)?;
            endpoints::register((domain, member), bit, position, record, endpoint, &mut out)?;
        }
        Ok(out)
    }
}

/// Visits the same terminal endpoint compiler as verification with zero weights.
/// Source identities depend on the catalog and geometry, never on challenge values.
pub(crate) fn planned_native_sources(
    layout: &IntegerLayout,
) -> Result<Vec<(MOpcode, SourceId)>, SparseError> {
    let mut out = SparseEndpoints::default();
    for (_, &block) in layout.m_blocks() {
        let block = MemberBlock::from_block(layout, block)?;
        let opcode = block.opcode;
        let class = opcode.class();
        let record = vec![F128::zero(); block.log_capacity];
        if let Some(&comparison) = class.comparison() {
            let relation = ComparisonRelation {
                comparison,
                tau: record.clone(),
                xi: [F128::zero(); 6],
                alpha: F128::zero(),
                beta: F128::zero(),
            };
            let values = EndpointValues::comparison([F128::zero(); 8], comparison.target);
            let member = SparseMember {
                shape: MemberShape::new(block, values.clone()),
                input_claim: F128::zero(),
                kind: MemberKind::Comparison(relation),
            };
            endpoints::register(
                (&ClearDomain, &member),
                &[F128::zero(); 6],
                &[F128::zero(); 6],
                &record,
                &values,
                &mut out,
            )?;
        }
        if CatalogClass::of_opcode(opcode).descriptor().decoder {
            let weights = DecoderWeights::new(
                Omega::default(),
                Omega::default(),
                class.width().bits() as usize,
                block.log_capacity,
            )?;
            let member = SparseMember {
                shape: MemberShape::new(block, EndpointValues::Decoder(Default::default())),
                input_claim: F128::zero(),
                kind: MemberKind::Decoder(weights),
            };
            endpoints::register(
                (&ClearDomain, &member),
                &vec![F128::zero(); member.shape.bit_rounds()],
                &[F128::zero(); 6],
                &record,
                &EndpointValues::Decoder([F128::zero(); 3]),
                &mut out,
            )?;
        }
        if let Some(extension) = class.sign_extension() {
            let extension = (opcode, extension.sign_bit);
            let endpoint =
                endpoints::sign_extension(extension, &record, &[F128::zero(); 6], F128::zero());
            out.native.push(endpoint?);
        }
    }
    for position in out.positions {
        out.native
            .push(position.normalize().map_err(|_| SparseError::Shape)?);
    }
    Ok(out
        .native
        .into_iter()
        .map(|endpoint| (endpoint.opcode, endpoint.claim.source))
        .collect())
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "hand-computed prologue draw fixtures")]
mod tests {
    use super::{
        ComparisonRelation, EndpointValues, IntegerLayout, MemberBlock, MemberKind, MemberShape,
        SparseGeometry, SparseMember,
    };
    use crate::bitz::piop::RecordCounts;
    use crate::points::eq;
    use crate::stages::reduce::ports::tests::random_fields;
    use binary_jolt_arith::integer::MOpcode;
    use jolt_field::F128;
    use jolt_transcript::ClearDomain;

    fn layout(entries: &[(MOpcode, u64)]) -> IntegerLayout {
        let mut counts = RecordCounts::default();
        for &(opcode, records) in entries {
            *counts.get_mut(opcode as usize).unwrap() = records;
        }
        IntegerLayout::new(&counts).unwrap()
    }

    fn assert_draw(layout: &IntegerLayout, decoder_count: usize, loss: usize, bits: u32) {
        let geometry = SparseGeometry::new(layout, decoder_count, None).unwrap();
        assert_eq!(geometry.prologue_loss(), loss);
        assert_eq!(geometry.prologue_bits().unwrap(), bits);
    }

    // keep: (c) signed and unsigned stream terminals must match the catalogue expression
    #[test]
    fn stream_comparisons_match_catalogue() {
        let layout = layout(&MOpcode::ALL.map(|opcode| (opcode, 8)));
        let mut fields = random_fields(0xb059_5136_1174_8cfd_4e55_36c1_94b2_e7d3);
        let mut draw = || fields.next().unwrap();
        for (opcode, &block) in layout.m_blocks() {
            let Some(&comparison) = opcode.class().comparison() else {
                continue;
            };
            let block = MemberBlock::from_block(&layout, block).unwrap();
            for _ in 0..16 {
                let relation = ComparisonRelation {
                    comparison,
                    tau: (0..block.log_capacity).map(|_| draw()).collect(),
                    xi: std::array::from_fn(|_| draw()),
                    alpha: draw(),
                    beta: draw(),
                };
                let bit: [F128; 6] = std::array::from_fn(|_| draw());
                let position: [F128; 6] = std::array::from_fn(|_| draw());
                let record: Vec<_> = (0..block.log_capacity).map(|_| draw()).collect();
                let values = std::array::from_fn(|_| draw());
                let expected = relation
                    .evaluate(
                        &bit,
                        &position,
                        eq(&relation.tau, &record).unwrap(),
                        &values,
                    )
                    .unwrap();
                let endpoint = EndpointValues::comparison(values, comparison.target);
                let member = SparseMember {
                    shape: MemberShape::new(block, endpoint.clone()),
                    input_claim: F128::default(),
                    kind: MemberKind::Comparison(relation),
                };
                let point = [bit.as_slice(), &position, &record].concat();
                let actual = member
                    .terminal_in(&mut ClearDomain, &point, endpoint.values())
                    .unwrap();
                assert_eq!(actual.affine, expected, "{opcode:?}");
            }
        }
    }

    // keep: (d) Reference prologue draws depend on the comparison block's log-capacity.
    #[test]
    fn prologue_draw_prices_only_the_comparison_in_the_reference_cuts() {
        for (records, loss, bits) in [(1, 7, 3), (700, 17, 5), (1883, 18, 5)] {
            let layout = layout(&[
                (MOpcode::MUL, 1 << 23),
                (MOpcode::MULHU, 1 << 23),
                (MOpcode::DIVU, records),
            ]);
            assert_draw(&layout, 0, loss, bits);
        }
    }

    // keep: (d) The direct sign-extension claim adds no member degree, and MUL has no sparse check.
    #[test]
    fn prologue_draw_prices_sign_extension_without_a_member_coefficient() {
        assert_draw(&layout(&[(MOpcode::MULW, 4)]), 0, 8, 3);
        assert_draw(&layout(&[(MOpcode::MUL, 4)]), 0, 0, 0);
    }

    // keep: (d) A decoder-only draw has degree one if any split-bound piece exists.
    #[test]
    fn prologue_draw_prices_actual_decoder_pieces() {
        let layout = layout(&[(MOpcode::REM, 4)]);
        assert_draw(&layout, 0, 0, 0);
        assert_draw(&layout, 2, 1, 0);
    }
}
