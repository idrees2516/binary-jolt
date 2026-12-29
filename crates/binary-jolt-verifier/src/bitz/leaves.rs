//! Query and leaf adapters of the integer section.
//!
//! Compilation visits catalog bits and bounded EX row tables, never the
//! trace. Split values bind the whole aggregate before the sparse prologue
//! draws coefficients. Only then does normalization expose native gathers.

mod compile;
mod source;
pub use compile::{rectangle_bits, rectangle_low_log, BigintChunk};
pub use source::LeafSource;
#[cfg(test)]
mod tests;

use binary_jolt_arith::integer::MOpcode;
use binary_jolt_integer::{ProofPrime, Residue};
use jolt_field::F128;
use jolt_transcript::{
    grind_bits_for_loss, ClaimDomain, ClearDomain, FieldTranscript, Transcript, SECURITY_BITS,
};
use thiserror::Error;

use super::bridge::claims::{Below, SourceId, SourceShape, VirtualBitClaim};
use super::bridge::weights::{Omega, OmegaTensor, TableBits};
use super::exponent::claims::{planned_claim_tables, BitClaim, ClaimTables, TensorTerm};
use super::piop::{IntegerLayout, LogicalBitQuery};
use super::plan::Levels;
use super::tensor::CoefficientTensor;
use crate::points::equality_table;
use crate::transcript::{absorb, Fields128};

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LeavesError {
    #[error("a query or leaf term does not have its planned dimension")]
    Dimension,
    #[error("a leaf names a table outside the planned original and auxiliary sources")]
    Table,
    #[error("the compact leaf weight exceeds the admitted table geometry")]
    Weight,
    #[error("expected {expected} split values, got {got}")]
    SplitCount { expected: usize, got: usize },
    #[error("split values do not sum to aggregate claim {claim}")]
    SplitSum { claim: usize },
    #[error("a sparse primitive endpoint has inconsistent source geometry")]
    Primitive,
    #[error("exponent claim identities differ from the planned combination")]
    Combination,
    #[error("the transcript rejected the exponent equation coefficient draw")]
    CombinationDraw,
}

/// The EX input retains the query's branded field and target. The caller
/// keeps the same q lease while the PIOP and exponent protocols execute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryTensor<'q, V = Residue<'q>> {
    pub tensor: CoefficientTensor<'q>,
    pub target: V,
}

pub fn query_tensor<'q, V: Clone>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    query: &LogicalBitQuery<'q, V>,
) -> Result<QueryTensor<'q, V>, LeavesError> {
    if query.point.len() != layout.log_bits() {
        return Err(LeavesError::Dimension);
    }
    Ok(QueryTensor {
        tensor: CoefficientTensor::new(
            query
                .point
                .iter()
                .map(|&r| [fq.sub(fq.one(), r), r])
                .collect(),
        ),
        target: query.value.clone(),
    })
}

/// An independently closed source class. Opcode records have distinct
/// pointer windows, even when they read the same native word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PieceClass {
    Native {
        opcode: MOpcode,
        source: SourceId,
    },
    Advice(MOpcode),
    Quotient(MOpcode),
    Gap(MOpcode),
    Auxiliary(usize),
    /// The pad block's input bits, which the private trace holds in `J_bits`.
    Pads,
    BigintAdvice {
        ordinal: usize,
        first_bit: u32,
        bits: TableBits,
    },
    BigintNative {
        ordinal: usize,
        source: SourceId,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PieceWeight {
    Original(Omega),
    Auxiliary(Vec<TensorTerm>),
    Offsets(Vec<(usize, Omega)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub class: PieceClass,
    pub weight: PieceWeight,
}

impl Piece {
    fn new(class: PieceClass) -> Self {
        let weight = match class {
            PieceClass::Auxiliary(_) | PieceClass::Pads => PieceWeight::Auxiliary(Vec::new()),
            PieceClass::BigintNative { .. } => PieceWeight::Offsets(Vec::new()),
            PieceClass::Native { .. }
            | PieceClass::Advice(_)
            | PieceClass::BigintAdvice { .. }
            | PieceClass::Quotient(_)
            | PieceClass::Gap(_) => PieceWeight::Original(Omega::default()),
        };
        Self { class, weight }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledClaim<V = F128> {
    pieces: Vec<Piece>,
    constant: F128,
    value: V,
}

impl<V: Clone> CompiledClaim<V> {
    pub fn pieces(&self) -> &[Piece] {
        &self.pieces
    }
    pub fn constant(&self) -> F128 {
        self.constant
    }
    pub fn value(&self) -> V {
        self.value.clone()
    }
    pub fn split_count(&self) -> usize {
        split_arity(self.pieces.len())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledLeaves<V = F128> {
    claims: Vec<CompiledClaim<V>>,
}

impl CompiledLeaves {
    /// The payload includes every multi-class aggregate's values, in claim
    /// order then first catalog-source appearance. Absorption precedes all
    /// sum checks and exposes no coefficients or consumer endpoints on failure.
    pub fn bind<T: Transcript>(
        self,
        splits: &[F128],
        transcript: &mut T,
    ) -> Result<BoundLeaves, LeavesError> {
        self.bind_sent(&mut ClearDomain, (splits, splits), transcript)
    }
}

impl<V: Clone> CompiledLeaves<V> {
    pub fn claims(&self) -> &[CompiledClaim<V>] {
        &self.claims
    }
    pub fn split_count(&self) -> usize {
        self.claims.iter().map(CompiledClaim::split_count).sum()
    }

    /// Binds the `sent` wire of the split values `splits` and checks each
    /// aggregate's split sum in `domain`.
    pub fn bind_sent<D: ClaimDomain<F128, Value = V>, T: Transcript>(
        self,
        domain: &mut D,
        (splits, sent): (&[V], &[F128]),
        transcript: &mut T,
    ) -> Result<BoundLeaves<V>, LeavesError> {
        let expected = self.split_count();
        let count = |got: usize| LeavesError::SplitCount { expected, got };
        if splits.len() != expected {
            return Err(count(splits.len()));
        }
        absorb(
            transcript,
            &Fields128::new(sent, expected).map_err(|_| count(sent.len()))?,
        );
        let mut sent = splits.iter();
        let mut pieces = Vec::new();
        for (index, claim) in self.claims.into_iter().enumerate() {
            let target = domain.add(&claim.value, &domain.constant(claim.constant));
            let values = match claim.pieces.len() {
                0 => Vec::new(),
                1 => vec![target.clone()],
                count => sent.by_ref().take(count).cloned().collect(),
            };
            // A single piece carries the target itself.
            if values.len() != 1 {
                let sum = values.iter().fold(target, |sum, v| domain.add(&sum, v));
                (domain.check_zero(sum)).map_err(|_| LeavesError::SplitSum { claim: index })?;
            }
            pieces.extend(
                claim
                    .pieces
                    .into_iter()
                    .zip(values)
                    .map(|(piece, value)| BoundPiece { piece, value }),
            );
        }
        Ok(BoundLeaves { pieces })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundPiece<V = F128> {
    pub piece: Piece,
    pub value: V,
}

impl<V> BoundPiece<V> {
    fn is_decoder(&self) -> bool {
        matches!(
            self.piece.class,
            PieceClass::Quotient(_) | PieceClass::Gap(_)
        )
    }
}

/// Split-bound leaves, available to the sparse members. Q and G remain decoder
/// inputs; tagged-G's z bit has already been separated onto ShouldBranch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundLeaves<V = F128> {
    pieces: Vec<BoundPiece<V>>,
}

impl<V> BoundLeaves<V> {
    pub fn decoder_inputs(&self) -> impl Iterator<Item = &BoundPiece<V>> + Clone {
        self.pieces.iter().filter(|piece| piece.is_decoder())
    }

    pub fn pieces(&self) -> &[BoundPiece<V>] {
        &self.pieces
    }

    /// Verify the decoder inputs and normalize the resulting primitive
    /// endpoints with the leaf endpoints before registration.
    /// The returned native claims use the primitive source identities and
    /// scalar bit-zero weights; Advice and Auxiliary retain their own roots.
    pub fn normalize(
        self,
        sparse: impl FnOnce(&[BoundPiece<V>]) -> Result<SparseEndpoints<V>, LeavesError>,
    ) -> Result<NormalizedLeaves<V>, LeavesError> {
        let (leaves, decoder) = self.split_decoder();
        let endpoints = sparse(&decoder)?;
        leaves.normalize_endpoints(endpoints)
    }

    pub fn split_decoder(self) -> (Self, Vec<BoundPiece<V>>) {
        let (decoder, pieces) = self.pieces.into_iter().partition(BoundPiece::is_decoder);
        (Self { pieces }, decoder)
    }

    pub fn normalize_endpoints(
        self,
        sparse: SparseEndpoints<V>,
    ) -> Result<NormalizedLeaves<V>, LeavesError> {
        let mut out = NormalizedLeaves::default();
        for bound in self.pieces {
            match (bound.piece.class, bound.piece.weight) {
                (PieceClass::Native { opcode, source }, PieceWeight::Original(omega)) => {
                    out.native.push(PrimitiveEndpoint {
                        opcode,
                        claim: VirtualBitClaim {
                            source,
                            omega,
                            value: bound.value,
                        },
                    });
                }
                (PieceClass::Advice(opcode), PieceWeight::Original(omega)) => {
                    out.advice.push(AdviceEndpoint {
                        kind: AdviceKind::M(opcode),
                        omega,
                        value: bound.value,
                    });
                }
                (
                    PieceClass::BigintAdvice {
                        ordinal,
                        first_bit,
                        bits,
                    },
                    PieceWeight::Original(omega),
                ) => {
                    out.advice.push(AdviceEndpoint {
                        kind: AdviceKind::Bigint {
                            ordinal,
                            first_bit,
                            bits,
                        },
                        omega,
                        value: bound.value,
                    });
                }
                (PieceClass::BigintNative { ordinal, source }, PieceWeight::Offsets(weights)) => {
                    out.bigint_native.push(BigintNativeEndpoint {
                        ordinal,
                        source,
                        weights,
                        value: bound.value,
                    });
                }
                (PieceClass::Auxiliary(_), PieceWeight::Auxiliary(terms)) => {
                    out.auxiliary.push(AuxiliaryEndpoint {
                        terms,
                        value: bound.value,
                    });
                }
                (PieceClass::Pads, PieceWeight::Auxiliary(terms)) => {
                    out.pads.push(AuxiliaryEndpoint {
                        terms,
                        value: bound.value,
                    });
                }
                (
                    PieceClass::Quotient(_) | PieceClass::Gap(_),
                    PieceWeight::Original(_) | PieceWeight::Auxiliary(_),
                ) => {}
                (
                    PieceClass::Native { .. }
                    | PieceClass::Advice(_)
                    | PieceClass::BigintAdvice { .. },
                    PieceWeight::Auxiliary(_),
                )
                | (
                    PieceClass::BigintNative { .. },
                    PieceWeight::Original(_) | PieceWeight::Auxiliary(_),
                )
                | (PieceClass::Auxiliary(_) | PieceClass::Pads, PieceWeight::Original(_))
                | (
                    PieceClass::Native { .. }
                    | PieceClass::Advice(_)
                    | PieceClass::BigintAdvice { .. }
                    | PieceClass::Quotient(_)
                    | PieceClass::Gap(_)
                    | PieceClass::Auxiliary(_)
                    | PieceClass::Pads,
                    PieceWeight::Offsets(_),
                ) => return Err(LeavesError::Primitive),
            }
        }
        out.append_sparse(sparse)?;
        Ok(out)
    }
}

impl<V> NormalizedLeaves<V> {
    pub fn append_sparse(&mut self, endpoints: SparseEndpoints<V>) -> Result<(), LeavesError> {
        for endpoint in endpoints.native {
            if endpoint.claim.source.shape() == SourceShape::Scalar
                && !endpoint.claim.omega.is_scalar()
            {
                return Err(LeavesError::Primitive);
            }
            self.native.push(endpoint);
        }
        for digit in endpoints.positions {
            self.native.push(digit.normalize()?);
        }
        self.advice.extend(endpoints.advice);
        Ok(())
    }
}

/// The sparse members' verified primitive outputs, including advice, Pos and
/// flag endpoints from the claims that close incoming Q/G values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseEndpoints<V = F128> {
    pub native: Vec<PrimitiveEndpoint<V>>,
    pub advice: Vec<AdviceEndpoint<V>>,
    pub positions: Vec<PositionDigitEndpoint<V>>,
}

impl<V> Default for SparseEndpoints<V> {
    fn default() -> Self {
        let (native, advice, positions) = Default::default();
        Self {
            native,
            advice,
            positions,
        }
    }
}

/// A sparse digit-point endpoint. Its one-hot view is expanded through
/// seven stored indicators and the affine zero term by the primitive source's
/// `native_value`, at the bridge's existing word-bit point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PositionDigitEndpoint<V = F128> {
    pub opcode: MOpcode,
    pub digit: Below<2>,
    pub record_point: Vec<F128>,
    pub digit_point: [F128; 3],
    pub value: V,
}

impl<V> PositionDigitEndpoint<V> {
    pub fn normalize(self) -> Result<PrimitiveEndpoint<V>, LeavesError> {
        let mut table = equality_table(&self.digit_point).map_err(|_| LeavesError::Dimension)?;
        table.resize(64, F128::default());
        let tensor = OmegaTensor::new(0, self.record_point, TableBits::Word, table)
            .map_err(|_| LeavesError::Weight)?;
        let omega = Omega::tensors(vec![tensor]).map_err(|_| LeavesError::Weight)?;
        Ok(PrimitiveEndpoint {
            opcode: self.opcode,
            claim: VirtualBitClaim {
                source: SourceId::PositionOneHot(self.digit),
                omega,
                value: self.value,
            },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimitiveEndpoint<V = F128> {
    pub opcode: MOpcode,
    pub claim: VirtualBitClaim<V>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdviceKind {
    M(MOpcode),
    Bigint {
        ordinal: usize,
        first_bit: u32,
        bits: TableBits,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdviceEndpoint<V = F128> {
    pub kind: AdviceKind,
    pub omega: Omega,
    pub value: V,
}

/// One value and a compact weight for each public cycle offset it covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigintNativeEndpoint<V = F128> {
    pub ordinal: usize,
    pub source: SourceId,
    pub weights: Vec<(usize, Omega)>,
    pub value: V,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxiliaryEndpoint<V = F128> {
    pub terms: Vec<TensorTerm>,
    pub value: V,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalizedLeaves<V = F128> {
    pub native: Vec<PrimitiveEndpoint<V>>,
    pub advice: Vec<AdviceEndpoint<V>>,
    pub auxiliary: Vec<AuxiliaryEndpoint<V>>,
    /// Claims on the pad bits, read at their `J_bits` offsets.
    pub pads: Vec<AuxiliaryEndpoint<V>>,
    pub bigint_native: Vec<BigintNativeEndpoint<V>>,
}

impl<V> Default for NormalizedLeaves<V> {
    fn default() -> Self {
        let (native, advice, auxiliary, pads, bigint_native) = Default::default();
        Self {
            native,
            advice,
            auxiliary,
            pads,
            bigint_native,
        }
    }
}

/// Compiled term counts for each native parent and each original-root advice piece.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigintLayoutTerms {
    pub native: Vec<(SourceId, Vec<(usize, usize)>)>,
    pub advice: Vec<(u32, usize)>,
}

/// The two column layouts that P1 can choose for the scoped class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigintLeafTerms {
    pub whole: BigintLayoutTerms,
    pub split: BigintLayoutTerms,
}

/// Geometry of the combined equation before proof-dependent challenges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafSchedule {
    pub split_count: usize,
    pub decoder_count: usize,
    pub native_endpoints: Vec<(MOpcode, SourceId)>,
    pub combined_classes: Vec<PieceClass>,
}

impl LeafSchedule {
    pub(crate) fn new(layout: &IntegerLayout, levels: &Levels) -> Result<Self, LeavesError> {
        let classes = planned_classes(layout, levels)?;
        let decoder_count = classes
            .iter()
            .filter(|class| matches!(class, PieceClass::Quotient(_) | PieceClass::Gap(_)))
            .count();
        Ok(Self {
            split_count: split_arity(classes.len()),
            decoder_count,
            native_endpoints: native_endpoints(classes.iter().copied()).collect(),
            combined_classes: classes,
        })
    }

    /// Reports the physical term counts after checking the capacity charge.
    #[cfg(feature = "test-utils")]
    pub fn bigint_terms(
        layout: &IntegerLayout,
        levels: &Levels,
    ) -> Result<BigintLeafTerms, LeavesError> {
        let mut blocks = layout.bigint_blocks();
        let (Some((_, block)), None) = (blocks.next(), blocks.next()) else {
            return Err(LeavesError::Dimension);
        };
        let row_log = original_row_log(levels).ok_or(LeavesError::Dimension)?;
        let index = layout
            .blocks()
            .iter()
            .position(|span| span.kind == block.kind)
            .ok_or(LeavesError::Dimension)?;
        let capacity = u32::try_from(layout.capacity(index)).map_err(|_| LeavesError::Dimension)?;
        compile::bigint_terms(block, capacity, row_log)
    }
}

fn planned_classes(
    layout: &IntegerLayout,
    levels: &Levels,
) -> Result<Vec<PieceClass>, LeavesError> {
    let original_row_log = original_row_log(levels);
    compile::classes_for_tables(
        layout,
        levels,
        planned_claim_tables(levels)
            .into_iter()
            .flat_map(|claim| claim.tables),
        original_row_log.as_slice(),
    )
}

/// The row exponent of the one original tensor: the first level's left leaf and parity share it,
/// or the merged terminal reads `X0` at the witness stop when the witness block has no level.
fn original_row_log(levels: &Levels) -> Option<usize> {
    let log = match levels.pad_first() {
        Some(0) => levels.input_logs()[0],
        _ => levels.first().map(|first| first.r()),
    };
    log.map(usize::from)
}

/// Wire count for a standalone equation in a compiler fixture.
#[cfg(any(test, feature = "test-utils"))]
pub fn split_count(
    layout: &IntegerLayout,
    levels: &Levels,
    claim: &BitClaim,
) -> Result<usize, LeavesError> {
    let classes = compile::classes(layout, levels, &claim.terms)?;
    Ok(split_arity(classes.len()))
}

#[cfg(any(test, feature = "test-utils"))]
pub fn compile(
    layout: &IntegerLayout,
    levels: &Levels,
    claims: &[BitClaim],
) -> Result<CompiledLeaves, LeavesError> {
    let claims = claims
        .iter()
        .map(|claim| compile::borrowed_claim(layout, levels, &claim.terms, claim.value))
        .collect::<Result<_, _>>()?;
    Ok(CompiledLeaves { claims })
}

/// The discrepancy is linear in the fresh coefficient vector, with
/// Schwartz–Zippel loss one over the full binary field.
pub fn combination_grind_bits<T: FieldTranscript<F128>>() -> Result<u32, LeavesError> {
    grind_bits_for_loss(1, T::challenge_set(), SECURITY_BITS).map_err(|_| LeavesError::Combination)
}

pub(crate) const fn combination_transcript_bytes(equations: u64) -> (u64, u64) {
    (0, equations * size_of::<u128>() as u64)
}

/// Fixes the ordered exponent equations, then draws one independent
/// coefficient per equation before source splitting.
pub fn combine<T: FieldTranscript<F128>>(
    layout: &IntegerLayout,
    levels: &Levels,
    claims: &[BitClaim],
    transcript: &mut T,
) -> Result<CompiledLeaves, LeavesError> {
    let planned = planned_claim_tables(levels);
    if planned.len() != claims.len()
        || planned.iter().zip(claims).any(|(expected, claim)| {
            expected.kind != claim.kind
                || expected.level != claim.level
                || !expected
                    .tables
                    .iter()
                    .copied()
                    .eq(claim.terms.iter().map(|term| term.table))
        })
    {
        return Err(LeavesError::Combination);
    }
    if planned.is_empty() {
        return Ok(CompiledLeaves { claims: Vec::new() });
    }
    let coefficients = draw_combination(&planned, transcript)?;
    let aggregate = compile::combine_equations(layout, levels, claims, coefficients)?;
    Ok(CompiledLeaves {
        claims: vec![aggregate],
    })
}

pub(super) fn from_combined_terms<V>(
    layout: &IntegerLayout,
    levels: &Levels,
    schedule: &LeafSchedule,
    terms: Vec<TensorTerm>,
    value: V,
) -> Result<CompiledLeaves<V>, LeavesError> {
    if terms.is_empty() {
        return Ok(CompiledLeaves { claims: Vec::new() });
    }
    let aggregate =
        compile::from_combined_terms(layout, levels, &schedule.combined_classes, terms, value)?;
    Ok(CompiledLeaves {
        claims: vec![aggregate],
    })
}

pub(super) fn draw_combination<T: FieldTranscript<F128>>(
    planned: &[ClaimTables],
    transcript: &mut T,
) -> Result<Vec<F128>, LeavesError> {
    // The supported transcript draws from all of H, where loss one needs no nonce.
    if combination_grind_bits::<T>()? != 0 {
        return Err(LeavesError::Combination);
    }
    transcript
        .challenge_vector(planned.len())
        .map_err(|_| LeavesError::CombinationDraw)
}

fn split_arity(classes: usize) -> usize {
    if classes > 1 {
        classes
    } else {
        0
    }
}

#[cfg(feature = "test-utils")]
pub(crate) fn original_native_sources(opcode: MOpcode) -> impl Iterator<Item = SourceId> {
    native_endpoints(
        compile::original_sources(opcode)
            .into_iter()
            .map(move |source| source.class(opcode)),
    )
    .map(|(_, source)| source)
}

fn native_endpoints(
    classes: impl Iterator<Item = PieceClass>,
) -> impl Iterator<Item = (MOpcode, SourceId)> {
    classes.filter_map(|class| match class {
        PieceClass::Native { opcode, source } => Some((opcode, source)),
        PieceClass::Advice(_)
        | PieceClass::BigintAdvice { .. }
        | PieceClass::BigintNative { .. }
        | PieceClass::Quotient(_)
        | PieceClass::Gap(_)
        | PieceClass::Auxiliary(_)
        | PieceClass::Pads => None,
    })
}
