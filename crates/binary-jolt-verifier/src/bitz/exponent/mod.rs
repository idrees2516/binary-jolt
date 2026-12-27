//! Recursive BitZ: the binary exponent GKR with parity CRT.
//!
//! Level k arranges its bits as `x_ij`, `s = i + R j`, and proves the partials
//! `T_j = sum_i lift(a_i) x_ij` modulo M = 2^128 - 1 by product forests
//! (`prod_i L(i,j) = g^T_j`) and modulo 2 by a parity claim at the final
//! left-leaf column point. Both sides lie below 2^128 when `q < 2^(128 - r_max)`, so together
//! they give exact equality. A nonterminal level's partial bits are the next
//! level's input; the terminal level discloses its partials.
//!
//! Transcript: [`bind_terminal_partials`] after the caller's
//! auxiliary commit session, then `IntegerBitz`, the shared column point,
//! the nonterminal roots, and the slot point. One arity-four forest reduces
//! the combined root to a padded leaf. The disclosed unpadded leaves and the
//! per-level parities give claims on the input bits (table 0) and on the
//! partial bits of each nonterminal level (table k + 1, at its [`AuxLayout`] offset).
//!
//! [`AuxLayout`]: crate::bitz::plan::AuxLayout

pub mod batch;
pub mod claims;
pub mod gkr;
pub mod proof;

use self::{
    batch::Batch,
    claims::BitClaim,
    gkr::{verify_forest, ForestClaim},
    proof::ExponentSend,
};
use crate::{
    bitz::{
        generator::{inverse_q_power, pow_g, RowBases, RowSource},
        plan::{Level, Levels},
        tensor::CoefficientTensor,
    },
    domain::{PrimeDomain, StageDomain},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    grinding::GrindBits,
    points::{equality_table, PointsError},
    proof::stream::Stream,
    transcript::{absorb, Integers128, PayloadError},
};
use binary_jolt_integer::{ProofPrime, Residue};
use binary_jolt_keccak::Error as KeccakError;
use jolt_field::F128;
use jolt_sumcheck::SumcheckError;
use jolt_transcript::{ClearDomain, FieldTranscript, Transcript, VerificationError};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum BitzError {
    #[error("the modulus is not below 2^(128 - r_max)")]
    Modulus,
    #[error("the tensor has {got} coordinates; the first level needs {expected}")]
    Tensor { expected: usize, got: usize },
    #[error("expected {expected} disclosed partials, got {got}")]
    Partials { expected: usize, got: usize },
    #[error("an absent integer family carries partials or proof bytes")]
    AbsentFamily,
    #[error("the disclosed partials miss the target")]
    Target,
    #[error("layer {layer}: the child product differs from the reduced claim")]
    LayerProduct { layer: usize },
    #[error("layer {layer}: the BitZ and Keccak terminals differ from the shared claim")]
    TickProduct { layer: usize },
    #[error(transparent)]
    Keccak(#[from] KeccakError),
    #[error("the unpadded leaf values do not reconstruct the reduced claim")]
    LeafClaim,
    #[error("a layer point has the wrong dimension")]
    PointShape,
    #[error("a grinding site is outside its admitted range")]
    Grind,
    #[error(transparent)]
    Decode(#[from] ProofDecodeError),
    #[error("exponent wire error at {at}: {error}")]
    Wire {
        at: usize,
        error: Box<ProofDecodeError>,
    },
    #[error(transparent)]
    Domain(Box<BinaryJoltVerifierError>),
    #[error(transparent)]
    Transcript(#[from] VerificationError),
    #[error(transparent)]
    Payload(#[from] PayloadError),
    #[error(transparent)]
    Sumcheck(#[from] SumcheckError<F128>),
    #[error(transparent)]
    Points(#[from] PointsError),
}

impl BitzError {
    pub(in crate::bitz) fn domain(error: BinaryJoltVerifierError) -> Self {
        Self::Domain(Box::new(error))
    }

    pub(super) fn wire(error: BinaryJoltVerifierError) -> Self {
        if let BinaryJoltVerifierError::Wire { at, error } = error {
            Self::Wire {
                at,
                error: Box::new(error),
            }
        } else {
            Self::Decode(ProofDecodeError::ProofShape)
        }
    }
}

fn difficulty(bits: u32) -> Result<Option<GrindBits>, BitzError> {
    if bits == 0 {
        Ok(None)
    } else {
        GrindBits::new(bits).map(Some).ok_or(BitzError::Grind)
    }
}

/// Everything the verifier knows before the BitZ phase: the proof prime, the
/// first level's coefficient tensor `a (x) c`, the target u as a value of the
/// prime domain, and the planned level chain.
#[derive(Clone, Copy, Debug)]
pub struct PublicInput<'a, 'q, U = Residue<'q>> {
    pub prime: ProofPrime<'q>,
    pub tensor: &'a CoefficientTensor<'q>,
    pub target: U,
    pub levels: &'a Levels,
}

impl<'q, U> PublicInput<'_, 'q, U> {
    /// Checks the instance shape and returns every level's tensor.
    pub fn level_tensors(&self) -> Result<Vec<CoefficientTensor<'q>>, BitzError> {
        if !self.levels.admits_modulus(self.prime.modulus().value()) {
            return Err(BitzError::Modulus);
        }
        let mut tensors = Vec::with_capacity(self.levels.len());
        let mut tensor = self.tensor.clone();
        for level in self.levels.as_slice() {
            if tensor.len_log() != usize::from(level.n()) {
                return Err(BitzError::Tensor {
                    expected: usize::from(level.n()),
                    got: tensor.len_log(),
                });
            }
            let next = tensor.next_level(&self.prime, usize::from(level.r()));
            tensors.push(std::mem::replace(&mut tensor, next));
        }
        Ok(tensors)
    }

    /// `sum_j c_j (T_j mod q) = u` in Fq at the terminal level.
    pub fn check_target<P: PrimeDomain<'q, Value = U>>(
        &self,
        terminal: Level,
        tensor: &CoefficientTensor<'q>,
        partials: &[u128],
        prime: &mut P,
    ) -> Result<(), BitzError> {
        if partials.len() != terminal.columns() {
            return Err(BitzError::Partials {
                expected: terminal.columns(),
                got: partials.len(),
            });
        }
        let columns = tensor.table(
            &self.prime,
            usize::from(terminal.r())..usize::from(terminal.n()),
        );
        let reduced = partials
            .iter()
            .map(|&partial| self.prime.reduce_u128(partial))
            .collect::<Vec<_>>();
        let sum = self
            .prime
            .sum_of_products(&columns, &reduced)
            .map_err(|_| BitzError::Target)?;
        prime
            .check_constant(&self.target, sum)
            .map_err(|_| BitzError::Target)
    }

    /// How each level's row bases are evaluated; `g^(-q)` is one
    /// exponentiation shared by every later level.
    pub fn row_sources(&self) -> Vec<RowSource> {
        row_source_iter(&self.prime, self.levels.len()).collect()
    }
}

pub(super) fn row_source_iter(
    prime: &ProofPrime<'_>,
    count: usize,
) -> impl ExactSizeIterator<Item = RowSource> {
    let inverse_q = (count > 1).then(|| inverse_q_power(prime.modulus().value()));
    (0..count).map(move |level| {
        if let (true, Some(inverse_q)) = (level > 0, inverse_q) {
            RowSource::Doubling { inverse_q }
        } else {
            RowSource::Direct
        }
    })
}

/// Binds the disclosed terminal partials, after the caller's
/// auxiliary commit session.
pub fn bind_terminal_partials<T: Transcript>(
    transcript: &mut T,
    partials: &[u128],
) -> Result<(), PayloadError> {
    absorb(transcript, &Integers128::new(partials, partials.len())?);
    Ok(())
}

/// The terminal root `sum_j eq(kappa, j) g^T_j`: C products and C
/// exponentiations.
pub fn terminal_root(column_weights: &[F128], partials: &[u128]) -> F128 {
    column_weights
        .iter()
        .zip(partials)
        .map(|(&weight, &partial)| weight * pow_g(partial))
        .sum()
}

/// The checked bottom-layer point and endpoint values used to form bit equations.
pub(super) struct OpenedLeaves<'q, V = F128> {
    pub(super) point: Vec<F128>,
    pub(super) values: Vec<V>,
    pub(super) tensors: Vec<CoefficientTensor<'q>>,
}

/// Verifies the exponent and parity proofs and returns the bit claims they
/// reduce to; an absent family must come with no partials and no bytes.
pub fn verify<T: FieldTranscript<F128>>(
    input: &PublicInput<'_, '_>,
    partials: &[u128],
    proof: &[u8],
    transcript: &mut T,
) -> Result<Vec<BitClaim>, BitzError> {
    let Some(opened) = open_leaves(input, partials, proof, transcript)? else {
        return Ok(Vec::new());
    };
    opened.bit_claims(input, partials)
}

impl<'q> OpenedLeaves<'q> {
    fn bit_claims(
        &self,
        input: &PublicInput<'_, 'q>,
        partials: &[u128],
    ) -> Result<Vec<BitClaim>, BitzError> {
        let row_bases = input
            .levels
            .as_slice()
            .iter()
            .zip(&self.tensors)
            .zip(row_source_iter(&input.prime, input.levels.len()))
            .map(|((level, tensor), source)| {
                RowBases::new(&input.prime, tensor, usize::from(level.r()), source)
            })
            .collect::<Vec<_>>();
        Batch::new(input.levels).bit_claims(&self.point, &self.values, partials, &row_bases)
    }
}

pub(super) fn open_leaves<'q, T: FieldTranscript<F128>>(
    input: &PublicInput<'_, 'q>,
    partials: &[u128],
    proof: &[u8],
    transcript: &mut T,
) -> Result<Option<OpenedLeaves<'q>>, BitzError> {
    let mut reader = Stream::new(proof, 0);
    let Some(tensors) = check_instance(input, partials, &mut ClearDomain)? else {
        return if proof.is_empty() {
            Ok(None)
        } else {
            Err(BitzError::AbsentFamily)
        };
    };
    let reads = (&mut reader, &mut ClearDomain);
    let root = open_root(input.levels, partials, reads, transcript)?;
    let batch = Batch::new(input.levels);
    let leaf = verify_forest(batch, root, (&mut reader, &mut ClearDomain), transcript)?;
    let opened = bind_leaves(
        batch,
        (&mut reader, &mut ClearDomain),
        leaf,
        tensors,
        transcript,
    )?;
    reader
        .finish()
        .map_err(|_| BitzError::Decode(ProofDecodeError::TrailingBytes))?;
    Ok(Some(opened))
}

/// Every level's tensor after the instance and target checks; none for an
/// absent family, which must come with no partials.
pub(super) fn check_instance<'q, P: PrimeDomain<'q>>(
    input: &PublicInput<'_, 'q, P::Value>,
    partials: &[u128],
    prime: &mut P,
) -> Result<Option<Vec<CoefficientTensor<'q>>>, BitzError> {
    let Some(terminal) = input.levels.terminal() else {
        return if partials.is_empty() {
            Ok(None)
        } else {
            Err(BitzError::AbsentFamily)
        };
    };
    let tensors = input.level_tensors()?;
    let terminal_tensor = tensors.last().ok_or(BitzError::PointShape)?;
    input.check_target(terminal, terminal_tensor, partials, prime)?;
    Ok(Some(tensors))
}

pub(super) fn open_root<T: FieldTranscript<F128>, D: StageDomain>(
    levels: &Levels,
    partials: &[u128],
    (reader, domain): (&mut Stream<'_>, &mut D),
    transcript: &mut T,
) -> Result<ForestClaim<D::Value>, BitzError> {
    let terminal = levels.terminal().ok_or(BitzError::PointShape)?;
    bind_terminal_partials(transcript, partials)?;
    let batch = Batch::new(levels);
    let columns = draw_point(
        batch.column_log(),
        batch.root_grind_bits::<T>()?,
        reader,
        transcript,
    )?;
    let asserted_roots = reader
        .vector(batch.asserted_root_count())
        .map_err(BitzError::wire)?;
    ExponentSend::Roots.receive(domain, asserted_roots.len());
    batch.bind_roots(transcript, &asserted_roots)?;
    let roots = domain.coefficients(&asserted_roots);
    let roots = roots.map_err(BitzError::domain)?;
    let terminal_columns = columns
        .get(..usize::from(terminal.column_log()))
        .ok_or(BitzError::PointShape)?;
    let terminal_root = terminal_root(&equality_table(terminal_columns)?, partials);
    let slot_point = draw_point(
        batch.slot_log(),
        batch.slot_grind_bits::<T>()?,
        reader,
        transcript,
    )?;
    let value = batch.root_claim(&*domain, &slot_point, &roots, terminal_root)?;
    let mut point = columns;
    point.extend(slot_point);
    Ok(ForestClaim { point, value })
}

pub(super) fn bind_leaves<'q, T: FieldTranscript<F128>, D: StageDomain>(
    batch: Batch<'_>,
    (reader, domain): (&mut Stream<'_>, &mut D),
    leaf: ForestClaim<D::Value>,
    tensors: Vec<CoefficientTensor<'q>>,
    transcript: &mut T,
) -> Result<OpenedLeaves<'q, D::Value>, BitzError> {
    let leaves = reader
        .vector(batch.forest_count())
        .map_err(BitzError::wire)?;
    ExponentSend::Leaves.receive(domain, leaves.len());
    batch.bind_leaves(transcript, &leaves)?;
    let values = domain
        .private_vector(leaves)
        .map_err(BitzError::domain)?
        .values;
    batch.check_leaf_claim(domain, &leaf.point, &values, leaf.value)?;
    Ok(OpenedLeaves {
        point: leaf.point,
        values,
        tensors,
    })
}

fn draw_point<T: FieldTranscript<F128>>(
    dimension: usize,
    bits: u32,
    reader: &mut Stream<'_>,
    transcript: &mut T,
) -> Result<Vec<F128>, BitzError> {
    if dimension == 0 {
        return Ok(Vec::new());
    }
    let nonce = reader
        .nonce(difficulty(bits)?)
        .map_err(BitzError::wire)?
        .map(u64::from);
    transcript.check_public_grind(bits, nonce)?;
    Ok(transcript.challenge_vector(dimension)?)
}
