//! Recursive BitZ: the binary exponent GKR with parity CRT.
//!
//! Level k arranges its bits as `x_ij`, `s = i + R j`, and proves the partials
//! `T_j = sum_i lift(a_i) x_ij` modulo M = 2^128 - 1 by product forests
//! (`prod_i L(i,j) = g^T_j`) and modulo 2 by a parity claim at the final
//! left-leaf column point. Both sides lie below 2^128 when `q < 2^(128 - r_max)`, so together
//! they give exact equality. A nonterminal level's partial bits are the next
//! level's input; the terminal level discloses its partials, except that the
//! merged terminal of a chain with a pad block commits the quotient
//! `k = (T - lift(u_*)) / q` and its forest checks `g^T g^(-k q) = g^lift(u_*)`.
//!
//! Transcript: [`Terminal::bind`] after the caller's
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
        generator::{inverse_q_power, pow_g, quotient_rows, RowBases, RowSource},
        plan::{Level, Levels},
        tensor::CoefficientTensor,
    },
    domain::StageDomain,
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
    #[error("the pad block and the pad weights disagree")]
    PadBlock,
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
/// first level's coefficient tensor `a (x) c`, the public target u, the
/// planned level chain and, for a chain with a pad block, the pad block's
/// tensor from [`CoefficientTensor::pads`].
#[derive(Clone, Copy, Debug)]
pub struct PublicInput<'a, 'q> {
    pub prime: ProofPrime<'q>,
    pub tensor: &'a CoefficientTensor<'q>,
    pub target: Residue<'q>,
    pub levels: &'a Levels,
    pub pads: Option<&'a CoefficientTensor<'q>>,
}

impl<'q> PublicInput<'_, 'q> {
    /// Checks the instance shape and returns every level's tensor. The pad
    /// block's first level takes the pad tensor, and the merged terminal's
    /// rows are the full coefficients of the witness block's remaining terms,
    /// then the pad block's, then zeros.
    pub fn level_tensors(&self) -> Result<Vec<CoefficientTensor<'q>>, BitzError> {
        if !self.levels.admits_modulus(self.prime.modulus().value()) {
            return Err(BitzError::Modulus);
        }
        let merged = self.levels.merged();
        if merged.is_some() != self.pads.is_some() {
            return Err(BitzError::PadBlock);
        }
        let mut tensors = Vec::with_capacity(self.levels.len());
        let mut tensor = self.tensor.clone();
        let mut rest = Vec::new();
        let pad_first = self.levels.pad_first();
        for (index, level) in self.levels.as_slice().iter().enumerate() {
            if let (Some(pads), true) = (self.pads, pad_first == Some(index)) {
                rest.push(std::mem::replace(&mut tensor, pads.clone()));
            }
            if let (Some(merged), true) = (merged, level.is_terminal()) {
                rest.push(tensor);
                tensor = self.merged_tensor(&rest, merged, level.r())?;
            }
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

    fn merged_tensor(
        &self,
        rest: &[CoefficientTensor<'q>],
        merged: [(usize, u8); 2],
        r: u8,
    ) -> Result<CoefficientTensor<'q>, BitzError> {
        let mut rows = Vec::with_capacity(1 << r);
        for (block, (_, log)) in rest.iter().zip(merged) {
            if block.len_log() != usize::from(log) {
                return Err(BitzError::PadBlock);
            }
            rows.extend(block.table(&self.prime, 0..usize::from(log)));
        }
        if rows.len() > 1 << r {
            return Err(BitzError::PadBlock);
        }
        rows.resize(1 << r, self.prime.zero());
        CoefficientTensor::with_head(rows, Vec::new()).ok_or(BitzError::PadBlock)
    }

    /// `sum_j c_j (T_j mod q) = u` in Fq at the terminal level.
    pub fn check_target(
        &self,
        terminal: Level,
        tensor: &CoefficientTensor<'q>,
        partials: &[u128],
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
        (sum == self.target).then_some(()).ok_or(BitzError::Target)
    }

    /// Every level's row bases at its tensor; the merged terminal's rows continue with the
    /// quotient's.
    pub fn row_bases(&self, tensors: &[CoefficientTensor<'q>]) -> Vec<RowBases> {
        let q = self.prime.modulus().value();
        (self.levels.as_slice().iter().zip(tensors))
            .zip(row_source_iter(&self.prime, self.levels))
            .map(|((level, tensor), source)| {
                let mut rows = RowBases::new(&self.prime, tensor, usize::from(level.r()), source);
                if level.has_quotient() {
                    for (base, parity) in quotient_rows(q, level.r()) {
                        rows.bases.push(base);
                        rows.parities.push(parity);
                    }
                    rows.bases.resize(2 << level.r(), F128::from_raw(1));
                    rows.parities.resize(2 << level.r(), false);
                }
                rows
            })
            .collect()
    }

    /// The terminal side for the disclosed `partials`. A chain with a pad block discloses
    /// none: it meets the target `u_*` through its committed quotient.
    pub fn terminal<'p>(&self, partials: &'p [u128]) -> Result<Terminal<'p>, BitzError> {
        if !self.levels.terminal().is_some_and(Level::has_quotient) {
            return Ok(Terminal::Disclosed(partials));
        }
        if !partials.is_empty() {
            return Err(BitzError::Partials {
                expected: 0,
                got: partials.len(),
            });
        }
        Ok(Terminal::Quotient(self.prime.to_canonical(self.target)))
    }
}

/// What the terminal root and parity read: the disclosed partials, or `lift(u_*)` for the
/// merged terminal, whose forest multiplies in the committed quotient.
#[derive(Clone, Copy, Debug)]
pub enum Terminal<'a> {
    Disclosed(&'a [u128]),
    Quotient(u128),
}

impl Terminal<'_> {
    /// Binds the disclosed partials after the caller's auxiliary commit session; the quotient
    /// side binds nothing.
    pub fn bind<T: Transcript>(self, transcript: &mut T) -> Result<(), PayloadError> {
        if let Self::Disclosed(partials) = self {
            bind_terminal_partials(transcript, partials)?;
        }
        Ok(())
    }

    /// The terminal root at the column weights `eq(kappa, .)`.
    pub fn root(self, column_weights: &[F128]) -> F128 {
        match self {
            Self::Disclosed(partials) => terminal_root(column_weights, partials),
            Self::Quotient(target) => pow_g(target),
        }
    }

    pub(super) fn parity(self, column_weights: &[F128]) -> F128 {
        match self {
            Self::Disclosed(partials) => claims::disclosed_parity(partials, column_weights),
            Self::Quotient(target) => F128::from_raw(target & 1),
        }
    }
}

pub(super) fn row_source_iter<'a>(
    prime: &ProofPrime<'_>,
    levels: &'a Levels,
) -> impl ExactSizeIterator<Item = RowSource> + 'a {
    let inverse_q = (levels.len() > 1).then(|| inverse_q_power(prime.modulus().value()));
    (0..levels.len()).map(move |level| {
        if let (false, Some(inverse_q)) = (levels.starts_block(level), inverse_q) {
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
    let Some((opened, terminal)) = open_leaves(input, partials, proof, transcript)? else {
        return Ok(Vec::new());
    };
    let rows = input.row_bases(&opened.tensors);
    Batch::new(input.levels).bit_claims(&opened.point, &opened.values, terminal, &rows)
}

/// The opened leaves with the checked terminal.
pub(super) fn open_leaves<'q, 'p, T: FieldTranscript<F128>>(
    input: &PublicInput<'_, 'q>,
    partials: &'p [u128],
    proof: &[u8],
    transcript: &mut T,
) -> Result<Option<(OpenedLeaves<'q>, Terminal<'p>)>, BitzError> {
    let mut reader = Stream::new(proof, 0);
    let Some((tensors, terminal)) = check_instance(input, partials)? else {
        return if proof.is_empty() {
            Ok(None)
        } else {
            Err(BitzError::AbsentFamily)
        };
    };
    let reads = (&mut reader, &mut ClearDomain);
    let root = open_root(input.levels, terminal, reads, transcript)?;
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
    Ok(Some((opened, terminal)))
}

/// Every level's tensor after the instance and target checks; none for an
/// absent family, which must come with no partials.
pub(super) fn check_instance<'q, 'p>(
    input: &PublicInput<'_, 'q>,
    partials: &'p [u128],
) -> Result<Option<(Vec<CoefficientTensor<'q>>, Terminal<'p>)>, BitzError> {
    let Some(terminal) = input.levels.terminal() else {
        return if partials.is_empty() {
            Ok(None)
        } else {
            Err(BitzError::AbsentFamily)
        };
    };
    let tensors = input.level_tensors()?;
    let terminal_tensor = tensors.last().ok_or(BitzError::PointShape)?;
    let checked = input.terminal(partials)?;
    if let Terminal::Disclosed(partials) = checked {
        input.check_target(terminal, terminal_tensor, partials)?;
    }
    Ok(Some((tensors, checked)))
}

pub(super) fn open_root<T: FieldTranscript<F128>, D: StageDomain>(
    levels: &Levels,
    side: Terminal<'_>,
    (reader, domain): (&mut Stream<'_>, &mut D),
    transcript: &mut T,
) -> Result<ForestClaim<D::Value>, BitzError> {
    let terminal = levels.terminal().ok_or(BitzError::PointShape)?;
    side.bind(transcript)?;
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
    let terminal_root = side.root(&equality_table(terminal_columns)?);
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
