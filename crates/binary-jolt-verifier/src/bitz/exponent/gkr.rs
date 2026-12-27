//! Product-forest layer reductions in jolt-sumcheck's compressed eq-factored
//! round format.
//!
//! A layer proves `v = sum_z eq(r,z) prod_h V_h(z)`. Each round sends its
//! degree-A cofactor without the constant coefficient and continues from
//! `q(c)`. The terminal claim equals the child product.

use super::{
    batch::{grind_bits, Batch, BatchLayer, ARITY, ARITY_LOG},
    claims::LeafPoint,
    difficulty,
    proof::ExponentSend,
    BitzError,
};
use crate::{
    bitz::{
        front::BITZ,
        plan::{Layer, Level, TreeShape},
    },
    chains::{Chains, Tick},
    domain::{clear_ref, StageDomain, Sum},
    points::eq,
    proof::stream::Stream,
    stages::link::keccak::stream::Gkr,
    sumcheck::round,
    transcript::{absorb, Fields128},
};
use binary_jolt_keccak::{
    Adapter, Challenger, Error as KeccakError, VerificationClaim, VerifierError,
};
use jolt_field::F128;
use jolt_poly::WireFormat;
use jolt_sumcheck::{round_pow_bits, SumcheckError};
use jolt_transcript::{
    grind_bits_for_loss, ClaimDomain, ClearDomain, FieldTranscript, PrivateChannel, SECURITY_BITS,
};
use std::cell::{RefCell, RefMut};

/// An evaluation claim on a forest's root or one of its layers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForestClaim<V = F128> {
    pub point: Vec<F128>,
    pub value: V,
}

/// Difficulty for the root column draw. The root discrepancy has degree at
/// most `column_log`, and the bottom column draws test parity.
pub fn column_grind_bits<T: FieldTranscript<F128>>(column_log: u8) -> Result<u32, BitzError> {
    grind_bits::<T>(u64::from(column_log))
}

/// Geometry of a forest in the separate-forest experiment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Forest {
    shape: TreeShape,
}

pub fn forests(level: Level) -> impl Iterator<Item = Forest> {
    std::iter::once(level.left())
        .chain(level.right())
        .map(Forest::isolated)
}

impl Forest {
    /// A forest that closes just its product relation.
    pub const fn isolated(shape: TreeShape) -> Self {
        Self { shape }
    }

    pub const fn shape(self) -> TreeShape {
        self.shape
    }

    pub fn layers(self) -> impl Iterator<Item = ForestLayer> {
        self.shape
            .layers_top_down()
            .map(|layer| ForestLayer { layer })
    }
}

/// A forest layer uses its sumcheck cofactor degree for grinding. This degree
/// also bounds the loss from any bottom-column parity residual (Lemma 4′).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForestLayer {
    layer: Layer,
}

impl ForestLayer {
    pub const fn geometry(self) -> Layer {
        self.layer
    }

    pub fn round_grind_bits<T: FieldTranscript<F128>>(
        self,
        _round: usize,
    ) -> Result<u32, BitzError> {
        Ok(round_pow_bits::<F128, T>(self.layer.quotient_degree())?)
    }
}

/// Difficulty before the child-selection draw: the multilinear combination
/// of the child values has total degree `arity_log`.
pub fn child_grind_bits<T: FieldTranscript<F128>>(layer: Layer) -> Result<u32, BitzError> {
    grind_bits_for_loss(
        u64::from(layer.arity_log()),
        T::challenge_set(),
        SECURITY_BITS,
    )
    .map_err(|_| BitzError::Grind)
}

/// `prod_h V_h`: `A - 1` products.
pub fn product(children: &[F128]) -> F128 {
    children
        .iter()
        .copied()
        .reduce(|product, child| product * child)
        .unwrap_or(F128::from_raw(1))
}

/// The child tables' multilinear extension at `selector`, low bit first, by
/// pairwise folding: `A - 1` products.
pub fn combine_children(children: &[F128], selector: &[F128]) -> F128 {
    let mut values = children.to_vec();
    combine_children_in_place(&ClearDomain, &mut values, selector).unwrap_or_default()
}

fn combine_children_in_place<D: ClaimDomain<F128>>(
    domain: &D,
    mut values: &mut [D::Value],
    selector: &[F128],
) -> Option<D::Value> {
    for &coordinate in selector {
        let pairs = values.len() / 2;
        for index in 0..pairs {
            // Iteration i copies children 2i and 2i+1 before writing slot i.
            // Every later source pair starts beyond slot i. Any traversal
            // change must preserve this invariant.
            let pair = values.as_chunks::<2>().0.get(index).cloned();
            if let (Some([low, high]), Some(output)) = (pair, values.get_mut(index)) {
                *output = domain.add(&low, &domain.scale(&domain.add(&low, &high), coordinate));
            }
        }
        values = values.split_at_mut(pairs).0;
    }
    values.first().cloned()
}

/// Runs Keccak `work` over the stage domain. A read the domain rejects stays
/// that domain error, ahead of the nonce the rejected round leaves unread; a
/// rejected check keeps its Keccak error.
pub(in crate::bitz) fn keccak_values<D: StageDomain, T>(
    domain: &mut D,
    work: impl FnOnce(&mut Gkr<'_, D>) -> Result<T, KeccakError>,
) -> Result<T, BitzError> {
    let mut values = Gkr::new(domain);
    let result = work(&mut values);
    match (result, values.failure()) {
        (Err(KeccakError::Verify(VerifierError::Truncated)), Some(read)) => {
            Err(BitzError::domain(read))
        }
        (result, _) => result.map_err(BitzError::from),
    }
}

/// `(prod children[..A-1], children[A-1])`, the leading products in slots.
fn split_product<D: ClaimDomain<F128>>(
    domain: &mut D,
    children: &[D::Value],
    mismatch: impl Fn() -> BitzError,
) -> Result<(D::Value, D::Value), BitzError> {
    let (last, rest) = children.split_last().ok_or_else(&mismatch)?;
    let (first, middle) = rest.split_first().ok_or_else(&mismatch)?;
    let mut prefix = first.clone();
    for child in middle {
        prefix = domain
            .product(prefix, child.clone())
            .map_err(|_| mismatch())?;
    }
    Ok((prefix, last.clone()))
}

/// The child point of a layer: `(j*, selector, z*)`, since child h of node
/// `(z, j)` is node `(A z + h, j)` and the column coordinates come first.
pub fn child_point(parent: &[F128], column_log: usize, selector: &[F128]) -> Vec<F128> {
    let (columns, rows) = parent.split_at(column_log.min(parent.len()));
    columns
        .iter()
        .chain(selector)
        .chain(rows)
        .copied()
        .collect()
}

/// Splits a leaf point of the forest's column-low order into the bit table's
/// row and column coordinates.
pub fn leaf_point(point: &[F128], column_log: usize) -> LeafPoint {
    let (columns, rows) = point.split_at(column_log.min(point.len()));
    LeafPoint {
        rows: rows.to_vec(),
        columns: columns.to_vec(),
    }
}

/// Verify a proof holding one isolated forest, for benchmarks and the arity comparison.
#[cfg(feature = "test-utils")]
pub fn verify_forest_proof<T: FieldTranscript<F128>>(
    shape: TreeShape,
    root: ForestClaim,
    proof: &[u8],
    transcript: &mut T,
) -> Result<(LeafPoint, F128), BitzError> {
    let mut reader = Stream::new(proof, 0);
    let reads = (&mut reader, &mut ClearDomain);
    let leaf = verify_isolated_forest(Forest::isolated(shape), root, reads, transcript)?;
    reader.finish().map_err(BitzError::wire)?;
    Ok(leaf)
}

#[cfg(feature = "test-utils")]
fn verify_isolated_forest<T: FieldTranscript<F128>>(
    forest: Forest,
    root: ForestClaim,
    (reader, domain): (&mut Stream<'_>, &mut ClearDomain),
    transcript: &mut T,
) -> Result<(LeafPoint, F128), BitzError> {
    let column_log = usize::from(forest.shape().column_log());
    let mut root = root;
    let mut scratch = Scratch::default();
    for (layer_index, boundary) in forest.layers().enumerate() {
        let layer = boundary.geometry();
        let reads = (&mut *reader, &mut *domain, (layer_index, false));
        let channel = LayerVerifier::new(reads, transcript, &mut scratch, |round| {
            boundary.round_grind_bits::<T>(round)
        });
        root = channel.verify(
            (root, layer.parent_vars(), layer.quotient_degree()),
            layer.arity_log() as usize,
            child_grind_bits::<T>(layer),
            column_log,
        )?;
    }
    Ok((leaf_point(&root.point, column_log), root.value))
}

/// Reduce the batched root to one evaluation of the padded leaf table.
pub(in crate::bitz) fn verify_forest<T: FieldTranscript<F128>, D: StageDomain>(
    batch: Batch<'_>,
    mut root: ForestClaim<D::Value>,
    (reader, domain): (&mut Stream<'_>, &mut D),
    transcript: &mut T,
) -> Result<ForestClaim<D::Value>, BitzError> {
    let mut scratch = Scratch::default();
    for layer in batch.layers() {
        let reads = (&mut *reader, &mut *domain);
        root = verify_layer(batch, layer, root, reads, transcript, &mut scratch)?;
    }
    Ok(root)
}

fn verify_layer<T: FieldTranscript<F128>, D: StageDomain>(
    batch: Batch<'_>,
    layer: BatchLayer,
    root: ForestClaim<D::Value>,
    (reader, domain): (&mut Stream<'_>, &mut D),
    transcript: &mut T,
    scratch: &mut Scratch<D::Value>,
) -> Result<ForestClaim<D::Value>, BitzError> {
    let reads = (reader, domain, (layer.index(), false));
    LayerVerifier::new(reads, transcript, scratch, |round| {
        layer.round_grind_bits::<T>(round)
    })
    .verify(
        (root, layer.parent_vars(), ARITY),
        ARITY_LOG,
        layer.child_grind_bits::<T>(),
        batch.column_log(),
    )
}

pub(in crate::bitz) fn borrow_cursor<'a, 'wire>(
    cursor: &'a RefCell<&mut Stream<'wire>>,
) -> Result<RefMut<'a, Stream<'wire>>, BitzError> {
    let stream = cursor.try_borrow_mut().map_err(|_| BitzError::PointShape)?;
    Ok(RefMut::map(stream, |stream| &mut **stream))
}

type ChainEnds<'p, V> = (ForestClaim<V>, VerificationClaim<'p, V>);

pub(in crate::bitz) fn verify_chains<'p, T: FieldTranscript<F128>, D: StageDomain>(
    batch: Batch<'_>,
    plan: Chains<'_>,
    mut root: ForestClaim<D::Value>,
    (bitz, domain): (&RefCell<&mut Stream<'_>>, &mut D),
    adapter: &mut Adapter<'_, T, D::Value>,
    mut keccak: VerificationClaim<'p, D::Value>,
) -> Result<ChainEnds<'p, D::Value>, BitzError> {
    let mut scratch = Scratch::default();
    for tick in plan.ticks() {
        match (tick.bitz, tick.keccak) {
            (Some(layer), Some(_)) => {
                root = tick.verify(
                    batch,
                    layer,
                    root,
                    (bitz, &mut *domain),
                    adapter,
                    &mut keccak,
                    &mut scratch,
                )?;
            }
            (Some(layer), None) => {
                root = verify_layer(
                    batch,
                    layer,
                    root,
                    (&mut *borrow_cursor(bitz)?, &mut *domain),
                    adapter.transcript(),
                    &mut scratch,
                )?;
            }
            (None, Some(_)) => {
                let claim = keccak_values(domain, |values| {
                    keccak
                        .verify_layer(adapter, values)
                        .map_err(KeccakError::Verify)
                });
                adapter.check_error()?;
                keccak = claim?;
            }
            (None, None) => return Err(BitzError::PointShape),
        }
    }
    Ok((root, keccak))
}

impl Tick {
    #[expect(
        clippy::too_many_arguments,
        reason = "one tick uses both chains' readers and mutable state"
    )]
    fn verify<T: FieldTranscript<F128>, D: StageDomain>(
        self,
        batch: Batch<'_>,
        layer: BatchLayer,
        root: ForestClaim<D::Value>,
        (bitz, domain): (&RefCell<&mut Stream<'_>>, &mut D),
        adapter: &mut Adapter<'_, T, D::Value>,
        keccak: &mut VerificationClaim<'_, D::Value>,
        scratch: &mut Scratch<D::Value>,
    ) -> Result<ForestClaim<D::Value>, BitzError> {
        if root.point.len() != layer.parent_vars() {
            return Err(BitzError::PointShape);
        }
        let lone_grind = |round| layer.round_grind_bits::<T>(round);
        let lone = (layer.index(), false);
        let prologue = keccak_values(domain, |values| {
            keccak
                .layer_prologue(adapter, values)
                .map_err(KeccakError::Verify)
        });
        adapter.check_error()?;
        let (mu, kappa, product_value) = prologue?;
        let alpha_b = adapter.sample();
        let alpha_k = adapter.sample();
        adapter.check_error()?;
        // The padding rule leaves input claims unchanged, so hidden claims enter linearly.
        let mut inputs = [F128::default(); 2];
        if D::WIRE_VALUES {
            for (input, value) in inputs.iter_mut().zip([&root.value, &product_value]) {
                *input = *clear_ref(value, BITZ).map_err(BitzError::domain)?;
            }
        }
        let prelude = self.prelude(inputs, [alpha_b, alpha_k])?;
        let grind = |round| {
            let (_, bits) = self
                .shared_rounds::<T>()
                .nth(round)
                .ok_or(BitzError::PointShape)??;
            Ok(bits)
        };
        let mut point = Vec::with_capacity(prelude.max_num_vars);
        let mut value = domain.constant(prelude.claimed_sum);
        if !D::WIRE_VALUES {
            value = domain.add(&domain.scale(&root.value, alpha_b), &value);
            value = domain.add(&domain.scale(&product_value, alpha_k), &value);
        }
        {
            let mut stream = borrow_cursor(bitz)?;
            let reads = (&mut *stream, &mut *domain, (layer.index(), true));
            let mut rounds = LayerVerifier::new(reads, adapter.transcript(), scratch, grind);
            for (round, degree) in self.shared_degrees().enumerate() {
                let challenge;
                (challenge, value) = rounds.fold(round, degree, WireFormat::Compressed, &value)?;
                point.push(challenge);
            }
        }

        let mismatch = || BitzError::TickProduct {
            layer: layer.index(),
        };
        LayerVerifier::new(
            (&mut *borrow_cursor(bitz)?, &mut *domain, lone),
            adapter.transcript(),
            scratch,
            lone_grind,
        )
        .absorb_children(ARITY_LOG)?;
        let (prefix, last) = split_product(domain, &scratch.children, mismatch)?;
        let mut bitz_term = Sum::new(domain.constant(F128::default()));
        bitz_term
            .add_product(domain, prefix, last)
            .map_err(BitzError::domain)?;
        let terminals = keccak_values(domain, |values| {
            keccak
                .layer_terminals(adapter, values)
                .map_err(KeccakError::Verify)
        })?;
        adapter.check_error()?;
        let bitz_point = point
            .get(..layer.parent_vars())
            .ok_or(BitzError::PointShape)?;
        let keccak_point = point
            .get(..self.keccak_rounds())
            .ok_or(BitzError::PointShape)?;
        let (pack_point, local) = keccak_point
            .split_at_checked(keccak.pack_segment_point().len())
            .ok_or(BitzError::PointShape)?;
        let local = local.try_into().map_err(|_| BitzError::PointShape)?;
        let ((affine, (x, y), weight), lanes, bit_point) = keccak
            .layer_term(&Gkr::new(&mut *domain), kappa, &terminals, local)
            .map_err(KeccakError::Verify)?;
        let mut keccak_term = Sum::new(affine);
        keccak_term
            .add_product(domain, x, y)
            .map_err(BitzError::domain)?;
        let keccak_term = keccak_term.scale(domain, weight);
        let bitz_scale = prelude.member_output_scale(0, &point)? * eq(&root.point, bitz_point)?;
        let bitz_term = bitz_term.scale(domain, bitz_scale);
        let keccak_scale =
            prelude.member_output_scale(1, &point)? * eq(keccak.pack_segment_point(), pack_point)?;
        let keccak_term = keccak_term.scale(domain, keccak_scale);
        let mut terms = bitz_term.scale(domain, alpha_b);
        terms.include(domain, &keccak_term, alpha_k);
        terms.check(domain, &value).map_err(|_| mismatch())?;

        let next = LayerVerifier::new(
            (&mut *borrow_cursor(bitz)?, &mut *domain, lone),
            adapter.transcript(),
            scratch,
            lone_grind,
        )
        .draw_child(
            bitz_point,
            ARITY_LOG,
            layer.child_grind_bits::<T>()?,
            batch.column_log(),
        )?;
        keccak
            .set_pack_segment_point(pack_point)
            .map_err(KeccakError::Verify)?;
        let keccak_domain = &mut Gkr::new(&mut *domain);
        keccak.layer_draw(adapter, keccak_domain, mu, terminals, &lanes, bit_point);
        adapter.check_error()?;
        Ok(next)
    }
}

/// Reads one layer's rounds and children, naming each to the domain with the
/// layer index and whether the rounds are a shared tick's.
struct LayerVerifier<'a, 'proof, T, R, D: ClaimDomain<F128>> {
    round_grind_bits: R,
    reader: &'a mut Stream<'proof>,
    domain: &'a mut D,
    layer: (usize, bool),
    transcript: &'a mut T,
    scratch: &'a mut Scratch<D::Value>,
}

/// The last message's wire fields and the domain's values of the last children.
struct Scratch<V> {
    wire: Vec<F128>,
    children: Vec<V>,
}

impl<V> Default for Scratch<V> {
    fn default() -> Self {
        Self {
            wire: Vec::new(),
            children: Vec::new(),
        }
    }
}

impl<'a, 'proof, T, R, D> LayerVerifier<'a, 'proof, T, R, D>
where
    T: FieldTranscript<F128>,
    R: Fn(usize) -> Result<u32, BitzError>,
    D: StageDomain,
{
    fn new(
        (reader, domain, layer): (&'a mut Stream<'proof>, &'a mut D, (usize, bool)),
        transcript: &'a mut T,
        scratch: &'a mut Scratch<D::Value>,
        round_grind_bits: R,
    ) -> Self {
        Self {
            round_grind_bits,
            reader,
            domain,
            layer,
            transcript,
            scratch,
        }
    }

    /// The eq-factored rounds at `root.point`, of cofactor width `degree`, then the
    /// child product. A zero-variable layer compares its claim with the product directly.
    fn verify(
        mut self,
        (root, rounds, degree): (ForestClaim<D::Value>, usize, usize),
        arity_log: usize,
        bits: Result<u32, BitzError>,
        column_log: usize,
    ) -> Result<ForestClaim<D::Value>, BitzError> {
        if root.point.len() != rounds {
            return Err(BitzError::PointShape);
        }
        let bits = bits?;
        let mut bound = Vec::with_capacity(rounds);
        let mut value = root.value;
        for (round, &tau) in root.point.iter().enumerate() {
            let challenge;
            let format = WireFormat::EqFactored { tau };
            (challenge, value) = self.fold(round, degree, format, &value)?;
            bound.push(challenge);
        }
        self.absorb_children(arity_log)?;
        let layer = self.layer.0;
        let mismatch = || BitzError::LayerProduct { layer };
        let (prefix, last) = split_product(self.domain, &self.scratch.children, mismatch)?;
        (self.domain.product_into(prefix, last, value)).map_err(|_| mismatch())?;
        self.draw_child(&bound, arity_log, bits, column_log)
    }

    /// Reads round `round`'s `width` coefficients and folds `claim` at its challenge.
    fn fold(
        &mut self,
        round: usize,
        width: usize,
        format: WireFormat<F128>,
        claim: &D::Value,
    ) -> Result<(F128, D::Value), BitzError> {
        let bits = (self.round_grind_bits)(round)?;
        let (bytes, nonce) = self
            .reader
            .round(width, difficulty(bits)?)
            .map_err(BitzError::wire)?;
        let (layer, joint) = self.layer;
        ExponentSend::Round {
            layer,
            round,
            joint,
        }
        .receive(self.domain, width);
        self.scratch.wire.clear();
        self.scratch.wire.extend(bytes.lanes().map(F128::from_raw));
        self.transcript.append_private(&self.scratch.wire);
        self.transcript
            .check_public_grind(bits, nonce.map(u64::from))
            .map_err(|_| SumcheckError::ProofOfWorkRejected { round })?;
        let challenge = self.transcript.challenge().map_err(SumcheckError::from)?;
        let sent = self
            .domain
            .coefficients(&self.scratch.wire)
            .map_err(BitzError::domain)?;
        let value = round::evaluate(&*self.domain, format, &sent, claim, challenge);
        Ok((challenge, value.ok_or(BitzError::PointShape)?))
    }

    fn absorb_children(&mut self, arity_log: usize) -> Result<(), BitzError> {
        let arity = 1 << arity_log;
        let (bytes, _) = self.reader.round(arity, None).map_err(BitzError::wire)?;
        let layer = self.layer.0;
        ExponentSend::Children { layer }.receive(self.domain, arity);
        let Scratch { wire, children } = &mut *self.scratch;
        wire.clear();
        wire.extend(bytes.lanes().map(F128::from_raw));
        absorb(self.transcript, &Fields128::new(wire.as_slice(), arity)?);
        let values = self
            .domain
            .coefficients(wire.as_slice())
            .map_err(BitzError::domain)?;
        children.clear();
        children.extend_from_slice(&values);
        Ok(())
    }

    fn draw_child(
        &mut self,
        bound: &[F128],
        arity_log: usize,
        bits: u32,
        column_log: usize,
    ) -> Result<ForestClaim<D::Value>, BitzError> {
        let nonce = self
            .reader
            .nonce(difficulty(bits)?)
            .map_err(BitzError::wire)?
            .map(u64::from);
        self.transcript.check_public_grind(bits, nonce)?;
        let selector = self.transcript.challenge_vector(arity_log)?;
        let children = &mut self.scratch.children;
        let value = combine_children_in_place(&*self.domain, children, &selector);
        Ok(ForestClaim {
            point: child_point(bound, column_log, &selector),
            value: value.ok_or(BitzError::PointShape)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{verify_forest, verify_layer, Batch, Chains, ForestClaim, Stream, F128};
    use crate::{
        bitz::{
            exponent::{batch::ARITY, proof::ProofWriter},
            plan::{BitzVersion, Levels},
        },
        transcript::{absorb, BinaryJoltTranscript, Fields128},
    };
    use jolt_transcript::{
        protocol_tag, session_id, ClearDomain, FieldTranscript, KeepChallenges, PrivateChannel,
        ProverTranscript, ScriptedTranscript,
    };

    use std::error::Error;

    // keep: (d) The lone BitZ tick consumes the standalone layer wire and leaves the same state.
    #[test]
    fn lone_bitz_tick_matches_the_standalone_layer() -> Result<(), Box<dyn Error>> {
        let levels = Levels::checked(3, &[2], &BitzVersion::DEFAULT)?;
        let batch = Batch::new(&levels);
        let tick = Chains::new(Some(&levels), None)
            .ticks()
            .next()
            .ok_or("layer")?;
        let layer = tick.bitz.ok_or("BitZ step")?;
        let initial = ScriptedTranscript::<BinaryJoltTranscript, F128, _>::from_native_session(
            &session_id(),
            &protocol_tag(b"bitz-lone-tick"),
            KeepChallenges,
        );
        let root = ForestClaim {
            point: vec![F128::from_raw(19)],
            value: F128::default(),
        };
        let mut prover = initial.fork();
        let mut writer = ProofWriter::default();
        crate::transcript::bind_derived_clear_hook(&mut prover, &root.value);
        let round = [F128::default(); ARITY];
        writer.values(&round);
        prover.append_private(&round);
        let bits = layer.round_grind_bits::<BinaryJoltTranscript>(0)?;
        writer.nonce(bits, prover.public_grind(bits)?)?;
        let _round_challenge: F128 = prover.challenge()?;
        writer.values(&round);
        absorb(&mut prover, &Fields128::new(&round, ARITY)?);
        let bits = layer.child_grind_bits::<BinaryJoltTranscript>()?;
        writer.nonce(bits, prover.public_grind(bits)?)?;
        let wire = writer.finish();
        let run = |standalone| -> Result<_, Box<dyn Error>> {
            let mut verifier = initial.fork();
            let mut reader = Stream::new(&wire, 0);
            let reads = (&mut reader, &mut ClearDomain);
            let claim = if standalone {
                verify_forest(batch, root.clone(), reads, &mut verifier)?
            } else {
                verify_layer(
                    batch,
                    layer,
                    root.clone(),
                    reads,
                    &mut verifier,
                    &mut Default::default(),
                )?
            };
            reader.finish()?;
            let next: F128 = verifier.challenge()?;
            Ok((
                claim,
                verifier.events().to_vec(),
                verifier.grinds().to_vec(),
                next,
            ))
        };
        let standalone = run(true)?;
        let lone = run(false)?;
        if standalone != lone {
            return Err(format!(
                "standalone replay {standalone:?} differs from lone tick {lone:?}"
            )
            .into());
        }
        Ok(())
    }
}
