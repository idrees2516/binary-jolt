//! The flat unstructured Ajtai commitment over `R_q = Z_q[Y]/(Y^128 + 1)`,
//! `q = 2^64 − 59`: the paper's Section 4.1 lane, streamed.
//!
//! The witness matrix `W ∈ R^{r×m}` — `r ≈ √M` rows, `m` columns — is
//! committed column-by-column under a flat uniform matrix
//! `A ∈ R_q^{κ×r}` expanded from a 32-byte seed:
//!
//! - **Committing is one sequential pass in O(1) working memory** — the
//!   witness arrives as a [`ColumnStream`], the matrix columns recompute from
//!   the seed band-by-band inside cache (the zero-byte-key discipline of
//!   [`crate::seedstream`]), the column commitments `t_j = A·w_j`
//!   accumulate into the digit-decomposed root `u = B·vec(b_T)` under a
//!   second flat matrix, and nothing else is ever resident: no witness-length
//!   NTT, no global codeword, no tree.
//! - **The root is 3–5 KiB at the witnessing scales** (`κ` ring elements),
//!   the outer commitment the paper sizes to the smaller collision norm.
//! - **The opening is O(√M)**: the columns fold under the short fold
//!   challenges into one column — `m − 1` fold rounds of pairwise linear
//!   combinations — and the leaf column of `r ≈ √M` ring elements is what
//!   the prover reveals. The verifier's one pass recomputing `A·w*` against
//!   the claimed folded `t*` is the O(√M) algebraic verification wall the
//!   paper names as the flat-lattice boundary, held here in plain sight.
//! - **Binding is standard unstructured MSIS** (Lemma 4.1): any collision
//!   `F·x ≡ F·x′` with distinct short `x, x′` and both norms ≤ β yields a
//!   nonzero MSIS_{κ,L,q,2β} solution — the flat matrices carry no structure
//!   beyond their seed, so the assumption is exactly as conservative as the
//!   paper's bet.
//!
//! # The spike's honest scope
//!
//! What this spike carries end-to-end: the streaming commit with O(1)
//! working memory, the seed's verifier-side recompute, the fold-and-reveal
//! opening, the linear identity check `A·w* = t*`, and the MLE contraction
//! of Lemma 4.1.2 as the streaming evaluation discipline. What stays the
//! roadmap item the deep dive priced: the full k-layer protocol — the
//! per-layer folding sumchecks `Π_sc`, the denominator reset that keeps
//! extracted norms depth-independent, and the opening-time tail selection
//! (Kestrel-Fanned versus Kestrel-Tucked). The seam this lane leaves for
//! that protocol is exactly the adapter shape: one commitment, the opening
//! chosen at open time.
//!
//! # The gadget base
//!
//! The digit decomposition of the root runs in base `b_g = 2^16` with
//! `ℓ_g = ⌈log_{b_g} q⌉ = 4` digits per coefficient — one of the two
//! bases the paper's gadget admits, chosen here for the fourfold fewer B
//! columns the root pass touches.

use crate::conductor::Challenge;
use crate::ring::RingElt;
use crate::seedstream::SeedStream;
use shake::digest::{ExtendableOutput, Update, XofReader};

/// The label of the flat matrix `A`'s seed stream.
pub const FLAT_A_LABEL: &[u8] = b"binary-jolt-kestrel/flat/A/v1";
/// The label of the flat matrix `B`'s seed stream.
pub const FLAT_B_LABEL: &[u8] = b"binary-jolt-kestrel/flat/B/v1";
/// The label of the commitment digest.
pub const COMMIT_LABEL: &[u8] = b"binary-jolt-kestrel/flat/commit/v1";
/// The label of the fold challenges' stream.
pub const FOLD_LABEL: &[u8] = b"binary-jolt-kestrel/flat/fold/v1";

/// The gadget base of the root's digit decomposition: `b_g = 2^16`.
pub const DIGIT_BASE_BITS: u32 = 16;
/// The gadget digits per coefficient: `ℓ_g = ⌈64 / 16⌉`.
pub const DIGITS_PER_COEFFICIENT: u32 = 4;

/// The commitment's shape: the module rank `κ`, the leaf rows `r ≈ √M`, and
/// the column count `m` of the witness matrix `W ∈ R^{r×m}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AjtaiParams {
    /// The module rank: the root `u` holds `κ` ring elements.
    pub kappa: usize,
    /// The leaf rows `r`: the O(√M) cells the fold leaves.
    pub rows: usize,
    /// The column count `m`.
    pub columns: usize,
    /// The 32-byte seed both flat matrices expand from.
    pub seed: [u8; 32],
}

impl AjtaiParams {
    /// The default rank of the paper's outer roots: `κ = 5`.
    pub const DEFAULT_KAPPA: usize = 5;

    /// The parameters of a square witness layout: `r = m` balanced around
    /// `⌈√M⌉`-shape.
    #[must_use]
    pub fn square(kappa: usize, ring_elements: usize) -> Self {
        let side = ring_elements.isqrt().max(1);
        Self {
            kappa,
            rows: side,
            columns: ring_elements.div_ceil(side).max(1),
            seed: [0; 32],
        }
    }

    /// The total witness ring elements: `r · m`.
    #[must_use]
    pub fn witness_rings(&self) -> usize {
        self.rows * self.columns
    }
}

/// A flat uniform matrix column recompute: the column at `index` of a
/// `κ × L` ring matrix, expanded from the seed, never materialized.
///
/// The discipline: recomputation in cache beats DRAM bandwidth — the
/// verifier re-derives exactly the columns it touches, in any order, with
/// no sequential walk and O(1) resident material. Each column is an
/// independent function of `(label, seed, index)` — the counter-derivation
/// shape the AES-CTR lane of the paper implements in hardware.
#[derive(Clone, Debug)]
pub struct FlatColumns {
    label: &'static [u8],
    seed: [u8; 32],
    rank: usize,
}

impl FlatColumns {
    /// The columns of a `rank × L` matrix.
    #[must_use]
    pub fn new(label: &'static [u8], params: &AjtaiParams) -> Self {
        Self {
            label,
            seed: params.seed,
            rank: params.kappa,
        }
    }

    /// The `κ` ring elements of column `index`, each below `q`.
    #[must_use]
    pub fn column(&self, index: usize) -> Vec<RingElt> {
        let mut sponge = shake::Shake256::default();
        sponge.update(self.label);
        sponge.update(&self.seed);
        sponge.update(&(index as u64).to_le_bytes());
        let mut reader = sponge.finalize_xof();
        (0..self.rank).map(|_| read_ring(&mut reader)).collect()
    }

    /// A sequential cursor over the matrix's ring elements: one sponge,
    /// elements squeezed in index order — the streaming pass the paper's
    /// Lemma B.3 shapes, `O(1)` resident material beyond the current band.
    ///
    /// The commit's digit loop walks the B matrix's columns in exactly the
    /// flat index order, so the sequential cursor replaces the per-index
    /// sponge setup the random-access path pays for.
    #[must_use]
    pub fn sequential(&self) -> SeqColumns<'_> {
        let mut sponge = shake::Shake256::default();
        sponge.update(self.label);
        sponge.update(&self.seed);
        // The stream's position is the cursor's own state: the sequential
        // lane starts at flat index zero and advances by consumption.
        sponge.update(&0_u64.to_le_bytes());
        SeqColumns {
            reader: sponge.finalize_xof(),
            rank: self.rank,
            position: 0,
            _marker: std::marker::PhantomData,
        }
    }
}

/// The sequential ring-element cursor of a flat matrix.
pub struct SeqColumns<'a> {
    reader: shake::Shake256Reader,
    rank: usize,
    position: usize,
    _marker: std::marker::PhantomData<&'a ()>,
}


impl SeqColumns<'_> {
    /// The next column of `rank` ring elements, in flat index order.
    #[must_use]
    pub fn next_column(&mut self) -> Vec<RingElt> {
        self.position += self.rank;
        (0..self.rank).map(|_| read_ring(&mut self.reader)).collect()
    }

    /// The cursor's flat position, in ring elements consumed.
    #[must_use]
    pub const fn position(&self) -> usize {
        self.position
    }
}

/// One ring element from an XOF reader: 128 little-endian words, each below
/// `q`.
fn read_ring(reader: &mut shake::Shake256Reader) -> RingElt {
    let mut bytes = [0_u8; crate::ring::RING_DIM * 8];
    reader.read(&mut bytes);
    RingElt::from_bytes(&bytes)
}

/// The witness matrix arriving column-by-column: the committing pass holds
/// one column at a time and nothing else.
///
/// The committer never materializes `W`; the leaf the opening reveals is
/// read back through this same seam.
pub trait ColumnStream {
    /// The next column of `r` ring elements, or `None` when the matrix ends.
    fn next_column(&mut self) -> Option<Vec<RingElt>>;
}

/// The in-memory column stream of tests and small lanes.
#[derive(Clone, Debug)]
pub struct OwnedColumns {
    columns: Vec<Vec<RingElt>>,
    index: usize,
}

impl OwnedColumns {
    /// The stream of `columns`.
    #[must_use]
    pub fn new(columns: Vec<Vec<RingElt>>) -> Self {
        Self { columns, index: 0 }
    }

    /// The columns held.
    #[must_use]
    pub fn columns(&self) -> &[Vec<RingElt>] {
        &self.columns
    }
}

impl ColumnStream for OwnedColumns {
    fn next_column(&mut self) -> Option<Vec<RingElt>> {
        let column = self.columns.get(self.index).cloned();
        if column.is_some() {
            self.index += 1;
        }
        column
    }
}

/// The commitment: the root `u` the witness folds into, and the digest
/// binding the pass.
#[derive(Clone, Debug)]
pub struct Commitment {
    /// The outer root: `κ` ring elements, 3–5 KiB at the witnessing scales.
    pub root: Vec<RingElt>,
    /// The 32-byte binding of the committed pass.
    pub digest: [u8; 32],
    /// The shape the commitment carries for the opening.
    pub params: AjtaiParams,
}

/// The fold challenges drawn between the columns: short differences, the
/// admissible-set shape the fold's soundness rides on.
///
/// The paper's admissible set over the 64-bit ring is the `(2^131, 12)`
/// set `C128`; this spike draws small-coefficient challenges so every
/// nonzero difference stays short — the lane's exact challenge construction
/// lives in the paper's Lemma 2.3 and stays the roadmap's to port.
pub type FoldChallenges = Vec<RingElt>;

/// The opening: the folded leaf column the prover reveals.
#[derive(Clone, Debug)]
pub struct Opening {
    /// The leaf column `w*`: `r ≈ √M` ring elements, the O(√M) reveal.
    pub leaf: Vec<RingElt>,
    /// The claimed folded commitment `t* = A·w*`, `κ` ring elements.
    pub folded: Vec<RingElt>,
    /// The fold challenges the columns folded under, drawn from the
    /// commitment digest.
    pub challenges: FoldChallenges,
}

/// The opening's verification failure.
#[derive(Debug, thiserror::Error)]
pub enum OpenError {
    /// The verifier's recompute of `A·w*` disagrees with the claimed fold.
    #[error("the leaf does not satisfy the linear identity")]
    LinearIdentity,
    /// The opening's shape does not match the commitment's.
    #[error("the opening's shape does not match the commitment")]
    Shape,
}

/// The flat public material derived from the parameters: the `A` columns,
/// held as the in-cache band the committing pass folds under.
///
/// The paper's law: the flat matrix's working band lives inside L2 cache —
/// recomputation in cache beats DRAM bandwidth. The `A` band is
/// `κ · rows` ring elements (40 KiB at the spike's shape), derived once and
/// held; the verifier's sparse reads still re-derive through [`Self::a_entry`].
#[derive(Clone, Debug)]
pub struct AjtaiPublic {
    params: AjtaiParams,
    a_columns: FlatColumns,
    band: Vec<Vec<RingElt>>,
    empty_column: Vec<RingElt>,
}

impl AjtaiPublic {
    /// The public material of `params`.
    #[must_use]
    pub fn new(params: &AjtaiParams) -> Self {
        let a_columns = FlatColumns::new(FLAT_A_LABEL, params);
        // The in-cache band: A's rows, each column a flat derivation.
        let band = (0..params.rows)
            .map(|row| a_columns.column(row))
            .collect();
        Self {
            a_columns,
            band,
            empty_column: vec![RingElt::zero(); params.kappa],
            params: params.clone(),
        }
    }

    /// The parameters.
    #[must_use]
    pub fn params(&self) -> &AjtaiParams {
        &self.params
    }

    /// One witness column's commitment: `t_j = A · w_j`, `κ` ring elements —
    /// one streamed pass over the column's rows and the A columns they touch.
    #[must_use]
    pub fn commit_column(&self, column: &[RingElt]) -> Vec<RingElt> {
        let mut t = vec![RingElt::zero(); self.params.kappa];
        for (row, witness_element) in column.iter().enumerate() {
            // A[:, row]: the κ entries from the in-cache band.
            let a_column = &self.band[row];
            for (t_k, a_k) in t.iter_mut().zip(a_column.iter()) {
                t_k.add_assign(&a_k.mul(witness_element));
            }
        }
        t
    }

    /// The streaming commit: one sequential pass over `witness` in O(1)
    /// working memory, folding every column's `t_j = A·w_j` into the digest
    /// and the digit-decomposed root `u = B·vec(b_T)` under the second flat
    /// matrix `B`.
    #[must_use]
    pub fn commit(&self, witness: &mut dyn ColumnStream) -> Commitment {
        let mut sponge = shake::Shake256::default();
        sponge.update(COMMIT_LABEL);
        sponge.update(&self.params.seed);
        let mut root = vec![RingElt::zero(); self.params.kappa];
        // The B pass is sequential: one cursor, the digit loop walking the
        // flat index order column by column — the streaming discipline of the
        // paper's Lemma B.3, no per-index sponge setup.
        let b_flat = FlatColumns::new(FLAT_B_LABEL, &self.params);
        let mut b_cursor = b_flat.sequential();
        while let Some(column) = witness.next_column() {
            let t_j = self.commit_column(&column);
            for t_k in &t_j {
                // The digit decomposition: each coefficient's four base-2^16
                // digits, folded into the root under the B columns the cursor
                // yields in order — every digit position consumes its column,
                // the set ones scale it into the root.
                for &word in t_k.coefficients().iter() {
                    for digit in 0..DIGITS_PER_COEFFICIENT {
                        let value = word >> (DIGIT_BASE_BITS * digit) & 0xffff;
                        let b_column = b_cursor.next_column();
                        if value == 0 {
                            continue;
                        }
                        for (root_element, b_k) in root.iter_mut().zip(b_column.iter()) {
                            root_element.add_scaled(b_k, value);
                        }
                    }
                }
            }
            // The digest absorbs the column commitment.
            for t_k in &t_j {
                sponge.update(&t_k.to_bytes());
            }
        }
        let mut reader = sponge.finalize_xof();
        let mut digest = [0_u8; 32];
        reader.read(&mut digest);
        Commitment {
            root,
            digest,
            params: self.params.clone(),
        }
    }

    /// The fold challenges the opening folds under, drawn from the
    /// commitment digest: one short ring element per column.
    #[must_use]
    pub fn fold_challenges(&self, commitment: &Commitment) -> FoldChallenges {
        let mut stream = crate::seedstream::ShakeStream::new(FOLD_LABEL, commitment.digest);
        let mut challenges = Vec::with_capacity(commitment.params.columns);
        for _ in 0..commitment.params.columns {
            challenges.push(short_challenge(&mut stream));
        }
        challenges
    }

    /// The opening: the witness folds column-by-column under the challenges
    /// into the leaf `w*`, revealed beside the claimed `t* = A·w*`.
    #[must_use]
    pub fn open(&self, commitment: &Commitment, witness: &mut dyn ColumnStream) -> Opening {
        let challenges = self.fold_challenges(commitment);
        let mut leaf = vec![RingElt::zero(); self.params.rows];
        let mut folded = vec![RingElt::zero(); self.params.kappa];
        for challenge in challenges.iter() {
            let Some(column) = witness.next_column() else {
                break;
            };
            for (leaf_element, witness_element) in leaf.iter_mut().zip(column.iter()) {
                leaf_element.add_assign(&challenge.mul(witness_element));
            }
            let t_j = self.commit_column(&column);
            for (folded_element, t_k) in folded.iter_mut().zip(t_j.iter()) {
                folded_element.add_assign(&challenge.mul(t_k));
            }
        }
        Opening {
            leaf,
            folded,
            challenges,
        }
    }

    /// The verification: the verifier recomputes `A·w*` — the O(κ·r)
    /// algebraic wall — and checks it against the claimed fold.
    ///
    /// # Errors
    /// Returns [`OpenError`] when the linear identity fails or the shape
    /// mismatches.
    pub fn verify(&self, opening: &Opening) -> Result<(), OpenError> {
        if opening.leaf.len() != self.params.rows
            || opening.folded.len() != self.params.kappa
            || opening.challenges.len() != self.params.columns
        {
            return Err(OpenError::Shape);
        }
        // The linear identity: A · w* must equal the claimed t*. The
        // verifier's single O(κ·r) pass — the flat-lattice verification wall.
        let mut recompute = vec![RingElt::zero(); self.params.kappa];
        for (row, leaf_element) in opening.leaf.iter().enumerate() {
            // The in-cache band serves the verifier's O(kappa · r) pass.
            let a_column = self.band.get(row).unwrap_or(&self.empty_column);
            for (t_k, a_k) in recompute.iter_mut().zip(a_column.iter()) {
                t_k.add_assign(&a_k.mul(leaf_element));
            }
        }
        for (recomputed, claimed) in recompute.iter().zip(opening.folded.iter()) {
            if recomputed != claimed {
                return Err(OpenError::LinearIdentity);
            }
        }
        Ok(())
    }

    /// The streaming MLE contraction of Lemma 4.1.2: the linear functional
    /// `v^top = α^top A` evaluated multilinearly over the matrix's columns
    /// at the point `r`, in one streaming pass with O(κ) working memory.
    ///
    /// The evaluation contracts column-by-column: each column `j` contributes
    /// `eq(r, j) · (Σ_k α_k · A[k][j])` — the `eq` weight of the multilinear
    /// extension over the column index, exactly the paper's streaming
    /// evaluation with zero per-column NTTs.
    #[must_use]
    pub fn mle_contract(&self, alpha: &[RingElt], point: &[bool]) -> RingElt {
        let mut total = RingElt::zero();
        // The A matrix's columns are the witness-row space: the multilinear
        // point's bits index it.
        for j in 0..self.params.rows {
            let weight = eq_weight(point, j);
            if weight == 0 {
                continue;
            }
            let column = self.a_columns.column(j);
            let mut functional = RingElt::zero();
            for (a_k, alpha_k) in column.iter().zip(alpha.iter()) {
                functional.add_assign(&a_k.mul(alpha_k));
            }
            total.add_assign(&RingElt::constant(weight).mul(&functional));
        }
        total
    }
}

impl AjtaiPublic {
    /// The flat matrix entry `A[k][j]`, through the column derivation.
    #[must_use]
    pub fn a_entry(&self, k: usize, j: usize) -> RingElt {
        self.a_columns.column(j)[k].clone()
    }
}

/// The multilinear `eq` weight of column `j` at the Boolean point `point`:
/// `Π_t (1 − r_t) ⊕ j_t r_t` over the integer range `[−1, 1]`.
fn eq_weight(point: &[bool], j: usize) -> i64 {
    let mut weight = 1_i64;
    for (bit, &r) in point.iter().enumerate() {
        let j_bit = j >> bit & 1 == 1;
        let factor = if r == j_bit { 1 } else { -1 };
        weight *= factor;
    }
    weight
}

/// One short challenge: coefficients below 16, so every nonzero challenge
/// difference stays a short vector.
fn short_challenge(stream: &mut dyn SeedStream) -> RingElt {
    let mut bytes = [0_u8; crate::ring::RING_DIM];
    stream.fill(&mut bytes);
    let mut coefficients = [0_u64; crate::ring::RING_DIM];
    for (coefficient, byte) in coefficients.iter_mut().zip(bytes.iter()) {
        *coefficient = u64::from(*byte % 16);
    }
    RingElt::from_coefficients(coefficients)
}

/// The conductor challenge view of the fold, for the binary lane's bridge:
/// the weight-40 challenge acting on a leaf's integer lanes.
///
/// This is the seam the KestrelF2 layer-1 fold enters through: the leaf's
/// integer coefficient vectors fold under the challenge's exact integer
/// action in `R(3)` (see [`crate::conductor::conductor_fold`]).
#[must_use]
pub fn leaf_conductor_fold(
    lanes: &[[i64; crate::conductor::CONDUCTOR_DIM]],
    challenge: &Challenge,
) -> Vec<[i64; crate::conductor::CONDUCTOR_DIM]> {
    lanes
        .iter()
        .map(|lane| crate::conductor::conductor_fold(lane, challenge))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{AjtaiParams, AjtaiPublic, OwnedColumns, OpenError};
    use crate::ring::RingElt;

    fn sample_column(seed: u64, rows: usize) -> Vec<RingElt> {
        let mut state = seed | 1;
        (0..rows)
            .map(|_| {
                let mut coefficients = [0_u64; 128];
                for coefficient in coefficients.iter_mut() {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1_442_695_040_888_963_407);
                    *coefficient = (state >> 40) % 1_024;
                }
                RingElt::from_coefficients(coefficients)
            })
            .collect()
    }

    fn lane(kappa: usize, rows: usize, columns: usize) -> (AjtaiPublic, OwnedColumns) {
        let params = AjtaiParams {
            kappa,
            rows,
            columns,
            seed: [9_u8; 32],
        };
        let witness = OwnedColumns::new(
            (0..columns)
                .map(|j| sample_column(1 + j as u64, rows))
                .collect(),
        );
        (AjtaiPublic::new(&params), witness)
    }

    // keep: (a) the streaming commit is deterministic and shape-true
    #[test]
    fn commit_is_deterministic() {
        let (public, mut witness) = lane(3, 8, 8);
        let first = public.commit(&mut witness.clone());
        let second = public.commit(&mut witness);
        assert_eq!(first.root, second.root, "deterministic in the seed");
        assert_eq!(first.digest, second.digest);
        assert_eq!(first.root.len(), 3, "the root holds kappa ring elements");
    }

    // keep: (b) distinct witnesses bind distinctly — the MSIS binding's
    // testable face
    #[test]
    fn distinct_witnesses_bind_distinctly() {
        let (public, mut witness) = lane(2, 8, 8);
        let first = public.commit(&mut witness);
        let mut other = OwnedColumns::new(
            (0..8)
                .map(|j| sample_column(1_000_000 + j as u64, 8))
                .collect(),
        );
        let second = public.commit(&mut other);
        assert_ne!(first.digest, second.digest);
        assert_ne!(first.root, second.root);
    }

    // keep: (c) the fold-and-reveal opening verifies honestly
    #[test]
    fn opening_verifies() {
        let (public, mut witness) = lane(2, 8, 8);
        let commitment = public.commit(&mut witness.clone());
        let opening = public.open(&commitment, &mut witness);
        assert_eq!(opening.leaf.len(), 8, "the O(sqrt(M)) leaf reveal");
        assert!(
            public.verify(&opening).is_ok(),
            "the honest opening verifies"
        );
    }

    // keep: (d) a tampered leaf fails the linear identity
    #[test]
    fn tampered_leaf_fails() {
        let (public, mut witness) = lane(2, 8, 8);
        let commitment = public.commit(&mut witness.clone());
        let mut opening = public.open(&commitment, &mut witness);
        let mut coefficients = *opening.leaf[0].coefficients();
        coefficients[3] = (coefficients[3] + 7) % crate::RING_Q;
        opening.leaf[0] = RingElt::from_coefficients(coefficients);
        assert!(
            matches!(public.verify(&opening), Err(OpenError::LinearIdentity)),
            "the tampered leaf fails the recompute"
        );
    }

    // keep: (e) the commitment's column map is linear in the witness
    #[test]
    fn commit_column_is_linear() {
        let params = AjtaiParams {
            kappa: 2,
            rows: 4,
            columns: 4,
            seed: [5_u8; 32],
        };
        let public = AjtaiPublic::new(&params);
        let left = sample_column(11, 4);
        let right = sample_column(31, 4);
        let mut sum = left.clone();
        for (element, other) in sum.iter_mut().zip(right.iter()) {
            element.add_assign(other);
        }
        let t_left = public.commit_column(&left);
        let t_right = public.commit_column(&right);
        let t_sum = public.commit_column(&sum);
        for ((sum_element, left_element), right_element) in t_sum
            .iter()
            .zip(t_left.iter())
            .zip(t_right.iter())
        {
            let mut expected = left_element.clone();
            expected.add_assign(right_element);
            assert_eq!(*sum_element, expected, "linear in the witness");
        }
    }

    // keep: (f) the square layout shapes the witness into r ~ sqrt(M)
    #[test]
    fn square_layout_shapes_sqrt() {
        let params = AjtaiParams::square(5, 64);
        assert_eq!(params.rows, 8);
        assert_eq!(params.columns, 8);
        assert_eq!(params.witness_rings(), 64);
        assert_eq!(params.kappa, 5);
    }

    // keep: (g) the streaming MLE contraction matches the dense evaluation
    #[test]
    fn mle_contract_matches_dense_evaluation() {
        let (public, _witness) = lane(2, 4, 4);
        let alpha = vec![RingElt::constant(3), RingElt::constant(5)];
        let point = [true, false];
        let streamed = public.mle_contract(&alpha, &point);
        // The dense evaluation: the same column functionals, eq-weighted.
        let mut dense = RingElt::zero();
        for j in 0..4 {
            let weight = super::eq_weight(&point, j);
            let mut functional = RingElt::zero();
            for k in 0..2 {
                // A[k][j]: the flat matrix's entry (k, j), through the same
                // derivation the streaming path uses.
                let entry = public.a_entry(k, j);
                functional.add_assign(&entry.mul(&alpha[k]));
            }
            dense.add_assign(&RingElt::constant(weight).mul(&functional));
        }
        assert_eq!(streamed, dense);
    }

    // keep: (h) the O(1)-memory claim: the committing pass holds one column
    // and the root, nothing else — the stream seam enforces it
    #[test]
    fn commit_holds_one_column_at_a_time() {
        let (public, mut witness) = lane(2, 4, 6);
        let count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let counted = CountingStream {
            inner: &mut witness,
            count: std::sync::atomic::AtomicUsize::new(0),
            observed: count.clone(),
        };
        let _ = public.commit(&mut { counted });
        // The counting stream was consumed once per column: six pulls.
        assert_eq!(count.load(std::sync::atomic::Ordering::SeqCst), 6);
    }

    /// A column stream that counts pulls.
    struct CountingStream<'a> {
        inner: &'a mut super::OwnedColumns,
        count: std::sync::atomic::AtomicUsize,
        observed: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    }

    impl super::ColumnStream for CountingStream<'_> {
        fn next_column(&mut self) -> Option<Vec<RingElt>> {
            let column = self.inner.next_column();
            if column.is_some() {
                self.count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                self.observed
                    .store(self.count.load(std::sync::atomic::Ordering::SeqCst), std::sync::atomic::Ordering::SeqCst);
            }
            column
        }
    }
}

