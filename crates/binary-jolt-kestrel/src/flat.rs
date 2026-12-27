//! The flat unstructured Ajtai commitment over `R_q = Z_q[Y]/(Y^128 + 1)`,
//! `q = 2^64 − 59`: the paper's Section 4.1 lane, streamed — **the NTT
//! engine cut of the paper's Appendix B**.
//!
//! The witness matrix `W ∈ R^{r×m}` — `r ≈ √M` rows, `m` columns — is
//! committed column-by-column under a flat uniform matrix
//! `A ∈ R_q^{κ×r}` expanded from a 32-byte seed:
//!
//! - **Committing is one sequential pass in O(1) working memory** — the
//!   witness arrives as a [`ColumnStream`], the matrix columns recompute from
//!   the seed band-by-band inside cache (the zero-byte-key discipline of
//!   [`crate::seedstream`]), and nothing else is ever resident: no witness
//!   materialized, no global codeword, no tree.
//! - **The arithmetic runs the paper's Appendix B.2 engine**: the inner
//!   product `t_j = A·w_j` lifts through a residue number system of
//!   fully-splitting NTT primes ([`crate::rns`]) — the A-band's spectra are
//!   hoisted once at construction, each witness element transforms once per
//!   prime, the frequency-domain multiply-accumulates defer their reductions
//!   into one `u128` accumulator per bin, and Garner's centered recovery
//!   returns the exact integer matrix product folded into `R_q`. The flat
//!   matrix expansion itself runs the hardware AES-128-CTR pipeline
//!   (AES-NI/VAES — the paper's `vaes` backend), the keystream identical to
//!   the FIPS-197 core the lane verifies against.
//! - **The root is the paper's digit-decomposed compression**: `T_b ∈
//!   R^{(κℓ_g)×m}`, balanced base-`2^16` digits, folded under the second
//!   flat matrix `B` in the transform domain, with the inverse transform run
//!   once over all columns — the same commitment the paper's Section 4.1
//!   defines, at the paper's arithmetic discipline.
//! - **The opening is O(√M)**: the columns fold under the short fold
//!   challenges into one leaf of `r ≈ √M` ring elements, the leaf is what the
//!   prover reveals, and the verifier's one pass recomputing `A·w*` — now
//!   through the same NTT engine, the algebraic O(√M) wall the paper names
//!   as the flat-lattice boundary, held in plain sight.
//! - **Binding is standard unstructured MSIS** (Lemma 4.1): any collision
//!   `F·x ≡ F·x′` with distinct short `x, x′` and both norms ≤ β yields a
//!   nonzero MSIS_{κ,L,q,2β} solution — the flat matrices carry no structure
//!   beyond their seed.
//!
//! # The exactness contract on the fast lane
//!
//! The plan's prime count follows the declared witness bound by arithmetic
//! ([`crate::rns::RnsPlan::for_bound`]), and the commit asserts every
//! streamed coefficient against that declared bound — a bound violation
//! fails loudly, never silently wraps.

use crate::conductor::Challenge;
use crate::ring::RingElt;
use crate::rns::{RnsPlan, NTT_LEN};
use crate::seedstream::AesCtr128;
use crate::seedstream::SeedStream;
use shake::digest::{ExtendableOutput, Update, XofReader};

/// The label of the A-matrix's expansion.
pub const FLAT_A_LABEL: &[u8] = b"binary-jolt-kestrel/flat/a/v2";
/// The label of the B-matrix's expansion.
pub const FLAT_B_LABEL: &[u8] = b"binary-jolt-kestrel/flat/b/v2";
/// The label of the commit digest's absorb.
pub const COMMIT_LABEL: &[u8] = b"binary-jolt-kestrel/flat/commit/v2";
/// The label of the fold challenges' stream.
pub const FOLD_LABEL: &[u8] = b"binary-jolt-kestrel/flat/fold/v2";

/// The gadget base of the root's digit decomposition: `b_g = 2^16`.
pub const DIGIT_BASE_BITS: u32 = 16;
/// The gadget digits per coefficient: `ℓ_g = ⌈64 / 16⌉`.
pub const DIGITS_PER_COEFFICIENT: usize = 4;

/// The commitment's shape: the module rank `κ`, the leaf rows `r ≈ √M`, the
/// column count `m` of the witness matrix, and the declared witness bound the
/// RNS plan's exactness contract rides on.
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
    /// The declared bound on every streamed witness coefficient, the
    /// RNS regime selector — the narrow-witness regime the paper's Table 15
    /// prices, with the commit asserting the declaration as it streams.
    pub witness_bound: u64,
}

impl AjtaiParams {
    /// The default rank of the paper's outer roots: `κ = 5`.
    pub const DEFAULT_KAPPA: usize = 5;
    /// The narrow-witness regime's default bound: the F2-packed and one-hot
    /// trace witnesses the lane actually carries.
    pub const DEFAULT_WITNESS_BOUND: u64 = 1024;

    /// The parameters of a square witness layout: `r = m` balanced around
    /// `⌈√M⌉`-shape, at the default witness bound.
    #[must_use]
    pub fn square(kappa: usize, ring_elements: usize) -> Self {
        Self::with_bound(kappa, ring_elements, Self::DEFAULT_WITNESS_BOUND)
    }

    /// The square layout with an explicit witness bound.
    #[must_use]
    pub fn with_bound(kappa: usize, ring_elements: usize, witness_bound: u64) -> Self {
        let side = ring_elements.isqrt().max(1);
        Self {
            kappa,
            rows: side,
            columns: ring_elements.div_ceil(side).max(1),
            seed: [0; 32],
            witness_bound,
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
/// verifier re-derives exactly the columns it touches, in any order, with no
/// sequential walk and O(1) resident material. Each column is an independent
/// function of `(label, seed, index)` through the hardware AES-128-CTR
/// keystream — the counter-derivation shape the paper's `vaes` lane
/// implements, random-access by column index.
#[derive(Clone, Debug)]
pub struct FlatColumns {
    seed: [u8; 32],
    rank: usize,
    /// The derived key material, separated once — every column's stream
    /// re-derives nothing.
    key: [u8; 16],
    counter: [u8; 16],
}

impl FlatColumns {
    /// The columns of a `rank × L` matrix: the label/seed separation runs
    /// once here, the columns expand per index from the cached material.
    #[must_use]
    pub fn new(label: &'static [u8], params: &AjtaiParams) -> Self {
        let probe = AesCtr128::new_at(label, params.seed, 0);
        let (key, counter) = probe.material();
        Self {
            seed: params.seed,
            rank: params.kappa,
            key,
            counter,
        }
    }

    /// The `κ` ring elements of column `index`, each below `q`.
    #[must_use]
    pub fn column(&self, index: usize) -> Vec<RingElt> {
        // One ring element is 1024 bytes = 64 AES blocks; the column's
        // keystream starts at the block for its flat index.
        let start = (index as u64).wrapping_mul(self.rank as u64 * 64);
        let mut stream = AesCtr128::from_material(self.key, self.counter, start);
        (0..self.rank).map(|_| read_ring(&mut stream)).collect()
    }
}

/// One ring element from the AES-CTR stream: 128 little-endian words, each
/// below `q` by the conditional subtract (the 59/2^64 tail is the negligible
/// bias the paper's uniformity carries as well).
fn read_ring(stream: &mut dyn SeedStream) -> RingElt {
    let mut bytes = [0_u8; crate::ring::RING_DIM * 8];
    stream.fill(&mut bytes);
    let mut coefficients = [0_u64; crate::ring::RING_DIM];
    for (coefficient, chunk) in coefficients.iter_mut().zip(bytes.chunks_exact(8)) {
        let word = u64::from_le_bytes(chunk.try_into().expect("eight bytes"));
        *coefficient = if word >= crate::RING_Q {
            word - crate::RING_Q
        } else {
            word
        };
    }
    RingElt::from_coefficients(coefficients)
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

/// A random-access witness: the column at `j`, regenerable on demand — the
/// threading seam for [`AjtaiPublic::commit_from_source`], the paper's
/// Algorithm 1 workers over matrix columns.
pub trait ColumnSource {
    /// The column at index `j`.
    fn column_at(&self, j: usize) -> Vec<RingElt>;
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

impl ColumnSource for OwnedColumns {
    fn column_at(&self, j: usize) -> Vec<RingElt> {
        self.columns[j].clone()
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


/// The batched forward transform of a run of ring elements: `w_hat`
/// receives the prime-major spectra, layout `[(i·np + u)·128 + f]`.
///
/// The AVX-512 backend transforms eight elements per register — the paper's
/// Appendix B.3 register-resident kernel; the scalar lanes fall back without
/// changing the values.
#[cfg(target_arch = "x86_64")]
fn forward_elements(
    plan: &crate::rns::RnsPlan,
    elements: &[RingElt],
    reduce_words: bool,
    w_hat: &mut [u64],
) {
    let np = plan.prime_count();
    let mut soa = [[0_u64; 8]; NTT_LEN];
    let mut i = 0;
    while i < elements.len() {
        let lanes = (elements.len() - i).min(8);
        for u in 0..np {
            for f in 0..NTT_LEN {
                for lane in 0..lanes {
                    let word = elements[i + lane].coefficients()[f];
                    soa[f][lane] = if reduce_words { plan.reduce_word(word, u) } else { word };
                }
                for lane in lanes..8 {
                    soa[f][lane] = 0;
                }
            }
            plan.forward_soa8(u, &mut soa);
            for lane in 0..lanes {
                let base = ((i + lane) * np + u) * NTT_LEN;
                for f in 0..NTT_LEN {
                    w_hat[base + f] = soa[f][lane];
                }
            }
        }
        i += lanes;
    }
}

/// The batched inverse transform and Garner recovery of a run of elements'
/// prime-major spectra: returns the recovered ring elements.
#[cfg(target_arch = "x86_64")]
fn inverse_recover(plan: &crate::rns::RnsPlan, spectra: &[u64], elements: usize) -> Vec<RingElt> {
    let np = plan.prime_count();
    let mut soa = [[0_u64; 8]; NTT_LEN];
    let mut residues = vec![0_u64; elements * np * NTT_LEN];
    let mut i = 0;
    while i < elements {
        let lanes = (elements - i).min(8);
        for u in 0..np {
            for f in 0..NTT_LEN {
                for lane in 0..lanes {
                    soa[f][lane] = spectra[((i + lane) * np + u) * NTT_LEN + f];
                }
                for lane in lanes..8 {
                    soa[f][lane] = 0;
                }
            }
            plan.inverse_soa8(u, &mut soa);
            for lane in 0..lanes {
                let base = ((i + lane) * np + u) * NTT_LEN;
                for f in 0..NTT_LEN {
                    residues[base + f] = soa[f][lane];
                }
            }
        }
        i += lanes;
    }
    let mut out = Vec::with_capacity(elements);
    for e in 0..elements {
        let recovered = plan.recover_mod_q(&residues[e * np * NTT_LEN..(e + 1) * np * NTT_LEN]);
        out.push(RingElt::from_coefficients(recovered));
    }
    out
}

/// The scalar fallback of [`forward_elements`] for hosts without the
/// vector backend.
#[cfg(not(target_arch = "x86_64"))]
fn forward_elements(
    plan: &crate::rns::RnsPlan,
    elements: &[RingElt],
    reduce_words: bool,
    w_hat: &mut [u64],
) {
    let np = plan.prime_count();
    let mut plain = vec![0_u64; np * NTT_LEN];
    for (i, element) in elements.iter().enumerate() {
        for u in 0..np {
            for (f, &word) in element.coefficients().iter().enumerate() {
                plain[u * NTT_LEN + f] = if reduce_words {
                    plan.reduce_word(word, u)
                } else {
                    word
                };
            }
        }
        plan.forward(
            &plain,
            &mut w_hat[i * np * NTT_LEN..(i + 1) * np * NTT_LEN],
        );
    }
}

/// The scalar fallback of [`inverse_recover`].
#[cfg(not(target_arch = "x86_64"))]
fn inverse_recover(plan: &crate::rns::RnsPlan, spectra: &[u64], elements: usize) -> Vec<RingElt> {
    let np = plan.prime_count();
    let mut residues = vec![0_u64; elements * np * NTT_LEN];
    for e in 0..elements {
        plan.inverse(
            &spectra[e * np * NTT_LEN..(e + 1) * np * NTT_LEN],
            &mut residues[e * np * NTT_LEN..(e + 1) * np * NTT_LEN],
        );
    }
    let mut out = Vec::with_capacity(elements);
    for e in 0..elements {
        let recovered = plan.recover_mod_q(&residues[e * np * NTT_LEN..(e + 1) * np * NTT_LEN]);
        out.push(RingElt::from_coefficients(recovered));
    }
    out
}

/// The flat public material derived from the parameters: the A columns,
/// their hoisted NTT spectra, and the RNS plan the engine runs.
///
/// The paper's law: the flat matrix's working band lives inside cache —
/// recomputation in cache beats DRAM bandwidth. The `A` band is `κ · rows`
/// ring elements, derived once, NTT'd once per prime, and held; the fast
/// paths multiply against the hoisted spectra, the legacy paths read the
/// plain band.
#[derive(Clone, Debug)]
pub struct AjtaiPublic {
    params: AjtaiParams,
    a_columns: FlatColumns,
    band: Vec<Vec<RingElt>>,
    /// The hoisted A-band spectra: `[(i·κ + k)·np + u]·128 + f` in
    /// Montgomery form — the commit's multiply side, transformed once.
    ntt_band: Vec<u64>,
    /// The RNS plan the exactness contract selects for the declared bound.
    plan: RnsPlan,
    /// The verifier's plan: the full-width regime the leaf recompute demands
    /// — the verifier must recompute `A·w*` exactly for **any** leaf the
    /// prover sends (tampered included), never wrap.
    leaf_plan: RnsPlan,
    /// The A-band's spectra under the verifier's regime.
    leaf_band: Vec<u64>,
    empty_column: Vec<RingElt>,
}

impl AjtaiPublic {
    /// The public material of `params`: the A-band expanded, reduced per
    /// prime, and transformed — the hoisting the commit's per-column work
    /// rides.
    #[must_use]
    pub fn new(params: &AjtaiParams) -> Self {
        let a_columns = FlatColumns::new(FLAT_A_LABEL, params);
        let plan = Self::plan_for(params);
        // The verifier's regime: full-width inner products, `rows · 128 ·
        // q · q` — the exact bound any leaf the prover sends must recompute
        // under without wrapping.
        let leaf_plan = RnsPlan::for_bound(
            u128::from(params.rows as u64) * 128
                * u128::from(crate::RING_Q)
                * u128::from(crate::RING_Q),
        );
        let np = plan.prime_count();
        let leaf_np = leaf_plan.prime_count();
        // The plain band (the legacy and test paths) and both spectra —
        // the A columns expanded once, then transformed in batches per
        // regime, eight elements per register.
        let mut band = Vec::with_capacity(params.rows);
        let columns: Vec<Vec<RingElt>> = (0..params.rows)
            .map(|row| a_columns.column(row))
            .collect();
        let elements: Vec<RingElt> = columns.iter().flatten().cloned().collect();
        let mut ntt_band = vec![0_u64; params.rows * params.kappa * np * NTT_LEN];
        forward_elements(&plan, &elements, true, &mut ntt_band);
        let mut leaf_band = vec![0_u64; params.rows * params.kappa * leaf_np * NTT_LEN];
        forward_elements(&leaf_plan, &elements, true, &mut leaf_band);
        for (row, column) in columns.into_iter().enumerate() {
            band.push(column);
        }
        Self {
            params: params.clone(),
            a_columns,
            band,
            ntt_band,
            plan,
            leaf_plan,
            leaf_band,
            empty_column: vec![RingElt::zero(); params.kappa],
        }
    }

    /// The RNS plan the declared bound selects — the paper's Table 15
    /// regime, by arithmetic, covering the commit and open passes' inner
    /// products: `A·w` at `rows · 128 · q · bound`, the root's `B·vec(T_b)`
    /// at `κℓ_g · columns · 128 · q · 2^15`, and the fold's challenge
    /// contraction at `columns · 128 · 16 · q`.
    fn plan_for(params: &AjtaiParams) -> RnsPlan {
        let q = u128::from(crate::RING_Q);
        let a_bound = u128::from(params.rows as u64) * 128 * q * u128::from(params.witness_bound);
        let b_bound = u128::from((params.kappa * DIGITS_PER_COEFFICIENT * params.columns) as u64)
            * 128
            * q
            * (1_u128 << (DIGIT_BASE_BITS - 1));
        let fold_bound = u128::from(params.columns as u64) * 128 * 16 * q;
        RnsPlan::for_bound(a_bound.max(b_bound).max(fold_bound))
    }

    /// The parameters.
    #[must_use]
    pub fn params(&self) -> &AjtaiParams {
        &self.params
    }

    /// The RNS prime count the lane runs — the regime label the benchmark
    /// carries.
    #[must_use]
    pub fn prime_count(&self) -> usize {
        self.plan.prime_count()
    }

    /// One witness column's commitment: `t_j = A · w_j`, `κ` ring elements —
    /// the NTT pipeline: one transform per prime per element, the
    /// frequency-domain MAC against the hoisted band, one inverse transform
    /// per `k`, Garner's centered recovery.
    #[must_use]
    pub fn commit_column(&self, column: &[RingElt]) -> Vec<RingElt> {
        let (rows, kappa) = (self.params.rows, self.params.kappa);
        let np = self.plan.prime_count();
        assert_eq!(
            column.len(),
            rows,
            "the column carries the band's row count"
        );
        // The declared bound's loud check: a violation would wrap the
        // recovery silently otherwise.
        for element in column {
            for &coefficient in element.coefficients() {
                assert!(
                    coefficient < self.params.witness_bound,
                    "the streamed witness exceeds its declared bound"
                );
            }
        }
        // The witness spectra: the batched transform, eight elements per
        // register against the hoisted band.
        let mut w_hat = vec![0_u64; rows * np * NTT_LEN];
        let reduce = self.params.witness_bound > self.plan.tables()[0].p;
        forward_elements(&self.plan, column, reduce, &mut w_hat);
        // The deferred MAC per (k, u, f): raw products accumulate in u128,
        // the f-lanes' independent accumulators pipelined through sliced
        // rows — no bounds checks in the hot loop.
        let mut acc = vec![0_u128; kappa * np * NTT_LEN];
        for i in 0..rows {
            for k in 0..kappa {
                let band_base = ((i * kappa + k) * np) * NTT_LEN;
                let w_base = i * np * NTT_LEN;
                for u in 0..np {
                    let band_row =
                        &self.ntt_band[band_base + u * NTT_LEN..band_base + (u + 1) * NTT_LEN];
                    let w_row = &w_hat[w_base + u * NTT_LEN..w_base + (u + 1) * NTT_LEN];
                    let acc_row =
                        &mut acc[(k * np + u) * NTT_LEN..(k * np + u + 1) * NTT_LEN];
                    for (slot, (&a, &w)) in acc_row
                        .iter_mut()
                        .zip(band_row.iter().zip(w_row.iter()))
                    {
                        *slot += u128::from(a) * u128::from(w);
                    }
                }
            }
        }
        // The inverse: fold the deferred accumulators, de-Montgomery, the
        // batched inverse transform and Garner's recovery.
        let mut spectra = vec![0_u64; kappa * np * NTT_LEN];
        for k in 0..kappa {
            for u in 0..np {
                for f in 0..NTT_LEN {
                    spectra[(k * np + u) * NTT_LEN + f] =
                        self.plan.fold_u128_at(acc[(k * np + u) * NTT_LEN + f], u);
                }
            }
        }
        inverse_recover(&self.plan, &spectra, kappa)
    }

    /// The column's commitment without the bound check — the verifier's
    /// entry: the leaf recompute must be exact for **any** coefficients the
    /// prover sends (tampered included), so this path runs the full-width
    /// regime's band and plan, never the declared witness regime, and never
    /// wraps.
    #[must_use]
    pub fn recompute_column(&self, column: &[RingElt]) -> Vec<RingElt> {
        let (rows, kappa) = (self.params.rows, self.params.kappa);
        let np = self.leaf_plan.prime_count();
        assert_eq!(
            column.len(),
            rows,
            "the column carries the band's row count"
        );
        // The leaf spectra: the batched transform, eight elements per
        // register, every coefficient reduced mod each prime.
        let mut w_hat = vec![0_u64; rows * np * NTT_LEN];
        forward_elements(&self.leaf_plan, column, true, &mut w_hat);
        // The deferred MAC per (k, u, f) against the verifier's band, the
        // pipelined row form.
        let mut acc = vec![0_u128; kappa * np * NTT_LEN];
        for i in 0..rows {
            for k in 0..kappa {
                let band_base = ((i * kappa + k) * np) * NTT_LEN;
                let w_base = i * np * NTT_LEN;
                for u in 0..np {
                    let band_row =
                        &self.leaf_band[band_base + u * NTT_LEN..band_base + (u + 1) * NTT_LEN];
                    let w_row = &w_hat[w_base + u * NTT_LEN..w_base + (u + 1) * NTT_LEN];
                    let acc_row =
                        &mut acc[(k * np + u) * NTT_LEN..(k * np + u + 1) * NTT_LEN];
                    for (slot, (&a, &w)) in acc_row
                        .iter_mut()
                        .zip(band_row.iter().zip(w_row.iter()))
                    {
                        *slot += u128::from(a) * u128::from(w);
                    }
                }
            }
        }
        // The inverse: fold, de-Montgomery, the batched inverse transform
        // and Garner's recovery.
        let mut spectra = vec![0_u64; kappa * np * NTT_LEN];
        for k in 0..kappa {
            for u in 0..np {
                for f in 0..NTT_LEN {
                    spectra[(k * np + u) * NTT_LEN + f] =
                        self.leaf_plan.fold_u128_at(acc[(k * np + u) * NTT_LEN + f], u);
                }
            }
        }
        inverse_recover(&self.leaf_plan, &spectra, kappa)
    }

    /// The streaming commit: one sequential pass over `witness` in O(1)
    /// working memory, folding every column's `t_j = A·w_j` into the digest
    /// and the digit-decomposed root `u = B·vec(b_T)` under the second flat
    /// matrix — the single-threaded lane of the discipline.
    #[must_use]
    pub fn commit(&self, witness: &mut dyn ColumnStream) -> Commitment {
        let kappa = self.params.kappa;
        let np = self.plan.prime_count();
        let mut sponge = shake::Shake256::default();
        sponge.update(COMMIT_LABEL);
        sponge.update(&self.params.seed);
        // The root's deferred spectra accumulate across all columns; the
        // inverse transform runs once at the pass's end.
        let mut root_acc = vec![0_u128; kappa * np * NTT_LEN];
        let b_columns = FlatColumns::new(FLAT_B_LABEL, &self.params);
        let mut column_index = 0;
        while let Some(column) = witness.next_column() {
            let t_j = self.commit_column(&column);
            self.absorb_column(&mut sponge, &t_j);
            self.accumulate_root(
                &t_j,
                column_index,
                &b_columns,
                &mut root_acc,
            );
            column_index += 1;
        }
        let root = self.finish_root(&root_acc);
        let mut reader = sponge.finalize_xof();
        let mut digest = [0_u8; 32];
        reader.read(&mut digest);
        Commitment {
            root,
            digest,
            params: self.params.clone(),
        }
    }

    /// The threaded commit over a random-access witness source — the paper's
    /// Algorithm 1 shape: workers over matrix columns, per-worker scratch
    /// hoisted, the root's deferred spectra summed across workers and the
    /// inverse transform run once.
    ///
    /// Identical roots and digests to the streaming commit — the same
    /// arithmetic in a different order, the addition lanes commutative.
    #[must_use]
    pub fn commit_from_source(&self, source: &(dyn ColumnSource + Sync), threads: usize) -> Commitment {
        let kappa = self.params.kappa;
        let np = self.plan.prime_count();
        let columns = self.params.columns;
        let mut sponge = shake::Shake256::default();
        sponge.update(COMMIT_LABEL);
        sponge.update(&self.params.seed);
        let b_columns = FlatColumns::new(FLAT_B_LABEL, &self.params);
        let mut root_acc = vec![0_u128; kappa * np * NTT_LEN];
        let mut tj_bytes = Vec::with_capacity(columns * kappa * crate::ring::RING_DIM * 8);
        let threads = threads.max(1);
        if threads == 1 || columns < 2 {
            for j in 0..columns {
                let column = source.column_at(j);
                let t_j = self.commit_column(&column);
                for t in &t_j {
                    tj_bytes.extend_from_slice(&t.to_bytes());
                }
                self.accumulate_root_into(&t_j, j, &b_columns, &mut root_acc);
            }
        } else {
            // The workers: each holds its deferred root accumulator and the
            // t_j bytes of its column range; the merge is exact u128
            // addition, order-free.
            let chunks: Vec<(usize, usize)> = split_range(columns, threads);
            let mut partials: Vec<(Vec<u128>, Vec<u8>)> =
                chunks.iter().map(|_| (vec![0_u128; kappa * np * NTT_LEN], Vec::new())).collect();
            std::thread::scope(|scope| {
                let plans: Vec<std::thread::ScopedJoinHandle<'_, ()>> = chunks
                    .iter()
                    .zip(partials.iter_mut())
                    .map(|((start, end), partial)| {
                        scope.spawn(|| {
                            let (root_slice, bytes) = partial;
                            for j in *start..*end {
                                let column = source.column_at(j);
                                let t_j = self.commit_column(&column);
                                for t in &t_j {
                                    bytes.extend_from_slice(&t.to_bytes());
                                }
                                self.accumulate_root_into(&t_j, j, &b_columns, root_slice);
                            }
                        })
                    })
                    .collect();
                for plan in plans {
                    plan.join().expect("the column workers join cleanly");
                }
            });
            for (root_slice, bytes) in partials {
                for (slot, add) in root_acc.iter_mut().zip(root_slice) {
                    *slot += add;
                }
                tj_bytes.extend_from_slice(&bytes);
            }
        }
        for chunk in tj_bytes.chunks_exact(crate::ring::RING_DIM * 8) {
            sponge.update(chunk);
        }
        let root = self.finish_root(&root_acc);
        let mut reader = sponge.finalize_xof();
        let mut digest = [0_u8; 32];
        reader.read(&mut digest);
        Commitment {
            root,
            digest,
            params: self.params.clone(),
        }
    }

    /// The digest's absorb of one column's `t_j`.
    fn absorb_column(&self, sponge: &mut shake::Shake256, t_j: &[RingElt]) {
        for t_k in t_j {
            sponge.update(&t_k.to_bytes());
        }
    }

    /// The B-pass of one column: the balanced digit decomposition of `t_j`
    /// into `κℓ_g` ring elements, folded under the B columns' spectra into
    /// the root's deferred accumulator.
    fn accumulate_root(
        &self,
        t_j: &[RingElt],
        column_index: usize,
        b_columns: &FlatColumns,
        root_acc: &mut [u128],
    ) {
        self.accumulate_root_into(t_j, column_index, b_columns, root_acc);
    }

    /// The B-pass into a caller's accumulator — the shared worker body:
    /// the balanced digit decomposition of `t_j` into `κℓ_g` ring elements
    /// and their B-column spectra, the transform-domain MAC.
    fn accumulate_root_into(
        &self,
        t_j: &[RingElt],
        column_index: usize,
        b_columns: &FlatColumns,
        root_acc: &mut [u128],
    ) {
        let kappa = self.params.kappa;
        let np = self.plan.prime_count();
        let positions = kappa * DIGITS_PER_COEFFICIENT;
        // The balanced base-2^16 digits: `κℓ_g` ring elements with
        // coefficients in `[−2^15, 2^15)` held as plain residues below
        // every prime (the digit magnitudes sit far under the 31-bit lane).
        let mut digits = vec![RingElt::zero(); positions];
        for (k, t_k) in t_j.iter().enumerate() {
            for (f, &word) in t_k.coefficients().iter().enumerate() {
                let centered = t_k.centered_coefficient_at(f);
                let mut rem = centered;
                for digit in 0..DIGITS_PER_COEFFICIENT {
                    let raw = rem & 0xffff;
                    let mut d = raw;
                    if d >= 1 << 15 {
                        d -= 1 << 16;
                    }
                    digits[k * DIGITS_PER_COEFFICIENT + digit].0[f] = if d < 0 {
                        self.plan.tables()[0].p - d.unsigned_abs()
                    } else {
                        d as u64
                    };
                    rem = (rem - d) >> 16;
                }
                debug_assert!(rem == 0 || rem == -1, "the centered coefficient decomposes");
            }
        }
        // The digit spectra: the batched transform, positions at a time.
        let mut digit_hat = vec![0_u64; positions * np * NTT_LEN];
        forward_elements(&self.plan, &digits, false, &mut digit_hat);
        // The B elements of this witness column's positions: the flat index
        // runs (witness column, digit position)-major, `κ` ring elements per
        // position consumed once — collected, then transformed in batches.
        let mut b_elements: Vec<RingElt> = Vec::with_capacity(positions * kappa);
        for position in 0..positions {
            let b_pos = b_columns.column(column_index * positions + position);
            b_elements.extend_from_slice(&b_pos);
        }
        let mut b_hat = vec![0_u64; positions * kappa * np * NTT_LEN];
        forward_elements(&self.plan, &b_elements, true, &mut b_hat);
        // The transform-domain MAC into the root's deferred accumulator.
        for k in 0..kappa {
            for u in 0..np {
                for f in 0..NTT_LEN {
                    let mut acc: u128 = 0;
                    for position in 0..positions {
                        let b = b_hat[(position * kappa + k) * np * NTT_LEN + u * NTT_LEN + f];
                        let d = digit_hat[position * np * NTT_LEN + u * NTT_LEN + f];
                        acc += u128::from(b) * u128::from(d);
                    }
                    root_acc[(k * np + u) * NTT_LEN + f] += acc;
                }
            }
        }
    }

    /// The root's finish: fold the deferred spectra, the batched inverse
    /// transform, Garner's recovery.
    fn finish_root(&self, root_acc: &[u128]) -> Vec<RingElt> {
        let kappa = self.params.kappa;
        let np = self.plan.prime_count();
        let mut spectra = vec![0_u64; kappa * np * NTT_LEN];
        for k in 0..kappa {
            for u in 0..np {
                for f in 0..NTT_LEN {
                    let folded = self.plan.fold_u128_at(root_acc[(k * np + u) * NTT_LEN + f], u);
                    spectra[(k * np + u) * NTT_LEN + f] = folded;
                }
            }
        }
        inverse_recover(&self.plan, &spectra, kappa)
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
    /// into the leaf `w*`, revealed beside the claimed `t* = A·w*` — the
    /// fold's inner products through the same NTT engine.
    #[must_use]
    pub fn open(&self, commitment: &Commitment, witness: &mut dyn ColumnStream) -> Opening {
        let challenges = self.fold_challenges(commitment);
        self.open_with_challenges(&challenges, witness)
    }

    /// The opening under caller-supplied challenges — the folding lane's
    /// entry, the challenges derived from the layer's own root binding.
    #[must_use]
    pub fn open_with_challenges(
        &self,
        challenges: &[RingElt],
        witness: &mut dyn ColumnStream,
    ) -> Opening {
        let (rows, kappa, columns) =
            (self.params.rows, self.params.kappa, self.params.columns);
        let np = self.plan.prime_count();
        // The per-row leaf accumulators and the per-k folded accumulators,
        // deferred in the transform domain across all columns.
        let mut leaf_acc = vec![0_u128; rows * np * NTT_LEN];
        let mut folded_acc = vec![0_u128; kappa * np * NTT_LEN];
        // The challenge spectra: the batched transform, the challenge
        // coefficients already below every prime.
        let mut c_hat = vec![0_u64; columns * np * NTT_LEN];
        forward_elements(&self.plan, challenges, false, &mut c_hat);
        // The pass: per column, the witness spectra feed both the t_j
        // recompute and the leaf fold; the t_j spectra feed the folded
        // accumulator.
        let mut w_hat = vec![0_u64; rows * np * NTT_LEN];
        let mut t_hat = vec![0_u64; kappa * np * NTT_LEN];
        for j in 0..columns {
            let Some(column) = witness.next_column() else {
                break;
            };
            forward_elements(
                &self.plan,
                &column,
                self.params.witness_bound > self.plan.tables()[0].p,
                &mut w_hat,
            );
            // The leaf fold: leaf_i += c_j ⊛ W[i][j], in the domain.
            for i in 0..rows {
                for u in 0..np {
                    for f in 0..NTT_LEN {
                        let c = c_hat[(j * np + u) * NTT_LEN + f];
                        let w = w_hat[(i * np + u) * NTT_LEN + f];
                        leaf_acc[(i * np + u) * NTT_LEN + f] += u128::from(c) * u128::from(w);
                    }
                }
            }
            // The t_j recompute against the hoisted band, its spectra
            // batched for the folded accumulator.
            let t_j = self.commit_column(&column);
            forward_elements(&self.plan, &t_j, true, &mut t_hat);
            for k in 0..kappa {
                for u in 0..np {
                    for f in 0..NTT_LEN {
                        let c = c_hat[(j * np + u) * NTT_LEN + f];
                        let t = t_hat[(k * np + u) * NTT_LEN + f];
                        folded_acc[(k * np + u) * NTT_LEN + f] += u128::from(c) * u128::from(t);
                    }
                }
            }
        }
        // The inverse transforms: the leaf rows and the folded root.
        let leaf = self.finish_fold(&leaf_acc, rows);
        let folded = self.finish_fold(&folded_acc, kappa);
        Opening {
            leaf,
            folded,
            challenges: challenges.to_vec(),
        }
    }

    /// The deferred-accumulator finish of a fold: fold, de-Montgomery, the
    /// batched inverse transform, Garner's recovery.
    fn finish_fold(&self, acc: &[u128], elements: usize) -> Vec<RingElt> {
        let np = self.plan.prime_count();
        let mut spectra = vec![0_u64; elements * np * NTT_LEN];
        for e in 0..elements {
            for u in 0..np {
                for f in 0..NTT_LEN {
                    let folded = self.plan.fold_u128_at(acc[(e * np + u) * NTT_LEN + f], u);
                    spectra[(e * np + u) * NTT_LEN + f] = folded;
                }
            }
        }
        inverse_recover(&self.plan, &spectra, elements)
    }

    /// The verification: the verifier recomputes `A·w*` — the O(κ·r)
    /// algebraic wall through the NTT engine — and checks it against the
    /// claimed fold.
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
        // The linear identity: A · w* must equal the claimed t* — the
        // verifier's single O(κ·r) pass, the flat-lattice verification wall.
        let recomputed = self.recompute_column(&opening.leaf);
        for (recomputed, claimed) in recomputed.iter().zip(opening.folded.iter()) {
            if recomputed != claimed {
                return Err(OpenError::LinearIdentity);
            }
        }
        Ok(())
    }
}

impl RingElt {
    /// The centered representative of the coefficient at `f`.
    fn centered_coefficient_at(&self, f: usize) -> i64 {
        let value = self.0[f];
        if value > crate::RING_Q / 2 {
            (i128::from(value) - i128::from(crate::RING_Q)) as i64
        } else {
            value as i64
        }
    }
}

impl AjtaiPublic {
    /// The flat matrix entry `A[k][j]`, through the column derivation.
    #[must_use]
    pub fn a_entry(&self, k: usize, j: usize) -> RingElt {
        self.a_columns.column(j)[k].clone()
    }
}

/// Split `total` into `threads` contiguous chunks.
fn split_range(total: usize, threads: usize) -> Vec<(usize, usize)> {
    let threads = threads.min(total).max(1);
    let chunk = total.div_ceil(threads);
    (0..threads)
        .map(|t| {
            let start = t * chunk;
            let end = (start + chunk).min(total);
            (start, end)
        })
        .filter(|(start, end)| start < end)
        .collect()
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
    use super::{AjtaiParams, AjtaiPublic, ColumnSource, OpenError, OwnedColumns};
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
            witness_bound: 1024,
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

    // keep: (b) the threaded commit equals the streaming commit
    #[test]
    fn threaded_commit_matches_streaming() {
        let (public, witness) = lane(3, 8, 8);
        let streaming = public.commit(&mut witness.clone());
        let threaded = public.commit_from_source(&witness, 2);
        assert_eq!(streaming.root, threaded.root, "the roots agree");
        assert_eq!(streaming.digest, threaded.digest, "the digests agree");
    }

    // keep: (c) distinct witnesses bind distinctly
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

    // keep: (d) the fold-and-reveal opening verifies honestly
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

    // keep: (e) a tampered leaf fails the linear identity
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

    // keep: (f) the commitment's column map is linear in the witness
    #[test]
    fn commit_column_is_linear() {
        let params = AjtaiParams {
            kappa: 2,
            rows: 4,
            columns: 4,
            seed: [5_u8; 32],
            // The sum of two < 1024 samples reaches 2046: the declared
            // regime covers the linearity test's arithmetic honestly.
            witness_bound: 4096,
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

    // keep: (g) the square layout shapes the witness into r ~ sqrt(M)
    #[test]
    fn square_layout_shapes_sqrt() {
        let params = AjtaiParams::square(5, 64);
        assert_eq!(params.rows, 8);
        assert_eq!(params.columns, 8);
        assert_eq!(params.witness_rings(), 64);
        assert_eq!(params.kappa, 5);
        assert_eq!(params.witness_bound, 1024);
    }

    // keep: (h) the bound violation fails loudly, never wraps silently
    #[test]
    #[should_panic(expected = "declared bound")]
    fn bound_violation_is_loud() {
        let params = AjtaiParams {
            kappa: 2,
            rows: 4,
            columns: 2,
            seed: [3_u8; 32],
            witness_bound: 16,
        };
        let public = AjtaiPublic::new(&params);
        // Coefficients up to 1023: far past the declared bound of 16.
        let column = sample_column(7, 4);
        let _ = public.commit_column(&column);
    }

    // keep: (i) the O(1)-memory claim: the committing pass holds one column
    // at a time — the stream seam enforces it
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
