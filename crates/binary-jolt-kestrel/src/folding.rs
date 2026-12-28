//! The k-layer folding with the per-layer **denominator reset** — the paper's
//! Section 4.2 protocol, the piece the spike's L1 roadmap held: composes the
//! single-layer reduction of knowledge `k` times into the multilinear
//! commitment of Theorem 4.6, entering the system at the lane's
//! [`ColumnStream`]/[`AjtaiPublic`] seam.
//!
//! # The wall it clears
//!
//! Folding compression's wall (the paper's Proposition 4.3): rewinding a
//! challenge coordinate of the folding challenge extracts a relaxed opening
//! carrying a challenge-difference denominator. When a relaxed opening from
//! layer `i+1` feeds layer `i`'s rewinding, subtracting two branches
//! cross-multiplies their denominators, and across `k` unreset layers layer
//! one accumulates `2^k − 1` challenge-difference factors — the extracted
//! collision norm overflows the 64-bit modulus by `k = 3` in the paper's
//! accounting (72.4 and 142.2 bits unreset against a 26.9-bit flat cap with
//! the reset). The escapes others bought: recursive LaBRADOR wrapping
//! (hundreds of milliseconds of verification), structured vSIS trees
//! (RoKoko), or witness-specific offline schedule catalogs (Akita, Aerie).
//!
//! # The reset, at the seam
//!
//! Kestrel's reset is elementary: **an exact random projection run as a
//! per-layer denominator reset that hands the next layer a strict integer
//! witness with denominator one**. Each folding layer pairs the linear
//! column fold with the reset, in the paper's order:
//!
//! 1. the prover commits the layer's witness column-by-column through the
//!    existing seam — [`AjtaiPublic::commit`] over a [`ColumnStream`] —
//!    and sends the root;
//! 2. **only then** the verifier samples the Kane–Nelson projection `J_i`
//!    from the root's digest — Lemma 4.4's non-circularity order: the root
//!    is fixed before `J`, so relaxed MSIS binding pins a unique centered
//!    lift of the relaxed opening independent of `J`;
//! 3. the prover hands up `W_{i+1} = J_i · lift(leaf_i)` — the strict
//!    integer witness the *verifier* recomputes and norm-checks exactly
//!    (Theorem 3.8's `‖Jw‖₂ ≤ 11‖w‖₂` over the integers, in the Table 7
//!    [`Scope::Direct`]: the norm check stays outside every recursive
//!    wrapper — the layer stack *is* the direct context, the scope the law
//!    demands);
//! 4. the folding sumcheck's terminal claim `t*_i` is bound to the A·leaf
//!    identity the verifier recomputes itself.
//!
//! The extracted norm stays flat: the ledger's reset caps hold under the
//! modulus at every layer count the paper's 64-bit ring admits, while the
//! unreset comparator crosses it — both computed from our own exact
//! constants, beside the paper's 39.3/72.4/142.2-bit accounting.
//!
//! # The fold challenge set
//!
//! The paper's admissible set over the 64-bit ring is the `(2^131, 12)` set
//! `C128`; this lane draws its **weight-12 ±1 subset** — `‖c‖₂ = √12`
//! exactly, distinct-challenge differences `‖c − c′‖₂ ≤ √24`, every
//! nonzero difference short — the same small-coefficient discipline the
//! flat lane's spike chose, with the exact construction of Lemma 2.3 still
//! the roadmap's to port. The conductor-243 weight-40 set stays where it
//! belongs: the binary bridge's own ring.
//!
//! # The layer shapes
//!
//! Layer zero runs the flat commitment's own fold: `m₀` columns under the
//! `C128` challenges into the `r₀`-element leaf; the reset projects the
//! leaf's `r₀·128` coordinates through `KN(32, 32, ·)` into the strict
//! `1024`-wide witness. Layers one and up are the paper's tail layers:
//! the `1024`-coordinate witness packed as eight ring elements, folded
//! and reset again — the proof anatomy the paper sizes at 3–5 KiB roots,
//! ~7 KiB projections, and the leaf tail on the linear-MSIS floor.
//!
//! # The honest scope
//!
//! What this implementation runs exactly: the commit/fold/projection/congruence
//! identities over the integers (BigUint norms, checked lifts), the
//! root-before-`J` order, the Table 7 scope law, the norm ledger both ways,
//! the next-layer root binding recomputed from the handed-up witness, and
//! the canonical wire through the Table 17 codecs. What stays stated
//! rather than executed: the round-by-round folding sumcheck transcript is
//! carried as its terminal claim (each layer binds the terminal value the
//! verifier's A·leaf identity pins — the flat spike's precedent, priced as
//! the wire's digest-tail mode), and the rewinding extraction itself is
//! the paper's — the ledger reproduces its arithmetic both ways.

use std::fmt;

use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

use crate::flat::{AjtaiPublic, ColumnStream, Commitment, Opening, OwnedColumns};
use crate::kn::{KaneNelson, NormCertifier, Scope, COMPLETENESS_FACTOR};
use crate::ring::RingElt;
use crate::seedstream::SeedStream;
use crate::RING_Q;

/// The label of the folding layer's projection `J` derivation — the
/// non-circularity order: `J` derives from the *root's* digest only.
pub const FOLDING_J_LABEL: &[u8] = b"binary-jolt-kestrel/folding/J/v1";
/// The label of the folding layer's seed derivation (one seed per layer).
pub const FOLDING_SEED_LABEL: &[u8] = b"binary-jolt-kestrel/folding/seed/v1";
/// The label of the folding layer's fold challenges (the `C128` draw).
pub const FOLDING_CHALLENGE_LABEL: &[u8] = b"binary-jolt-kestrel/folding/challenge/v1";

/// The fold challenge weight: the paper's `C128` set's twelve.
pub const CHALLENGE_WEIGHT: usize = 12;
/// The fold challenge set's squared norm: weight-12 ±1 — `‖c‖₂² = 12`.
pub const CHALLENGE_SQUARED_NORM: u64 = 12;
/// The worst distinct-challenge difference's squared norm: weight ≤ 24 ±1 —
/// `‖c − c′‖₂² ≤ 24`.
pub const CHALLENGE_DIFFERENCE_SQUARED_NORM: u64 = 24;
/// The negacyclic convolution submultiplicativity constant:
/// `‖c ∗ w‖₂ ≤ √128 · ‖c‖₂ · ‖w‖₂`.
pub const CONVOLUTION_FACTOR: u64 = 128;
/// The per-reset-layer growth factor squared:
/// `(√128 · √12 · 11)² = 128 · 12 · 121 = 185 856` — the fold and the KN
/// completeness constant composed.
pub const RESET_GROWTH_SQUARED: u64 =
    CONVOLUTION_FACTOR * CHALLENGE_SQUARED_NORM * COMPLETENESS_FACTOR * COMPLETENESS_FACTOR;
/// The per-factor unreset growth squared: one challenge-difference's ring
/// action, `(√128 · √24)² = 128 · 24 = 3 072`.
pub const UNRESET_FACTOR_SQUARED: u64 =
    CONVOLUTION_FACTOR * CHALLENGE_DIFFERENCE_SQUARED_NORM;
/// The maximum layer count the 64-bit ring's ledger admits with the reset:
/// the paper's regime — `k ∈ {1, 2, 3}`.
pub const MAX_LAYERS: usize = 3;

/// The folding sumcheck's terminal discipline marker: the record carries
/// the terminal claim the A·leaf identity pins; the round-by-round
/// transcript is the paper's, elided at this spike exactly as the flat
/// lane's spike elided the root binding.
pub const SUMCHECK_ELISION_NOTE: &str = "the folding sumcheck is carried as its terminal claim; the round-by-round transcript rides the paper's protocol";

/// The folding's parameters: the layer-zero shape and the layer count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldingParams {
    /// The module rank `κ` of every layer's commitment.
    pub kappa: usize,
    /// Layer zero's leaf rows `r₀`.
    pub rows: usize,
    /// Layer zero's column count `m₀`.
    pub columns: usize,
    /// The layer count `k ∈ {1, ..= 3}`.
    pub layers: usize,
    /// The lane's 32-byte seed, layered by derivation.
    pub seed: [u8; 32],
    /// Layer zero's declared witness bound — the RNS regime selector the
    /// flat lane's exactness contract rides on. The tail layers carry the
    /// reset's full-width handed-up witnesses and run the full regime.
    pub witness_bound: u64,
}

/// The folding protocol's failure modes.
#[derive(Debug, thiserror::Error)]
pub enum FoldError {
    /// The layer's leaf fails the A·leaf identity the verifier recomputes.
    #[error("layer {0}: the leaf fails the linear identity")]
    LinearIdentity(usize),
    /// The handed-up projection disagrees with the verifier's recompute of
    /// `J · lift(leaf)`.
    #[error("layer {0}: the reset's congruence fails")]
    ResetCongruence(usize),
    /// The norm budget fails Theorem 3.8's completeness constant.
    #[error("layer {0}: the projection exceeds the KN completeness bound")]
    NormBudget(usize),
    /// The next layer's root does not bind the handed-up witness.
    #[error("layer {0}: the next root does not bind the handed-up witness")]
    RootBinding(usize),
    /// The carried sumcheck terminal disagrees with the folded value.
    #[error("layer {0}: the sumcheck terminal does not match the fold")]
    SumcheckTerminal(usize),
    /// The ledger's reset bound crosses the modulus.
    #[error("layer {0}: the reset ledger overflows the modulus")]
    LedgerOverflow(usize),
    /// A lifted coefficient leaves the checked-integer lane.
    #[error("layer {0}: the centered lift leaves the i64 lane")]
    LiftRange(usize),
    /// The shape of a record does not match its layer's parameters.
    #[error("layer {0}: the record's shape does not match the parameters")]
    Shape(usize),
    /// The layer count leaves the paper's 64-bit regime.
    #[error("the layer count leaves the 64-bit ring's regime")]
    LayerCount,
}

/// The fold's `C128`-subset challenge: a weight-12 ±1 support over the
/// ring's 128 dimensions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldChallenge {
    /// The support positions, strictly increasing.
    pub support: Vec<usize>,
    /// The support signs.
    pub signs: Vec<i8>,
}

impl FoldChallenge {
    /// Samples one challenge from `stream`: twelve distinct positions, each
    /// a uniform sign.
    pub fn sample(stream: &mut dyn SeedStream) -> Self {
        let mut support: Vec<usize> = Vec::with_capacity(CHALLENGE_WEIGHT);
        let mut signs = Vec::with_capacity(CHALLENGE_WEIGHT);
        let mut bytes = [0_u8; 2];
        while support.len() < CHALLENGE_WEIGHT {
            stream.fill(&mut bytes);
            let position = usize::from(bytes[0] % crate::ring::RING_DIM as u8);
            if !support.contains(&position) {
                support.push(position);
                signs.push(if bytes[1] & 1 == 1 { 1 } else { -1 });
            }
        }
        Self { support, signs }
    }

    /// The ring view: the support's ±1 coefficients.
    pub fn ring(&self) -> RingElt {
        let mut coefficients = [0_u64; crate::ring::RING_DIM];
        for (&position, &sign) in self.support.iter().zip(self.signs.iter()) {
            coefficients[position] = if sign > 0 { 1 } else { RING_Q - 1 };
        }
        RingElt::from_coefficients(coefficients)
    }
}

/// One folding layer's record: the commitment sent first, the fold, the
/// reset's handed-up projection, and the sumcheck terminal claim.
#[derive(Clone, Debug)]
pub struct LayerRecord {
    /// The layer's commitment — **sent before `J` is sampled**: the
    /// non-circularity order of Lemma 4.4.
    pub commitment: Commitment,
    /// The fold's `C128`-subset challenges.
    pub challenges: Vec<FoldChallenge>,
    /// The folded leaf `w*_i` the layer reveals (the spike's exact-identity
    /// mode; the wire's digest tail prices the paper's transcript mode).
    pub leaf: Vec<RingElt>,
    /// The folded commitment `t*_i = A_i · w*_i`, `κ` ring elements.
    pub folded: Vec<RingElt>,
    /// The reset's handed-up strict witness `W_{i+1} = J_i · lift(leaf_i)`,
    /// `1024` centered integers — the concentrated-tail vector the wire's
    /// ZigZag-Golomb lane carries.
    pub projection: Vec<i64>,
    /// The folding sumcheck's terminal claim — bound to `t*_i` by the
    /// verifier's own recompute (the round-by-round transcript is the
    /// stated elision; its terminal value is checked exactly).
    pub sumcheck_terminal: Vec<RingElt>,
}

/// The norm ledger: the extracted-bound bookkeeping both ways — the reset's
/// flat caps and the unreset comparator's cliff — every value exact.
#[derive(Clone, Debug)]
pub struct NormLedger {
    /// `‖lift(leaf₀)‖₂²` measured — the base the extraction rides on.
    pub base_leaf_squared: BigUint,
    /// The per-layer measured projected norms² `‖W_i‖₂²` — the reset's
    /// flat profile, exact.
    pub reset_bounds_squared: Vec<BigUint>,
    /// The reset caps² per layer count: `base · 185 856^k`.
    pub reset_caps_squared: Vec<BigUint>,
    /// The unreset comparator² per layer count: `base · 3 072^(2^k − 1)`.
    pub unreset_bounds_squared: Vec<BigUint>,
    /// The modulus² the extracted bound must stay under: `q²`.
    pub modulus_squared: BigUint,
}

impl NormLedger {
    /// The base leaf bound's bits.
    #[must_use]
    pub fn base_bits(&self) -> f64 {
        bits_of_norm(&self.base_leaf_squared)
    }

    /// The reset cap's bits at index `k`.
    #[must_use]
    pub fn reset_cap_bits(&self, k: usize) -> f64 {
        self.reset_caps_squared
            .get(k)
            .map(bits_of_norm)
            .unwrap_or(f64::INFINITY)
    }

    /// The unreset comparator's bits at index `k` (the paper's
    /// Proposition 4.3 accounting, our constants).
    #[must_use]
    pub fn unreset_bits(&self, k: usize) -> f64 {
        self.unreset_bounds_squared
            .get(k)
            .map(bits_of_norm)
            .unwrap_or(f64::INFINITY)
    }

    /// The first layer count where the unreset comparator crosses the
    /// modulus — the cliff, computed from our own constants.
    #[must_use]
    pub fn unreset_overflows_at(&self) -> Option<usize> {
        self.unreset_bounds_squared
            .iter()
            .position(|bound| bound >= &self.modulus_squared)
    }

    /// Whether every reset cap stays under the modulus — the flat profile
    /// the reset buys.
    #[must_use]
    pub fn reset_holds(&self) -> bool {
        self.reset_caps_squared
            .iter()
            .all(|bound| bound < &self.modulus_squared)
    }

    /// The ledger from the measured base and per-layer bounds: the caps and
    /// the unreset comparator computed exactly, both ways.
    fn from_measured(base: BigUint, bounds: Vec<BigUint>, layers: usize) -> Self {
        let growth = BigUint::from(RESET_GROWTH_SQUARED);
        let factor = BigUint::from(UNRESET_FACTOR_SQUARED);
        // The reset caps: base · growth^k for k = 0..= layers.
        let mut reset_caps_squared = Vec::with_capacity(layers + 1);
        let mut cap = base.clone();
        for _ in 0..=layers {
            reset_caps_squared.push(cap.clone());
            cap *= &growth;
        }
        // The unreset comparator: the relaxed opening from layer i+1 feeds
        // layer i's rewinding; across k unreset layers layer one
        // accumulates 2^k − 1 challenge-difference factors. The comparator
        // runs past the protocol's regime — its point is the cliff.
        let mut unreset_bounds_squared = Vec::with_capacity(layers + 3);
        let mut unreset = base.clone();
        let mut factors = 0;
        for k in 0..=(layers + 2) {
            // Bring the accumulator up to k's factor count, then record:
            // index k carries base · f^(2^k − 1).
            let target = (1_usize << k).wrapping_sub(1);
            for _ in factors..target {
                unreset *= &factor;
            }
            factors = target;
            unreset_bounds_squared.push(unreset.clone());
        }
        Self {
            base_leaf_squared: base,
            reset_bounds_squared: bounds,
            reset_caps_squared,
            unreset_bounds_squared,
            modulus_squared: BigUint::from(RING_Q) * BigUint::from(RING_Q),
        }
    }
}

impl fmt::Display for NormLedger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let caps = (0..self.reset_caps_squared.len())
            .map(|k| self.reset_cap_bits(k))
            .collect::<Vec<_>>();
        let unreset = (0..self.unreset_bounds_squared.len())
            .map(|k| self.unreset_bits(k))
            .collect::<Vec<_>>();
        write!(
            f,
            "ledger: base {:.1} b; reset caps {:.1}/{:.1}/{:.1}/{:.1} b; unreset {:.1}/{:.1}/{:.1}/{:.1} b; cliff at k={:?}",
            self.base_bits(),
            caps[0],
            caps.get(1).copied().unwrap_or(f64::NAN),
            caps.get(2).copied().unwrap_or(f64::NAN),
            caps.get(3).copied().unwrap_or(f64::NAN),
            unreset[0],
            unreset.get(1).copied().unwrap_or(f64::NAN),
            unreset.get(2).copied().unwrap_or(f64::NAN),
            unreset.get(3).copied().unwrap_or(f64::NAN),
            self.unreset_overflows_at()
        )
    }
}

/// The k-layer folding proof: `k` layer records and the revealed tail.
#[derive(Clone, Debug)]
pub struct FoldingProof {
    /// The parameters the proof was produced under.
    pub params: FoldingParams,
    /// The `k` layer records, outermost first.
    pub layers: Vec<LayerRecord>,
    /// The revealed tail: the last reset's handed-up witness, in the clear.
    pub tail: Vec<i64>,
    /// The norm ledger — derived from the records; the verifier re-derives it.
    pub ledger: NormLedger,
}

impl FoldingProof {
    /// The proof's byte anatomy, per layer: the root, the leaf, the folded
    /// commitment, and the projection — the four fields the wire carries.
    #[must_use]
    pub fn byte_profile(&self) -> Vec<LayerBytes> {
        self.layers
            .iter()
            .map(|record| LayerBytes {
                root: record.commitment.root.len() * crate::ring::RING_DIM * 8,
                leaf: record.leaf.len() * crate::ring::RING_DIM * 8,
                folded: record.folded.len() * crate::ring::RING_DIM * 8,
                projection: record.projection.len() * 8,
            })
            .collect()
    }
}

/// One layer's material sizes, the wire's accounting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayerBytes {
    /// The root's bytes.
    pub root: usize,
    /// The leaf's bytes at reveal mode.
    pub leaf: usize,
    /// The folded commitment's bytes.
    pub folded: usize,
    /// The handed-up projection's bytes.
    pub projection: usize,
}

impl LayerBytes {
    /// The layer's total at reveal mode.
    #[must_use]
    pub fn total(&self) -> usize {
        self.root + self.leaf + self.folded + self.projection
    }

    /// The layer's total at digest-tail mode: the leaf's 32-byte digest
    /// replaces the reveal.
    #[must_use]
    pub fn total_digest_tail(&self) -> usize {
        self.root + 32 + self.folded + self.projection
    }
}

/// The k-layer folding protocol over the lane's existing public material.
#[derive(Clone, Debug)]
pub struct KestrelFolding {
    /// One [`AjtaiPublic`] per layer — each layer commits under its own
    /// derived seed; the flat matrices are never shared across layers.
    pub publics: Vec<AjtaiPublic>,
    /// The parameters.
    pub params: FoldingParams,
}

impl KestrelFolding {
    /// The protocol over `params`: layer zero at `(rows, columns)`, the
    /// tail layers at the projection's eight-ring-element shape.
    ///
    /// # Errors
    /// Returns [`FoldError::LayerCount`] outside the paper's 64-bit regime.
    pub fn new(params: &FoldingParams) -> Result<Self, FoldError> {
        if params.layers == 0 || params.layers > MAX_LAYERS {
            return Err(FoldError::LayerCount);
        }
        let mut publics = Vec::with_capacity(params.layers);
        for layer in 0..params.layers {
            let shape = if layer == 0 {
                (params.rows, params.columns)
            } else {
                // The tail layers: the 1024-coordinate handed-up witness
                // packed as one column of eight ring elements.
                (crate::kn::ROWS / crate::ring::RING_DIM, 1)
            };
            let layer_params = crate::flat::AjtaiParams {
                kappa: params.kappa,
                rows: shape.0,
                columns: shape.1,
                seed: layer_seed(&params.seed, layer),
                // Layer zero runs the declared regime; the tail layers carry
                // the reset's handed-up witnesses — full-width centered
                // integers — so they run the full regime.
                witness_bound: if layer == 0 {
                    params.witness_bound
                } else {
                    crate::RING_Q
                },
            };
            publics.push(AjtaiPublic::new(&layer_params));
        }
        Ok(Self {
            publics,
            params: params.clone(),
        })
    }

    /// The prover: `k` layers of commit → fold → reset, the witness
    /// re-streamed per layer — the paper's two-pass discipline
    /// (Proposition 4.12: one streaming commit pass, then the fold pass).
    ///
    /// The layer-zero witness arrives re-iterable (the two passes each walk
    /// it once); every later layer's witness is the previous reset's
    /// handed-up `W`, packed as ring-element columns through the same
    /// [`ColumnStream`] seam.
    ///
    /// # Errors
    /// Returns the first layer whose lift leaves the checked lane.
    pub fn prove(&self, witness: &OwnedColumns) -> Result<FoldingProof, FoldError> {
        let mut layers: Vec<LayerRecord> = Vec::with_capacity(self.params.layers);
        let mut ledger_bounds = Vec::with_capacity(self.params.layers);
        let mut base_leaf_squared = BigUint::zero();
        let mut current = witness.clone();
        for layer in 0..self.params.layers {
            let public = &self.publics[layer];
            // Pass one: the streaming commit — root and digest first.
            let mut first_pass = OwnedColumns::new(current.columns().to_vec());
            let commitment = public.commit(&mut first_pass);
            // The fold challenges from the commitment digest — after the
            // root, the transcript's order.
            let challenges = fold_challenges(&commitment);
            // Pass two: the fold — leaf and folded under the challenges.
            let mut second_pass = OwnedColumns::new(current.columns().to_vec());
            let (leaf, folded) = fold_pass(public, &challenges, &mut second_pass);
            if layer == 0 {
                base_leaf_squared = lift_norm_squared(&leaf);
            }
            // The reset: `J` from the root's digest — fixed before `J` —
            // then the strict witness handed up, its norm certified in the
            // direct scope.
            let lift = centered_lift(&leaf, layer)?;
            let matrix = KaneNelson::sample(FOLDING_J_LABEL, commitment.digest, lift.len());
            let projection = matrix.apply(&lift);
            let certificate = NormCertifier::new(&matrix, &Scope::Direct)
                .expect("the folding's reset is the direct scope")
                .certify(&lift, RING_Q, reset_theta())
                .expect("the reset's theta hypothesis holds by construction");
            debug_assert!(
                certificate.completeness_holds(),
                "the honest projection stays under the KN constant"
            );
            ledger_bounds.push(KaneNelson::squared_norm(&projection));
            let sumcheck_terminal = folded.clone();
            layers.push(LayerRecord {
                commitment,
                challenges,
                leaf,
                folded,
                projection,
                sumcheck_terminal,
            });
            // The next layer's witness stream: the handed-up `W` packed
            // through the ColumnStream seam.
            let handed_up = layers[layer].projection.clone();
            current = pack_projection(&handed_up);
        }
        let tail = layers
            .last()
            .expect("the layer count is at least one")
            .projection
            .clone();
        let ledger = NormLedger::from_measured(base_leaf_squared, ledger_bounds, self.params.layers);
        Ok(FoldingProof {
            params: self.params.clone(),
            layers,
            tail,
            ledger,
        })
    }

    /// The verifier: every identity recomputed — the A·leaf wall, the
    /// reset's congruence over the integers, the norm budget, the
    /// next-layer root binding, and the ledger.
    ///
    /// # Errors
    /// Returns the first failing layer's [`FoldError`].
    pub fn verify(&self, proof: &FoldingProof) -> Result<(), FoldError> {
        if proof.layers.len() != self.params.layers || proof.layers.is_empty() {
            return Err(FoldError::LayerCount);
        }
        let mut reset_bounds = Vec::with_capacity(self.params.layers);
        let mut base_leaf_squared = BigUint::zero();
        for (layer, record) in proof.layers.iter().enumerate() {
            let public = &self.publics[layer];
            let params = public.params();
            // (a) The shape.
            if record.leaf.len() != params.rows
                || record.folded.len() != params.kappa
                || record.challenges.len() != params.columns
                || record.commitment.params != *params
                || record.projection.len() != crate::kn::ROWS
            {
                return Err(FoldError::Shape(layer));
            }
            // (b) The linear identity: A·leaf == folded — the verifier's own
            // recompute, the O(κ·r) wall of the flat lane.
            let opening = Opening {
                leaf: record.leaf.clone(),
                folded: record.folded.clone(),
                challenges: record.challenges.iter().map(|c| c.ring()).collect(),
            };
            public
                .verify(&opening)
                .map_err(|_| FoldError::LinearIdentity(layer))?;
            // (c) The sumcheck terminal binds to the fold.
            if record.sumcheck_terminal != record.folded {
                return Err(FoldError::SumcheckTerminal(layer));
            }
            // (d) The reset's congruence: the verifier recomputes `J` from
            // the root's digest — the non-circularity order — and checks
            // the handed-up projection equals `J · lift(leaf)` exactly.
            let lift = centered_lift(&record.leaf, layer)?;
            let matrix = KaneNelson::sample(FOLDING_J_LABEL, record.commitment.digest, lift.len());
            if matrix.apply(&lift) != record.projection {
                return Err(FoldError::ResetCongruence(layer));
            }
            // (e) The norm budget: Theorem 3.8's completeness side, exact.
            let witness_norm = KaneNelson::squared_norm(&lift);
            let projected_norm = KaneNelson::squared_norm(&record.projection);
            let budget = &witness_norm * BigUint::from(COMPLETENESS_FACTOR * COMPLETENESS_FACTOR);
            if projected_norm > budget {
                return Err(FoldError::NormBudget(layer));
            }
            if layer == 0 {
                base_leaf_squared = witness_norm;
            }
            reset_bounds.push(projected_norm);
            // (f) The next-layer root binding: the verifier holds `W` — it
            // recomputes the next layer's commit over the packed stream and
            // demands the same root. The layer-zero root's binding to the
            // private witness is the MSIS assumption (Lemma 4.1) — stated,
            // not checked: the verifier never holds the original witness.
            if layer + 1 < self.params.layers {
                let packed = pack_projection(&record.projection);
                let mut next_pass = OwnedColumns::new(packed.columns().to_vec());
                let next_commit = self.publics[layer + 1].commit(&mut next_pass);
                if next_commit.root != proof.layers[layer + 1].commitment.root
                    || next_commit.digest != proof.layers[layer + 1].commitment.digest
                {
                    return Err(FoldError::RootBinding(layer));
                }
            }
        }
        // (g) The tail: the last reset's handed-up witness, revealed in the
        // clear, bound to the last record and norm-checked against the
        // ledger's tail cap.
        let tail = &proof.tail;
        let expected = &proof
            .layers
            .last()
            .expect("the layer count is at least one")
            .projection;
        if tail.as_slice() != expected.as_slice() {
            return Err(FoldError::ResetCongruence(proof.layers.len() - 1));
        }
        let ledger = NormLedger::from_measured(base_leaf_squared, reset_bounds, self.params.layers);
        let tail_squared = KaneNelson::squared_norm(tail);
        let tail_cap = ledger
            .reset_caps_squared
            .last()
            .cloned()
            .unwrap_or_else(BigUint::zero);
        if tail_squared > tail_cap || !ledger.reset_holds() {
            return Err(FoldError::LedgerOverflow(proof.layers.len() - 1));
        }
        Ok(())
    }
}

/// The layer seed derivation: one seed per layer, from the lane's seed.
fn layer_seed(seed: &[u8; 32], layer: usize) -> [u8; 32] {
    let mut stream = crate::seedstream::ShakeStream::new(FOLDING_SEED_LABEL, *seed);
    let mut derived = [0_u8; 32];
    stream.fill(&mut derived);
    derived[0] ^= u8::try_from(layer).unwrap_or(0);
    derived
}

/// The fold challenges from the commitment digest — after the root.
fn fold_challenges(commitment: &Commitment) -> Vec<FoldChallenge> {
    let mut stream =
        crate::seedstream::ShakeStream::new(FOLDING_CHALLENGE_LABEL, commitment.digest);
    (0..commitment.params.columns)
        .map(|_| FoldChallenge::sample(&mut stream))
        .collect()
}

/// The fold pass: leaf and folded under the `C128`-subset challenges, one
/// streaming walk over the witness columns.
fn fold_pass(
    public: &AjtaiPublic,
    challenges: &[FoldChallenge],
    witness: &mut dyn ColumnStream,
) -> (Vec<RingElt>, Vec<RingElt>) {
    let mut leaf = vec![RingElt::zero(); public.params().rows];
    let mut folded = vec![RingElt::zero(); public.params().kappa];
    for challenge in challenges {
        let Some(column) = witness.next_column() else {
            break;
        };
        let ring_challenge = challenge.ring();
        for (leaf_element, witness_element) in leaf.iter_mut().zip(column.iter()) {
            leaf_element.add_assign(&ring_challenge.mul(witness_element));
        }
        let t_j = public.commit_column(&column);
        for (folded_element, t_k) in folded.iter_mut().zip(t_j.iter()) {
            folded_element.add_assign(&ring_challenge.mul(t_k));
        }
    }
    (leaf, folded)
}

/// The centered lift of the leaf: `i64` lanes with overflow checked against
/// the honest range the tail's discipline keeps.
fn centered_lift(leaf: &[RingElt], layer: usize) -> Result<Vec<i64>, FoldError> {
    let mut lanes = Vec::with_capacity(leaf.len() * crate::ring::RING_DIM);
    for element in leaf {
        for &coefficient in element.coefficients().iter() {
            let centered = if coefficient > RING_Q / 2 {
                i128::from(coefficient) - i128::from(RING_Q)
            } else {
                i128::from(coefficient)
            };
            let Ok(lane) = i64::try_from(centered) else {
                return Err(FoldError::LiftRange(layer));
            };
            lanes.push(lane);
        }
    }
    Ok(lanes)
}

/// The squared norm of the lifted leaf, exact.
fn lift_norm_squared(leaf: &[RingElt]) -> BigUint {
    let mut squared = BigUint::zero();
    for element in leaf {
        for &coefficient in element.coefficients().iter() {
            let centered = if coefficient > RING_Q / 2 {
                i128::from(coefficient) - i128::from(RING_Q)
            } else {
                i128::from(coefficient)
            };
            squared += BigUint::from(centered.unsigned_abs()).pow(2_u32);
        }
    }
    squared
}

/// The handed-up witness packed as the next layer's [`ColumnStream`]: the
/// `1024` centered integers as one column of eight ring elements.
fn pack_projection(projection: &[i64]) -> OwnedColumns {
    let mut coefficients = [0_u64; crate::ring::RING_DIM];
    let mut column: Vec<RingElt> = Vec::with_capacity(crate::kn::ROWS / crate::ring::RING_DIM);
    let mut count = 0;
    for &lane in projection {
        coefficients[count % crate::ring::RING_DIM] = if lane < 0 {
            (i128::from(RING_Q) + i128::from(lane)) as u64
        } else {
            lane as u64
        };
        count += 1;
        if count % crate::ring::RING_DIM == 0 {
            column.push(RingElt::from_coefficients(coefficients));
            coefficients = [0_u64; crate::ring::RING_DIM];
        }
    }
    if count % crate::ring::RING_DIM != 0 {
        column.push(RingElt::from_coefficients(coefficients));
    }
    OwnedColumns::new(vec![column])
}

/// The reset's θ: the headroom Theorem 3.8 admits at the lane's modulus —
/// `θ = q / 56 000` exactly, the hypothesis check's own edge.
fn reset_theta() -> u64 {
    RING_Q / crate::kn::MODULUS_HEADROOM
}

/// The bit length of a squared bound, as `f64` bits of the norm.
fn bits_of_norm(squared: &BigUint) -> f64 {
    if squared.is_zero() {
        return 0.0;
    }
    squared
        .to_f64()
        .map(|value| value.log2() / 2.0)
        .unwrap_or_else(|| f64::from(squared.bits() as u32) / 2.0)
}

#[cfg(test)]
mod tests {
    use super::{FoldError, FoldingParams, KestrelFolding};
    use crate::flat::OwnedColumns;
    use crate::ring::RingElt;

    fn sample_columns(seed: u64, rows: usize, columns: usize) -> Vec<Vec<RingElt>> {
        let mut state = seed | 1;
        (0..columns)
            .map(|_| {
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
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn params(layers: usize) -> FoldingParams {
        FoldingParams {
            kappa: 2,
            rows: 8,
            columns: 16,
            layers,
            seed: [0xA5_u8; 32],
            witness_bound: 1024,
        }
    }

    // keep: (a) the honest k-layer proof verifies, at every layer count
    // of the paper's regime
    #[test]
    fn honest_k_layer_proof_verifies() {
        for layers in 1..=super::MAX_LAYERS {
            let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
            let protocol = KestrelFolding::new(&params(layers)).expect("the regime");
            let proof = protocol.prove(&witness).expect("the honest lift");
            assert!(
                protocol.verify(&proof).is_ok(),
                "k = {layers}: the honest proof verifies"
            );
        }
    }

    // keep: (b) the denominator reset keeps the ledger flat — every cap
    // under the modulus — at every layer count
    #[test]
    fn reset_ledger_stays_flat() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(super::MAX_LAYERS)).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        assert!(proof.ledger.reset_holds(), "the reset caps stay under q");
        for (bound, cap) in proof
            .ledger
            .reset_bounds_squared
            .iter()
            .zip(proof.ledger.reset_caps_squared.iter().skip(1))
        {
            assert!(
                bound <= cap,
                "each measured reset bound stays under its cap"
            );
        }
        // The paper's flat-cap accounting, at our constants: the cap at
        // k = 3 sits far below the modulus.
        assert!(proof.ledger.reset_cap_bits(3) < 64.0);
    }

    // keep: (c) the unreset comparator crosses the modulus — the
    // Proposition 4.3 cliff, computed from our own constants
    #[test]
    fn unreset_ledger_crosses_the_modulus() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(super::MAX_LAYERS)).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        let cliff = proof
            .ledger
            .unreset_overflows_at()
            .expect("the unreset comparator crosses the modulus");
        assert!(
            cliff >= 3 && cliff <= 4,
            "the cliff lands in the paper's k = 3..=4 band (ours: {cliff})"
        );
        // At the regime's edge the comparator dominates the cap, and past
        // it the two curves part company for good: the denominator
        // discipline is the only thing keeping the ledger flat.
        for k in 3..proof.ledger.unreset_bounds_squared.len() {
            assert!(
                proof.ledger.unreset_bits(k) > proof.ledger.reset_cap_bits(
                    k.min(super::MAX_LAYERS)
                ),
                "at k = {k} the unreset bound dominates the reset cap"
            );
        }
        assert!(proof.ledger.unreset_bits(cliff) >= 64.0);
        assert!(proof.ledger.reset_cap_bits(super::MAX_LAYERS) < 64.0);
    }

    // keep: (d) a tampered handed-up projection is rejected — the reset's
    // congruence the verifier recomputes itself
    #[test]
    fn tampered_projection_rejected() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(3)).expect("the regime");
        let mut proof = protocol.prove(&witness).expect("the honest lift");
        proof.layers[0].projection[17] += 1;
        proof.tail = proof.layers.last().expect("tail").projection.clone();
        match protocol.verify(&proof) {
            Err(FoldError::ResetCongruence(0)) => {}
            other => panic!("the tampered projection must fail at layer 0: {other:?}"),
        }
    }

    // keep: (e) a tampered leaf is rejected — the A·leaf identity
    #[test]
    fn tampered_leaf_rejected() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(3)).expect("the regime");
        let mut proof = protocol.prove(&witness).expect("the honest lift");
        let mut coefficients = *proof.layers[0].leaf[0].coefficients();
        coefficients[3] = (coefficients[3] + 7) % crate::RING_Q;
        proof.layers[0].leaf[0] = RingElt::from_coefficients(coefficients);
        match protocol.verify(&proof) {
            Err(FoldError::LinearIdentity(0)) => {}
            other => panic!("the tampered leaf must fail the identity: {other:?}"),
        }
    }

    // keep: (f) a tampered next-layer root is rejected — the recursive
    // binding the verifier recomputes from the handed-up witness
    #[test]
    fn tampered_next_root_rejected() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(3)).expect("the regime");
        let mut proof = protocol.prove(&witness).expect("the honest lift");
        let mut root_coefficients = *proof.layers[1].commitment.root[0].coefficients();
        root_coefficients[9] = (root_coefficients[9] + 13) % crate::RING_Q;
        proof.layers[1].commitment.root[0] =
            RingElt::from_coefficients(root_coefficients);
        match protocol.verify(&proof) {
            Err(FoldError::RootBinding(0)) => {}
            other => panic!("the tampered root must fail the binding: {other:?}"),
        }
    }

    // keep: (g) the non-circularity order: J derives from the root's
    // digest alone — the same root, the same J; a different root, a
    // different J
    #[test]
    fn j_derives_from_the_root_digest_only() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(1)).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        let digest = proof.layers[0].commitment.digest;
        let lift = super::centered_lift(&proof.layers[0].leaf, 0).expect("lift");
        let first = crate::kn::KaneNelson::sample(super::FOLDING_J_LABEL, digest, lift.len());
        let again = crate::kn::KaneNelson::sample(super::FOLDING_J_LABEL, digest, lift.len());
        assert_eq!(
            first.apply(&lift),
            again.apply(&lift),
            "the same digest yields the same J"
        );
        let mut other = digest;
        other[0] ^= 1;
        let changed = crate::kn::KaneNelson::sample(super::FOLDING_J_LABEL, other, lift.len());
        assert_ne!(
            first.apply(&lift),
            changed.apply(&lift),
            "a different digest yields a different J"
        );
        // And the projection the verifier recomputes is the one the honest
        // proof carries: the congruence the check (d) runs.
        assert_eq!(first.apply(&lift), proof.layers[0].projection);
    }

    // keep: (h) the layer count leaves the paper's regime
    #[test]
    fn layer_count_is_bounded() {
        assert!(matches!(
            KestrelFolding::new(&params(0)),
            Err(FoldError::LayerCount)
        ));
        assert!(matches!(
            KestrelFolding::new(&params(4)),
            Err(FoldError::LayerCount)
        ));
    }

    // keep: (i) the two-pass commit matches the flat lane's own commit —
    // the seam identity the folding enters through
    #[test]
    fn folding_commit_matches_the_flat_lane() {
        let columns = sample_columns(0x5eed, 8, 16);
        let witness = OwnedColumns::new(columns);
        let protocol = KestrelFolding::new(&params(1)).expect("the regime");
        let proof = protocol.prove(&witness.clone()).expect("the honest lift");
        let flat = protocol.publics[0].commit(&mut witness.clone());
        assert_eq!(
            proof.layers[0].commitment.root, flat.root,
            "the folding's pass-one commit is the flat lane's own"
        );
        assert_eq!(proof.layers[0].commitment.digest, flat.digest);
    }

    // keep: (j) the byte profile: the digest-tail mode prices the paper's
    // transcript shape, strictly below the reveal mode
    #[test]
    fn byte_profile_prices_both_wire_modes() {
        let witness = OwnedColumns::new(sample_columns(0xfeed, 8, 16));
        let protocol = KestrelFolding::new(&params(3)).expect("the regime");
        let proof = protocol.prove(&witness).expect("the honest lift");
        let profile = proof.byte_profile();
        assert_eq!(profile.len(), 3);
        for layer in &profile {
            assert!(layer.total_digest_tail() < layer.total());
        }
        // Layer zero carries the leaf; the tail layers carry the 8-KiB
        // projections beside the paper's ~7-KiB shape.
        assert!(profile[0].leaf > 0);
        assert!(profile[1].projection >= 8 * 1024);
    }

    // keep: (k) the Table 7 law: the folding's reset mints the direct
    // scope, and the recursive scope refuses
    #[test]
    fn the_reset_is_the_direct_scope() {
        use crate::kn::{NormCertifier, Scope};
        assert!(NormCertifier::new(&dummy_matrix(), &Scope::Direct).is_some());
        assert!(NormCertifier::new(&dummy_matrix(), &Scope::Recursive).is_none());
    }

    fn dummy_matrix() -> crate::kn::KaneNelson {
        crate::kn::KaneNelson::sample(b"test", [1_u8; 32], 8)
    }
}
