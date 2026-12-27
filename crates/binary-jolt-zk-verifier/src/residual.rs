//! The affine batch and the residual zero-check: from the intermediate block
//! to the ordered equations on the private coordinates that the opening must
//! prove. Each equation is an affine row `b + ⟨a, p⟩ = 0`, and the residual
//! cells follow the stage sends and intermediate slots (`Cells`).

use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::{phase_bits, GrindBits};
use binary_jolt_verifier::sumcheck::round;
use binary_jolt_verifier::transcript::{absorb_send, absorb_tag, SessionTranscript};
use binary_jolt_verifier::{ClearDomain, WireFormat};
use binary_jolt_zk_common::residual::{eq_table, mask_term, row_variables, Cells, Tables, DEGREE};
use binary_jolt_zk_common::rows::{affine_batch, combine, ObligationId, RowError};
use binary_jolt_zk_common::{AffineRow, PadIndex, ResidualVar, F128};
use thiserror::Error;

use crate::entry::with_stream;
use crate::rows::{Recorded, Resolved};

/// Draws of each covered coordinate before the sampler gives up.
pub const COVER_ATTEMPTS: usize = 4;

const ONE: F128 = F128::from_raw(1);

/// The transmitted fields, from the intermediate block to the endpoint, and
/// the grinding nonces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidualProof {
    pub intermediates: Vec<F128>,
    pub mask_sum: F128,
    /// Each round's constant term, then its coefficients of degree two to `d`.
    pub rounds: Vec<[F128; DEGREE]>,
    /// `(a, b, c)`.
    pub endpoint: [F128; 3],
    /// One nonce for each positive grinding site, in event order.
    pub nonces: Vec<u64>,
}

impl ResidualProof {
    /// The segment's bytes for `shape` under `grinds`, including the nonce of
    /// each positive grinding site.
    pub fn len(shape: Shape, grinds: &Grinds) -> usize {
        let bytes = |piece| match piece {
            Piece::Intermediates => 16 * shape.slots,
            Piece::MaskSum => 16,
            Piece::Round => 16 * DEGREE,
            Piece::Endpoint => 48,
            Piece::Nonce => 8,
        };
        pieces(shape, grinds).map(bytes).sum()
    }

    /// A ceiling on [`Self::len`] for any shape that fits a carry of `carry`
    /// fields: at most `carry` slots and rounds, with every nonce present.
    pub fn ceiling(carry: usize) -> Option<usize> {
        let per = 16 + 16 * DEGREE + 8;
        carry.checked_mul(per)?.checked_add(16 + 48 + 3 * 8)
    }

    /// Reads the residual segment of `recorded`'s shape under `grinds`, which
    /// starts at offset `at` and must end where the segment ends.
    pub fn read(
        segment: &[u8],
        at: usize,
        recorded: &Recorded,
        grinds: &Grinds,
    ) -> Result<Self, BinaryJoltVerifierError> {
        with_stream(segment, at, |mut stream| {
            let mut proof = Self {
                intermediates: Vec::new(),
                mask_sum: F128::default(),
                rounds: Vec::new(),
                endpoint: [F128::default(); 3],
                nonces: Vec::new(),
            };
            let shape = recorded.shape();
            for piece in pieces(shape, grinds) {
                match piece {
                    Piece::Intermediates => proof.intermediates = stream.vector(shape.slots)?,
                    Piece::MaskSum => [proof.mask_sum] = stream.values()?,
                    Piece::Round => proof.rounds.push(stream.values()?),
                    Piece::Endpoint => proof.endpoint = stream.values()?,
                    Piece::Nonce => proof.nonces.push(stream.word()?),
                }
            }
            stream.finish()?;
            Ok(proof)
        })
    }

    /// The slot, round and nonce counts of `recorded`'s shape under `grinds`.
    fn check(&self, recorded: &Recorded, grinds: &Grinds) -> Result<(), ResidualError> {
        recorded.check_slots(&self.intermediates)?;
        let (expected, got) = (recorded.shape().k, self.rounds.len());
        if got != expected {
            return Err(ResidualError::Rounds { expected, got });
        }
        let (expected, got) = (grinds.nonces(recorded.shape()), self.nonces.len());
        if got != expected {
            return Err(ResidualError::Nonces { expected, got });
        }
        Ok(())
    }

    /// The bytes that [`Self::read`] reads, once the counts fit.
    pub fn to_bytes(&self, recorded: &Recorded, grinds: &Grinds) -> Result<Vec<u8>, ResidualError> {
        self.check(recorded, grinds)?;
        let mut bytes = Vec::new();
        let (mut rounds, mut nonces) = (self.rounds.iter(), self.nonces.iter());
        for piece in pieces(recorded.shape(), grinds) {
            let fields = match piece {
                Piece::Intermediates => &self.intermediates[..],
                Piece::MaskSum => &[self.mask_sum][..],
                Piece::Round => rounds.next().map_or(&[][..], |round| &round[..]),
                Piece::Endpoint => &self.endpoint[..],
                Piece::Nonce => {
                    bytes.extend(
                        nonces
                            .next()
                            .into_iter()
                            .flat_map(|nonce| nonce.to_le_bytes()),
                    );
                    continue;
                }
            };
            bytes.extend(fields.iter().flat_map(|field| field.to_raw().to_le_bytes()));
        }
        Ok(bytes)
    }
}

/// An item of the residual segment, which follows the event order of [`bind`]
/// with each nonce at its grinding site.
#[derive(Clone, Copy)]
enum Piece {
    Intermediates,
    MaskSum,
    Round,
    Endpoint,
    Nonce,
}

/// The sizes that fix the residual segment: the intermediate slots, the
/// affine and product row counts, and the rounds `k`, which count the
/// variables over the product rows' pairs rather than the rows. Only
/// [`Plan::shape`](crate::rows::Plan::shape) builds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub(crate) slots: usize,
    pub(crate) affine: usize,
    pub(crate) products: usize,
    pub(crate) k: usize,
}

fn pieces(shape: Shape, grinds: &Grinds) -> impl Iterator<Item = Piece> + '_ {
    let nonce = move |site| grinds.at(site, shape).map(|_| Piece::Nonce);
    let rounds =
        (0..shape.k).flat_map(move |round| [Some(Piece::Round), nonce(Site::Round(round))]);
    let head = [
        Some(Piece::Intermediates),
        nonce(Site::Rho),
        nonce(Site::Tau),
        Some(Piece::MaskSum),
        nonce(Site::Epsilon),
    ];
    let tail = rounds.chain([Some(Piece::Endpoint)]);
    head.into_iter().chain(tail).flatten()
}

/// An equation of the residual suffix of the opening list, in list order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Equation {
    AffineBatch,
    MaskSum,
    /// `A(α) + ξ_A (α_1² − α_1) = a`.
    CoverA,
    /// `B(α) + ξ_B (α_2² − α_2) = b`.
    CoverB,
    /// `C(α) + π_C = c`.
    Target,
    /// `U(α) + q π_C = v − q (a b − c)`.
    Combined,
}

impl Equation {
    /// The residual suffix in list order.
    pub const SUFFIX: [Self; 6] = [
        Self::AffineBatch,
        Self::MaskSum,
        Self::CoverA,
        Self::CoverB,
        Self::Target,
        Self::Combined,
    ];
}

/// The stage obligations, then the residual suffix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub obligations: Vec<(ObligationId, AffineRow<F128>)>,
    pub equations: [(Equation, AffineRow<F128>); 6],
}

#[derive(Debug, Error)]
pub enum ResidualError {
    #[error(transparent)]
    Rows(#[from] RowError),
    #[error("the residual sends {got} rounds where its layout has {expected}")]
    Rounds { expected: usize, got: usize },
    #[error("the send sink returns {got} fields for an event of width {expected}")]
    Width { expected: usize, got: usize },
    #[error("no draw of covered coordinate {0} fell outside {{0, 1}}")]
    Exhausted(usize),
    #[error("the grind before the {0:?} draw fails")]
    Grind(Site),
    #[error("the {0:?} site needs more than the maximum difficulty")]
    Difficulty(Site),
    #[error("the residual carries {got} nonces where its sites need {expected}")]
    Nonces { expected: usize, got: usize },
    #[error(transparent)]
    Transcript(#[from] BinaryJoltVerifierError),
}

/// The challenge of residual round `round`, outside `{0, 1}` for the two
/// covered coordinates.
pub fn round_challenge<T: SessionTranscript>(
    transcript: &mut T,
    round: usize,
) -> Result<F128, ResidualError> {
    match round {
        0 | 1 => outside_boolean(round, || draw(transcript)),
        _ => draw(transcript),
    }
}

/// The first of [`COVER_ATTEMPTS`] draws that is neither zero nor one.
pub fn outside_boolean(
    coordinate: usize,
    mut draw: impl FnMut() -> Result<F128, ResidualError>,
) -> Result<F128, ResidualError> {
    for _ in 0..COVER_ATTEMPTS {
        let value = draw()?;
        if value != F128::default() && value != ONE {
            return Ok(value);
        }
    }
    Err(ResidualError::Exhausted(coordinate))
}

pub fn draw<T: SessionTranscript>(transcript: &mut T) -> Result<F128, ResidualError> {
    let value = transcript
        .challenge()
        .map_err(BinaryJoltVerifierError::from)?;
    Ok(value)
}

/// `X² − X` at a covered coordinate.
pub fn cover(x: F128) -> F128 {
    x * x + x
}

/// A grinding site of the residual, in event order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    Rho,
    Tau,
    Epsilon,
    Round(usize),
}

/// The residual's difficulties. [`Self::of`] computes them from the recorded
/// shape (`specs/zk-pads-and-residual.md`, "Phase checks"); the admitted
/// schedule stores none. A `None` site carries no nonce.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Grinds {
    pub rho: Option<GrindBits>,
    pub tau: Option<GrindBits>,
    pub epsilon: Option<GrindBits>,
    pub round: Option<GrindBits>,
}

impl Grinds {
    /// The law of `shape`'s sizes, which both sides compute before the
    /// residual segment. It refuses a shape whose law needs more than the
    /// maximum difficulty.
    pub fn of(shape: Shape) -> Result<Self, ResidualError> {
        Self::sizes(shape.affine, shape.products)
    }

    /// `ρ` charges `max(m_aff − 1, 0)` units of `1/|F|`, `τ` its length, `ε`
    /// one, and every round `d + 1`, the covered rounds' charge over
    /// `F ∖ {0, 1}`.
    fn sizes(affine: usize, products: usize) -> Result<Self, ResidualError> {
        let charge = |site, units: usize| {
            let units = u64::try_from(units).unwrap_or(u64::MAX);
            phase_bits(units).map_err(|_| ResidualError::Difficulty(site))
        };
        Ok(Self {
            rho: charge(Site::Rho, affine.saturating_sub(1))?,
            tau: charge(Site::Tau, row_variables(products))?,
            epsilon: charge(Site::Epsilon, 1)?,
            round: charge(Site::Round(0), DEGREE + 1)?,
        })
    }

    /// The difficulty at `site`: `None` where the site is free or `shape`
    /// has no such draw (`τ` over at most one row, a round past `k`).
    pub fn at(&self, site: Site, shape: Shape) -> Option<GrindBits> {
        match site {
            Site::Rho => self.rho,
            Site::Tau => self.tau.filter(|_| row_variables(shape.products) > 0),
            Site::Epsilon => self.epsilon,
            Site::Round(round) => self.round.filter(|_| round < shape.k),
        }
    }

    /// The number of nonces a residual proof of `shape` carries.
    pub fn nonces(&self, shape: Shape) -> usize {
        let pieces = pieces(shape, self);
        pieces.filter(|piece| matches!(piece, Piece::Nonce)).count()
    }
}

/// One side of the residual: the prover computes and sends each vector, and
/// the verifier reads it from the proof. [`bind`] frames and absorbs what the
/// side returns.
pub trait Side<T> {
    fn intermediates(&mut self) -> Result<Vec<F128>, ResidualError>;
    fn mask_sum(&mut self, resolved: &Resolved, tau: &[F128]) -> Result<F128, ResidualError>;
    fn round(
        &mut self,
        round: usize,
        epsilon: F128,
        alpha: &[F128],
    ) -> Result<[F128; DEGREE], ResidualError>;
    fn challenge(&mut self, round: usize, challenge: F128);
    fn endpoint(&mut self) -> Result<[F128; 3], ResidualError>;
    /// The nonce of a positive site, at the transcript state before it.
    fn nonce(&mut self, transcript: &T, bits: GrindBits) -> Result<Option<u64>, ResidualError>;
}

/// The bound residual: its proof, the resolved relation and every draw. Only
/// [`bind`] builds one, so its draws fit the recorded shape.
pub struct Bound {
    proof: ResidualProof,
    cells: Cells,
    resolved: Resolved,
    rho: F128,
    tau: Vec<F128>,
    epsilon: F128,
    alpha: Vec<F128>,
}

/// The one event order of the residual, for the prover and the verifier.
/// A block tag comes before the sends at its site, and a grind before the
/// draw that follows it.
pub fn bind<T: SessionTranscript, S: Side<T>>(
    recorded: &Recorded,
    grinds: &Grinds,
    side: &mut S,
    transcript: &mut T,
) -> Result<Bound, ResidualError> {
    let (shape, mut nonces) = (recorded.shape(), Vec::new());
    let mut grind = |site, side: &mut S, transcript: &mut T| {
        let Some(bits) = grinds.at(site, shape) else {
            return Ok(());
        };
        let nonce = side.nonce(transcript, bits)?;
        transcript
            .check_public_grind(bits.get().into(), nonce)
            .map_err(|_| ResidualError::Grind(site))?;
        nonces.extend(nonce);
        Ok::<_, ResidualError>(())
    };
    absorb_tag(transcript, "intermediates");
    let intermediates = side.intermediates()?;
    absorb_send(transcript, &intermediates);
    let resolved = recorded.resolve(&intermediates)?;
    grind(Site::Rho, side, transcript)?;
    let rho = draw(transcript)?;
    grind(Site::Tau, side, transcript)?;
    let tau = (0..row_variables(shape.products))
        .map(|_| draw(transcript))
        .collect::<Result<Vec<_>, _>>()?;
    absorb_tag(transcript, "binary-residual");
    let mask_sum = side.mask_sum(&resolved, &tau)?;
    absorb_send(transcript, &[mask_sum]);
    grind(Site::Epsilon, side, transcript)?;
    let epsilon = draw(transcript)?;
    let k = shape.k;
    let (mut alpha, mut rounds) = (Vec::with_capacity(k), Vec::with_capacity(k));
    for round in 0..k {
        let message = side.round(round, epsilon, &alpha)?;
        absorb_send(transcript, &message);
        grind(Site::Round(round), side, transcript)?;
        let challenge = round_challenge(transcript, round)?;
        side.challenge(round, challenge);
        alpha.push(challenge);
        rounds.push(message);
    }
    let endpoint = side.endpoint()?;
    absorb_send(transcript, &endpoint);
    Ok(Bound {
        proof: ResidualProof {
            intermediates,
            mask_sum,
            rounds,
            endpoint,
            nonces,
        },
        cells: recorded.cells(),
        resolved,
        rho,
        tau,
        epsilon,
        alpha,
    })
}

struct Reader<'a> {
    proof: &'a ResidualProof,
    nonces: usize,
}

impl<T> Side<T> for Reader<'_> {
    fn intermediates(&mut self) -> Result<Vec<F128>, ResidualError> {
        Ok(self.proof.intermediates.clone())
    }
    fn mask_sum(&mut self, _: &Resolved, _: &[F128]) -> Result<F128, ResidualError> {
        Ok(self.proof.mask_sum)
    }
    fn round(
        &mut self,
        round: usize,
        _: F128,
        _: &[F128],
    ) -> Result<[F128; DEGREE], ResidualError> {
        let got = self.proof.rounds.len();
        let expected = round + 1;
        self.proof
            .rounds
            .get(round)
            .copied()
            .ok_or(ResidualError::Rounds { expected, got })
    }
    fn challenge(&mut self, _: usize, _: F128) {}
    fn endpoint(&mut self) -> Result<[F128; 3], ResidualError> {
        Ok(self.proof.endpoint)
    }
    fn nonce(&mut self, _: &T, _: GrindBits) -> Result<Option<u64>, ResidualError> {
        self.nonces += 1;
        Ok(self.proof.nonces.get(self.nonces - 1).copied())
    }
}

/// Binds the residual's sends and returns the equations that the opening
/// must prove. It accepts nothing by itself, and it checks the slot, round
/// and nonce counts before it binds anything.
pub fn verify<T: SessionTranscript>(
    recorded: &Recorded,
    proof: &ResidualProof,
    grinds: &Grinds,
    transcript: &mut T,
) -> Result<Opening, ResidualError> {
    proof.check(recorded, grinds)?;
    let mut reader = Reader { proof, nonces: 0 };
    let bound = bind(recorded, grinds, &mut reader, transcript)?;
    Ok(conclude(bound)?.1)
}

/// The bound residual's proof and the equations that the opening must prove,
/// the same for the prover and the verifier.
pub fn conclude(bound: Bound) -> Result<(ResidualProof, Opening), ResidualError> {
    let Bound {
        proof,
        cells,
        resolved,
        rho,
        tau,
        epsilon,
        alpha,
    } = bound;
    let relation = &resolved.relation;
    let zero = AffineRow::constant(F128::default());
    let tables = Tables::new(&relation.products, &tau, zero, |row| {
        Ok::<_, RowError>(row.clone())
    })?;
    let mut claim = proof.mask_sum;
    for (message, &challenge) in proof.rounds.iter().zip(&alpha) {
        let format = WireFormat::Compressed;
        claim = round::evaluate(&ClearDomain, format, message, &claim, challenge)
            .ok_or(RowError::Overflow)?;
    }

    let [a, b, c] = proof.endpoint;
    let at = eq_table(&alpha);
    let q = epsilon * at.iter().zip(&tables.w).map(|(x, w)| *x * *w).sum::<F128>();
    let pad = |index| ResidualVar::Pad(PadIndex(index));
    let masks = |constant, weight: &dyn Fn(usize, usize) -> F128| {
        let mut form = AffineRow::constant(constant);
        for i in 0..=cells.k {
            let terms = (0..DEGREE).map(|e| (pad(cells.mask(i, e)), weight(i, e)));
            form.terms.extend(terms);
        }
        form
    };
    let factor = |table: &[AffineRow<F128>], cell, coefficient, sent| {
        let mut form = combine(at.iter().copied().zip(table));
        form.terms.push((pad(cell), coefficient));
        form.constant += sent;
        form
    };
    let [first, second] = [0, 1].map(|j| alpha.get(j).map_or(ONE, |&x| cover(x)));
    let mut combined = masks(claim + q * (a * b + c), &|i, e| {
        mask_term(i, e, cells.k, &alpha)[0]
    });
    combined.terms.push((pad(cells.target()), q));
    let mask_sum = |i, e| mask_term(i, e, cells.k, &[]).iter().skip(1).copied().sum();
    let opening = Opening {
        equations: [
            (Equation::AffineBatch, affine_batch(&relation.affine, rho)),
            (Equation::MaskSum, masks(proof.mask_sum, &mask_sum)),
            (
                Equation::CoverA,
                factor(&tables.a, cells.cover_a(), first, a),
            ),
            (
                Equation::CoverB,
                factor(&tables.b, cells.cover_b(), second, b),
            ),
            (Equation::Target, factor(&tables.c, cells.target(), ONE, c)),
            (Equation::Combined, combined),
        ],
        obligations: resolved.obligations,
    };
    Ok((proof, opening))
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "a panic is how a test fails")]
mod tests {
    use super::{absorb_send, draw, Grinds, ResidualError, Site};
    use binary_jolt_verifier::bitz::piop::Window;
    use binary_jolt_verifier::grinding::GrindBits;
    use binary_jolt_verifier::transcript::{
        recorded_fixture, BinaryJoltTranscript, RecordedTranscript,
    };
    use binary_jolt_verifier::FieldTranscript;
    use binary_jolt_zk_common::F128;

    // keep: (d) the formats spec's probes of the S2 binary residual endpoint,
    // with an empty send before it that absorbs nothing, and of the S5 prime
    // residual endpoint as a raw window.
    #[test]
    fn endpoint_send_matches_the_fixture() {
        let frame = |send: fn(&mut RecordedTranscript)| {
            let mut tape = recorded_fixture(b"residual");
            send(&mut tape);
            tape.absorbed().concat()
        };
        let id: [u8; 32] = std::array::from_fn(|i| i as u8);
        let binary: [u8; 120] = frame(|tape| {
            absorb_send::<_, F128>(tape, &[]);
            absorb_send(tape, &[1, 2, 3].map(F128::from_raw));
        })
        .try_into()
        .unwrap();
        let next = draw(&mut BinaryJoltTranscript::new(&id.into(), &binary)).unwrap();
        let want = hex::decode("41828d350d56f2f782d2d5ce34bc042e").unwrap();
        assert_eq!(
            next,
            F128::from_raw(u128::from_le_bytes(want.try_into().unwrap()))
        );
        let prime: [u8; 96] = frame(|tape| absorb_send(tape, &[4u128, 5]))
            .try_into()
            .unwrap();
        let mut prime = BinaryJoltTranscript::new(&id.into(), &prime);
        let Window(next) = FieldTranscript::<Window>::challenge(&mut prime).unwrap();
        let want =
            "1ad7cf613b16248d83ef13908c105f8fa68133cb27f29993f133695391ccf26e44f4f6dbdc43c0af";
        assert_eq!(hex::encode(next), want);
    }

    // keep: (c) the residual's difficulties follow the S2 phase checks, and a shape above the cap refuses
    #[test]
    fn the_difficulties_are_the_law_of_the_sizes() {
        let bits = |rho, tau, epsilon, round| Grinds {
            rho: GrindBits::new(rho),
            tau: GrindBits::new(tau),
            epsilon: GrindBits::new(epsilon),
            round: GrindBits::new(round),
        };
        assert_eq!(Grinds::sizes(2, 2).unwrap(), bits(0, 0, 0, 3));
        assert_eq!(Grinds::sizes(3, 5).unwrap(), bits(1, 2, 0, 3));
        assert_eq!(Grinds::sizes(1 << 20, 1 << 16).unwrap(), bits(20, 4, 0, 3));
        assert_eq!(Grinds::sizes((1 << 25) + 1, 1).unwrap(), bits(25, 0, 0, 3));
        let above = Grinds::sizes((1 << 25) + 2, 1);
        assert!(matches!(above, Err(ResidualError::Difficulty(Site::Rho))));
    }
}
