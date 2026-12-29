//! The BitZ auxiliary source: one WHIR root over the nonterminal partial tables of
//! [`AuxLayout`], at the rate P6 chose.
//!
//! The payload is a bit table of `2^variables` bits, low coordinate first: the low seven
//! coordinates are the bit position inside a 128-bit packed symbol, the eighth is the column
//! half, and the rest are the WHIR row. Table k + 1 of the exponent claims sits at its layout
//! offset, a multiple of 128; a pad-block chain's tables need not be aligned to their size.
//!
//! The auxiliary root participates in three steps, in transcript order:
//! - [`commit_session`]: `IntegerAuxiliary`, the descriptor, then the root's complete
//!   WHIR commit session (root, sample points, sample answers). It finishes before the exponent
//!   entry point binds the terminal partials, and it is absent for a one-level schedule.
//! - [`reduce`]: the hosted outer reduction combines the auxiliary bit claims into one
//!   opening claim.
//! - [`open`]: `OpenAuxiliary`, then the root's own opening, independent of the
//!   original opening. Its last closing round carries the terminal site.

pub mod reduce;

use crate::hash_suite::SUB_PROTOCOL_SUITE;
use crate::{
    bitz::front::FrontError,
    bitz::{
        exponent::BitzError,
        plan::{AuxLayout, AuxRoot, Levels},
    },
    commitment::{BitsCommitmentScheme, BitsGeometry},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    points::PointsError,
    proof::stream::Stream,
    stages::reduce::cycles::columns::ColumnsClaim,
    transcript::PayloadError,
    whir::{
        error::WhirError,
        merkle::MerkleScratch,
        params::{ParameterSet, Schedule, TraceContext, TraceOpening},
        wire::WhirCommitment,
        WhirBits, WhirVerifierState,
    },
};
use binary_jolt_arith::LOG_SHEET_COLUMNS;
use jolt_field::F128;
use jolt_sumcheck::SumcheckError;
use jolt_transcript::{FieldTranscript, VerificationError};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum AuxError {
    #[error("the schedule's auxiliary layout and root disagree")]
    Plan,
    #[error("no shrink-one parameter set has rate 2^-{rate_log}")]
    Rate { rate_log: u8 },
    #[error("an auxiliary commitment is present without a root, or absent with one")]
    Presence,
    #[error("the auxiliary commitment does not decode under the planned geometry")]
    Commitment,
    #[error("the auxiliary commitment uses parameter set {got}, not the planned {expected}")]
    Parameters { expected: u8, got: u8 },
    #[error("a claim term does not lie on an auxiliary table")]
    Term,
    #[error("the auxiliary opening does not decode")]
    Opening,
    #[error(transparent)]
    Whir(#[from] WhirError),
    #[error(transparent)]
    Bitz(#[from] BitzError),
    #[error(transparent)]
    Sumcheck(#[from] SumcheckError<F128>),
    #[error(transparent)]
    Points(#[from] PointsError),
    #[error(transparent)]
    Payload(#[from] PayloadError),
    #[error(transparent)]
    Transcript(#[from] VerificationError),
}

/// The planned auxiliary root: the layout of its tables, its WHIR geometry and parameter set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxSource {
    layout: AuxLayout,
    geometry: BitsGeometry,
    parameters: ParameterSet,
}

impl AuxSource {
    pub const OPENING: TraceOpening = TraceOpening::Public;

    /// The root a schedule commits: none for a one-level schedule. The layout and P6's root
    /// must agree on presence and capacity.
    pub fn new(levels: &Levels, root: Option<&AuxRoot>) -> Result<Option<Self>, AuxError> {
        let layout = levels.aux_layout();
        let (log_capacity, root) = match (layout.capacity_log(), root) {
            (None, None) => return Ok(None),
            (Some(log_capacity), Some(root)) if root.log_capacity == log_capacity => {
                (log_capacity, root)
            }
            _ => return Err(AuxError::Plan),
        };
        let geometry = BitsGeometry {
            log_rows: usize::from(log_capacity)
                .saturating_sub(LOG_SHEET_COLUMNS)
                .max(1),
        };
        geometry.validate()?;
        Ok(Some(Self {
            layout,
            geometry,
            parameters: parameter_set(root.rate_log)?,
        }))
    }

    /// Reads exactly the commit session fixed by this source, leaving subsequent
    /// integer messages untouched. WHIR owns the parameter prefix and sample grammar.
    pub(crate) fn commitment_prefix(&self, bytes: &[u8]) -> Result<usize, AuxError> {
        let length = WhirCommitment::encoded_length(&self.schedule()?, self.parameters);
        let prefix = bytes.get(..length).ok_or(AuxError::Bitz(BitzError::Decode(
            ProofDecodeError::Truncated,
        )))?;
        let parameters = WhirCommitment::first_pass(prefix, self.geometry, Self::OPENING)
            .ok_or(AuxError::Commitment)?;
        if parameters != self.parameters {
            return Err(AuxError::Parameters {
                expected: self.parameters.id(),
                got: parameters.id(),
            });
        }
        Ok(length)
    }

    pub fn layout(&self) -> &AuxLayout {
        &self.layout
    }

    pub fn geometry(&self) -> BitsGeometry {
        self.geometry
    }

    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The root's WHIR schedule under its opening.
    pub fn schedule(&self) -> Result<Schedule, WhirError> {
        TraceContext::for_opening(self.geometry, self.parameters, Self::OPENING)
            .map(TraceContext::into_schedule)
    }

    /// Coordinates of the committed bit table: eight column coordinates and the rows.
    pub fn variables(&self) -> usize {
        LOG_SHEET_COLUMNS + self.geometry.log_rows
    }
}

/// The legacy auxiliary candidates: entry `rate_log - 1` is the shrink-one set of rate
/// `2^-rate_log`, `r1-s1` to `r4-s1` then the auxiliary `r5-s1` to `r8-s1`.
const AUXILIARY_SETS: [u8; 8] = [1, 2, 3, 4, 7, 8, 9, 10];

/// The shrink-one candidate of rate `2^-rate_log` from [`AUXILIARY_SETS`].
fn parameter_set(rate_log: u8) -> Result<ParameterSet, AuxError> {
    usize::from(rate_log)
        .checked_sub(1)
        .and_then(|i| AUXILIARY_SETS.get(i))
        .and_then(|&id| ParameterSet::new(id).ok())
        .filter(|set| set.shrink() == 1 && set.log_inverse_rate() == rate_log)
        .ok_or(AuxError::Rate { rate_log })
}

/// The root after its commit session, retained for the reduction and the opening.
#[derive(Debug)]
pub struct AuxCommitted {
    source: AuxSource,
    state: WhirVerifierState,
}

impl AuxCommitted {
    pub fn source(&self) -> &AuxSource {
        &self.source
    }
}

/// The auxiliary commit session. A planned root needs its commitment bytes and an absent one
/// needs none. The exponent entry point then binds the terminal partials.
pub fn commit_session<T: FieldTranscript<F128>>(
    source: Option<AuxSource>,
    commitment: Option<&[u8]>,
    transcript: &mut T,
) -> Result<Option<AuxCommitted>, AuxError> {
    let (source, bytes) = match (source, commitment) {
        (None, None) => return Ok(None),
        (Some(source), Some(bytes)) => (source, bytes),
        _ => return Err(AuxError::Presence),
    };
    let commitment = WhirCommitment::read_for(bytes, source.geometry, AuxSource::OPENING)
        .ok_or(AuxError::Commitment)?;
    if commitment.parameters != source.parameters {
        return Err(AuxError::Parameters {
            expected: source.parameters.id(),
            got: commitment.parameters.id(),
        });
    }
    check_commitment(source, &commitment, transcript).map(Some)
}

pub(super) fn commit_stream<T: FieldTranscript<F128>>(
    source: Option<AuxSource>,
    stream: &mut Stream<'_>,
    transcript: &mut T,
) -> Result<Option<AuxCommitted>, BinaryJoltVerifierError> {
    let Some(source) = source else {
        return Ok(None);
    };
    let samples = source
        .schedule()
        .map_err(AuxError::from)
        .map_err(FrontError::from)?
        .commit_samples();
    let commitment = WhirCommitment::read_stream(stream, source.parameters, samples)?;
    Ok(Some(
        check_commitment(source, &commitment, transcript).map_err(FrontError::from)?,
    ))
}

fn check_commitment<T: FieldTranscript<F128>>(
    source: AuxSource,
    commitment: &WhirCommitment,
    transcript: &mut T,
) -> Result<AuxCommitted, AuxError> {
    let state = WhirBits::verify_commit(
        &(),
        SUB_PROTOCOL_SUITE,
        source.geometry,
        AuxSource::OPENING,
        commitment,
        transcript,
    )?;
    Ok(AuxCommitted { source, state })
}

/// The root's single claim after the hosted outer sumcheck, waiting for its opening, with
/// partials of the stage domain's value `V`.
#[derive(Debug)]
pub struct AuxPending<V = F128> {
    state: WhirVerifierState,
    claim: ColumnsClaim<V>,
}

impl<V> AuxPending<V> {
    pub fn claim(&self) -> &ColumnsClaim<V> {
        &self.claim
    }
}

/// The auxiliary opening on the root's own schedule, under the source's opening.
pub fn open<T: FieldTranscript<F128>>(
    pending: AuxPending,
    proof: &[u8],
    transcript: &mut T,
) -> Result<(), AuxError> {
    open_in(pending, proof, transcript, &mut MerkleScratch::default())
}

pub(crate) fn open_in<T: FieldTranscript<F128>>(
    pending: AuxPending,
    proof: &[u8],
    transcript: &mut T,
    scratch: &mut MerkleScratch,
) -> Result<(), AuxError> {
    let AuxPending { state, claim } = pending;
    let proof = state.opening_span(proof).ok_or(AuxError::Opening)?;
    WhirBits::verify_opening_span(state, &claim.opening(), proof, transcript, scratch)?;
    Ok(())
}

pub fn open_stream<T: FieldTranscript<F128>>(
    pending: AuxPending,
    stream: &mut Stream<'_>,
    transcript: &mut T,
    scratch: &mut MerkleScratch,
) -> Result<(), BinaryJoltVerifierError> {
    WhirBits::verify_opening_stream(
        pending.state,
        &pending.claim.opening(),
        stream,
        transcript,
        scratch,
    )
}

#[cfg(test)]
mod tests {
    use super::{parameter_set, AuxError};

    // keep: (a) each auxiliary rate log names its listed shrink-one set, and no other rate is admitted
    #[test]
    fn rate_logs_name_the_listed_sets() {
        for (rate_log, id) in (1..=8).zip([1, 2, 3, 4, 7, 8, 9, 10]) {
            assert!(matches!(parameter_set(rate_log), Ok(set) if set.id() == id));
        }
        for rate_log in [0, 9] {
            assert!(
                matches!(parameter_set(rate_log), Err(AuxError::Rate { rate_log: r }) if r == rate_log)
            );
        }
    }
}
