//! A private trace commitment from its binding to its opening
//! (`specs/zk-whir.md`, "Leaves, commitments and sessions").

use super::*;

/// A private trace commitment bound on the masked schedule of its admitted row
/// ([`private_trace_schedule`](crate::admission::descriptor::RegistrationDescriptor::private_trace_schedule)),
/// with one tree tag per level. The zero-knowledge layer builds each tag from
/// the session nonce.
#[derive(Debug)]
pub struct PrivateTrace {
    state: WhirVerifierState,
    tags: Vec<TreeTag>,
}

impl PrivateTrace {
    /// The rows of two cells that a private trace `schedule` commits: the
    /// clear rows, then zeros up to the version 1 cutoff.
    pub fn geometry(schedule: &Schedule) -> BitsGeometry {
        BitsGeometry {
            log_rows: schedule.mu().saturating_sub(1),
        }
    }

    /// Binds `commitment` on `schedule` under `suite`: the root, the padded
    /// sample points, then their answers. Refuses a clear schedule, and a tag
    /// count other than one per level, before any transcript effect.
    pub fn commit<T: FieldTranscript<F128>>(
        suite: HashSuite,
        schedule: Schedule,
        tags: Vec<TreeTag>,
        commitment: &WhirCommitment,
        transcript: &mut T,
    ) -> Result<Self, WhirError> {
        if !schedule.masked() {
            return Err(WhirError::InvalidSchedule { level: 0 });
        }
        WhirCommitment::check_length(WhirPart::Levels, schedule.levels().len(), tags.len())?;
        let geometry = Self::geometry(&schedule);
        let context = OracleContext::Geometry(schedule);
        let state =
            WhirBits::commit_with_context(suite, geometry, context, commitment, transcript)?;
        Ok(Self { state, tags })
    }

    /// Opens the commitment from its section of the proof stream, starting
    /// from the packing claim that `packing` forms from `η`
    /// ([`WhirBits::verify_private_opening`]). The caller checks that the
    /// section ends after the opening.
    pub fn open<'a, T, M>(
        self,
        stream: &mut Stream<'_>,
        packing: impl FnOnce(F128) -> PrivateClaim<'a, M>,
        transcript: &mut T,
    ) -> Result<(), WhirError>
    where
        T: FieldTranscript<F128>,
        M: FnOnce(&[OpeningElement]) -> Result<OpeningElement, WhirError>,
    {
        let evidence = Evidence::Stream(stream);
        WhirBits::verify_private_opening(self.state, evidence, &self.tags, packing, transcript)
    }
}
