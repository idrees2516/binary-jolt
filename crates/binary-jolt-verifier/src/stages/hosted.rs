//! Family members hosted by a native batch, as specified in
//! `docs/book/src/05-layout.md`.
//!
//! The native window stays intact at the tail of the enlarged host window and
//! every hosted member takes a tail window of its own. Each round's degree is
//! the largest active degree, with degree one for an idle coordinate's
//! zero-extension factor. Input claims, batching coefficients and output claims
//! follow the native ones in member order.
//!
//! A member may defer its final claim to a continuation after the batch, as the
//! family member of `reduce.cycles` does under growth (`docs/book/src/05-layout.md`). The batch
//! equation then fixes the member's weighted share of the reduced value, the
//! residual, which the caller must discharge.

use crate::sumcheck::degree_schedule;
use jolt_field::F128;
use jolt_sumcheck::{DegreeSchedule, SumcheckError};
use jolt_verifier::VerifierError;

pub mod gf;

mod prefix;
pub use prefix::PrefixExit;

/// Where a hosted member finds its own output fields: at its index in a host
/// batch's member-ordered fields, or, in a standalone check, all of them.
pub trait Fields<V> {
    fn fields(&self, member: usize) -> Option<&[V]>;
}

impl<V> Fields<V> for Vec<V> {
    fn fields(&self, _: usize) -> Option<&[V]> {
        Some(self)
    }
}

/// Native degrees paired with the size of the Boolean round domain.
pub fn boolean_rounds(schedule: &DegreeSchedule) -> Vec<(usize, usize)> {
    schedule.degrees().map(|degree| (degree, 2)).collect()
}

/// The enlarged round schedule of a native batch and its hosted members.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostSchedule {
    native_rounds: usize,
    member_rounds: Vec<usize>,
    widths: Vec<usize>,
    domains: Vec<usize>,
    degrees: DegreeSchedule,
}

impl HostSchedule {
    /// Merges the native batch's per-round degrees and domain sizes with the members.
    /// A member needs a positive degree in each of its rounds. A member over zero
    /// variables has no rounds: it is a scalar identity checked at the batch's
    /// endpoint with the zero-extension scale of every round (a family core of
    /// exponent zero).
    pub fn new(native: &[(usize, usize)], members: &[&[usize]]) -> Result<Self, VerifierError> {
        if !members.is_empty() && native.iter().any(|&(_, domain)| domain != 2) {
            return Err(Self::error(
                "hosted members require Boolean native rounds".to_owned(),
            ));
        }
        let widths = Self::native_widths(
            native.iter().map(|&(degree, _)| degree),
            members.iter().copied(),
        )?;
        Self::from_widths(native, members, widths)
    }

    /// The schedule of a standalone batch of family members with no native
    /// member. Each round's degree is
    /// the largest active member degree, one where every member is idle. It has
    /// no rounds when every member is over zero variables.
    pub fn standalone(members: &[&[usize]]) -> Result<Self, VerifierError> {
        let mut widths = Vec::new();
        Self::merge_widths(&mut widths, members.iter().copied())?;
        Self::from_widths(&[], members, widths)
    }

    /// The round widths of a native batch with per-round degrees `native` and
    /// the hosted `members`.
    pub(crate) fn native_widths<'a>(
        native: impl IntoIterator<Item = usize>,
        members: impl IntoIterator<Item = &'a [usize]>,
    ) -> Result<Vec<usize>, VerifierError> {
        let mut widths = native.into_iter().collect::<Vec<_>>();
        if widths.is_empty() || widths.contains(&0) {
            return Err(Self::error("the native batch has no rounds".to_owned()));
        }
        Self::merge_widths(&mut widths, members)?;
        Ok(widths)
    }

    pub(crate) fn merge_widths<'a>(
        widths: &mut Vec<usize>,
        members: impl IntoIterator<Item = &'a [usize]>,
    ) -> Result<(), VerifierError> {
        // Merge from the High end, where every member's window ends.
        widths.reverse();
        for (member, degrees) in members.into_iter().enumerate() {
            if degrees.contains(&0) {
                return Err(Self::error(format!(
                    "member {member} has a round of degree 0"
                )));
            }
            widths.resize(widths.len().max(degrees.len()), 1);
            for (width, &degree) in widths.iter_mut().zip(degrees.iter().rev()) {
                *width = (*width).max(degree);
            }
        }
        if widths.contains(&usize::MAX) {
            return Err(Self::error(
                SumcheckError::<F128>::DegreeOverflow { degree: usize::MAX }.to_string(),
            ));
        }
        widths.reverse();
        Ok(())
    }

    fn error(reason: String) -> VerifierError {
        VerifierError::StageClaimSumcheckFailed {
            stage: "hosted-schedule".to_owned(),
            reason,
        }
    }

    fn from_widths(
        native: &[(usize, usize)],
        members: &[&[usize]],
        widths: Vec<usize>,
    ) -> Result<Self, VerifierError> {
        let degrees = degree_schedule(&widths).map_err(|source| Self::error(source.to_string()))?;
        let domains = std::iter::repeat_n(2, widths.len() - native.len())
            .chain(native.iter().map(|&(_, domain)| domain))
            .collect();
        Ok(Self {
            native_rounds: native.len(),
            member_rounds: members.iter().map(|degrees| degrees.len()).collect(),
            widths,
            domains,
            degrees,
        })
    }

    /// The degree bound of every round of the enlarged window.
    pub fn degrees(&self) -> &[usize] {
        &self.widths
    }

    /// The size of each round domain, including the Boolean head rounds.
    pub fn domains(&self) -> &[usize] {
        &self.domains
    }

    pub fn rounds(&self) -> usize {
        self.degrees.num_rounds()
    }

    /// Where the native window starts; the earlier rounds are native idle rounds.
    pub fn native_offset(&self) -> usize {
        self.rounds() - self.native_rounds
    }

    pub fn member_offsets(&self) -> impl Iterator<Item = usize> + '_ {
        self.member_rounds
            .iter()
            .map(|&rounds| self.rounds() - rounds)
    }

    /// The merged schedule of ordinary rounds: a hosted batch never claims
    /// common-eq compression.
    pub fn into_schedule(self) -> DegreeSchedule {
        self.degrees
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "tests assert successful setup")]

    use super::*;

    // keep: (d) round widths match the reference schedule for two staggered members
    #[test]
    fn merged_degrees_match_the_reference_model() {
        let schedule = HostSchedule::new(&[(3, 2); 6], &[&[5; 2], &[2; 8]]).unwrap();
        // From `merged_degrees` in scripts/binary_jolt_one_claim.py.
        assert_eq!(schedule.degrees(), [2, 2, 3, 3, 3, 3, 5, 5]);
    }

    // keep: (d) native and hosted round degrees align at the tail
    #[test]
    fn per_round_member_degrees_keep_tail_windows() {
        // The member covers rounds 0..5 and the native batch rounds 2..5.
        let schedule = HostSchedule::new(&[(3, 2); 3], &[&[2, 5, 1, 1, 4]]).unwrap();
        assert_eq!(schedule.degrees(), [2, 5, 3, 3, 4]);
        assert_eq!(schedule.native_offset(), 2);
        assert_eq!(schedule.member_offsets().collect::<Vec<_>>(), [0]);
    }
}
