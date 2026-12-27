//! The standalone family check: hosted members with no native member.

use super::{
    sumcheck_error, verify, Batch, Decoded, Endpoint, Evidence, Hosted, Instance, Members, Read,
    Wire,
};
use crate::domain::{StageDomain, Sum};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::stages::hosted::HostSchedule;
use crate::stages::wire::{Part, Plan};
use binary_jolt_transcript::event::Action;
use jolt_field::F128;
use jolt_sumcheck::{BatchPrelude, CompressedSumcheckProof, DegreeSchedule};
use jolt_transcript::{ClaimDomain, ClearDomain, FieldTranscript};

/// A member of a standalone check: the batch reduces its supplied claim,
/// which it absorbed, and `terminal` receives its own decoded outputs.
pub type Member<'m, D> = &'m dyn Hosted<D, <D as ClaimDomain<F128>>::Value, Outputs<D>>;

type Outputs<D> = Vec<<D as ClaimDomain<F128>>::Value>;

/// A batch of hosted members alone. Its input part absorbs each supplied
/// claim, one event per member, before any coefficient and reads nothing;
/// each member's outputs are one read and one `Send` event.
pub struct HostedOnly<'m, D: StageDomain> {
    label: &'static str,
    rounds: &'m DegreeSchedule,
    members: Vec<(Member<'m, D>, F128, usize)>,
}

impl<'m, D: StageDomain> HostedOnly<'m, D> {
    /// Each member with its supplied input claim and its output width. The
    /// stated `rounds` must be the members' exact merged schedule.
    pub fn new(
        label: &'static str,
        rounds: &'m DegreeSchedule,
        members: Vec<(Member<'m, D>, F128, usize)>,
    ) -> Self {
        Self {
            label,
            rounds,
            members,
        }
    }
}

impl HostedOnly<'_, ClearDomain> {
    /// Verifies the clear check from its rounds and its members' output
    /// fields in member order, with the hosted framing.
    pub fn verify<T: FieldTranscript<F128>>(
        &self,
        transcript: &mut T,
        rounds: &CompressedSumcheckProof<F128>,
        fields: Vec<F128>,
    ) -> Read<Vec<Endpoint<F128>>> {
        let mut evidence = Decoded::hosted(self.label, transcript, rounds, fields);
        Ok(verify(Instance::new(self)?, &mut evidence, &mut ClearDomain)?.endpoints)
    }
}

/// The plan of a standalone check under the stated round schedule, over
/// members with these output widths, which the prover's recorder walks.
pub fn standalone_plan(rounds: &DegreeSchedule, outputs: &[usize]) -> Read<Plan> {
    let (inputs, outputs) = parts(outputs.len(), outputs.iter().copied());
    Ok(Plan::new(
        STAGE,
        inputs,
        rounds.degrees().collect(),
        outputs,
        true,
    )?)
}

const STAGE: &str = "hosted.standalone";

fn parts(members: usize, outputs: impl Iterator<Item = usize>) -> (Part, Part) {
    let inputs = Part {
        reads: Vec::new(),
        events: vec![(Action::Absorb, 1); members],
    };
    let reads = outputs.filter(|&width| width != 0).collect::<Vec<_>>();
    let events = reads.iter().map(|&width| (Action::Send, width)).collect();
    (inputs, Part { reads, events })
}

struct Supplied<'m, D: StageDomain> {
    member: Member<'m, D>,
    index: usize,
}

impl<D: StageDomain> Hosted<D, Outputs<D>, Vec<Outputs<D>>> for Supplied<'_, D> {
    fn degrees(&self) -> &[usize] {
        self.member.degrees()
    }

    fn input(&self, claims: &Outputs<D>, _: &mut D) -> Read<D::Value> {
        let claim = claims.get(self.index).ok_or(ProofDecodeError::ProofShape)?;
        Ok(claim.clone())
    }

    fn terminal(
        &self,
        outputs: &Vec<Outputs<D>>,
        point: &[F128],
        domain: &mut D,
    ) -> Read<Option<Sum<D::Value>>> {
        let outputs = outputs
            .get(self.index)
            .ok_or(ProofDecodeError::ProofShape)?;
        self.member.terminal(outputs, point, domain)
    }
}

impl<D: StageDomain> Batch<D> for HostedOnly<'_, D> {
    const STAGE: &'static str = STAGE;
    type Inputs = Outputs<D>;
    type Points = ();
    type Outputs = Vec<Outputs<D>>;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        let degrees = self.members.iter().map(|(member, ..)| member.degrees());
        let merged = HostSchedule::standalone(&degrees.collect::<Vec<_>>())?;
        if !self.rounds.degrees().eq(merged.degrees().iter().copied()) {
            let reason = "the round schedule does not match the members".to_owned();
            return Err(sumcheck_error(self.label, reason).into());
        }
        let prelude = BatchPrelude::try_new_scheduled(Vec::new(), self.rounds.clone());
        prelude.map_err(|source| sumcheck_error(self.label, source.to_string()).into())
    }

    fn parts(&self) -> Read<(Part, Part)> {
        let outputs = self.members.iter().map(|&(_, _, width)| width);
        Ok(parts(self.members.len(), outputs))
    }

    fn hosted(&self) -> Read<Members<'_, Self, D>> {
        let supplied = self.members.iter().enumerate();
        Ok(supplied
            .map(|(index, &(member, ..))| Box::new(Supplied { member, index }) as _)
            .collect())
    }

    fn inputs<E: Evidence<D>>(&self, wire: &mut Wire<'_, D, E>) -> Read<(Outputs<D>, Outputs<D>)> {
        let mut claims = Vec::with_capacity(self.members.len());
        for &(_, claim, _) in &self.members {
            wire.absorb(&[claim])?;
            claims.push(wire.domain().constant(claim));
        }
        Ok((claims, Vec::new()))
    }

    fn points(&self, _: &[F128]) -> Read<()> {
        Ok(())
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        _: &Outputs<D>,
        &(): &(),
    ) -> Read<Vec<Outputs<D>>> {
        let mut outputs = Vec::with_capacity(self.members.len());
        for &(_, _, width) in &self.members {
            if width != 0 {
                let _ = wire.read(width)?;
            }
            outputs.push(wire.decode(width)?);
        }
        Ok(outputs)
    }

    fn native_terminal(
        &self,
        _: &Vec<Outputs<D>>,
        &(): &(),
        _: &mut D,
    ) -> Read<Vec<Sum<D::Value>>> {
        Ok(Vec::new())
    }

    fn mismatch(&self) -> BinaryJoltVerifierError {
        let reason = "the reduced claim disagrees with the native and hosted outputs";
        sumcheck_error(self.label, reason.to_owned()).into()
    }
}
