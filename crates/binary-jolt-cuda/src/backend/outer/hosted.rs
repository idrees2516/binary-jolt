use binary_jolt_prover::recorder::{Steps, StreamRecorder};
use binary_jolt_prover::stages::hosted::{HostedProver, HostedRecorder};
use binary_jolt_transcript::event::ClearSends;
use binary_jolt_transcript::schedule::Output as WireOutput;
use binary_jolt_transcript::LaneKeccak;
use binary_jolt_verifier::proof::BatchProof;
use binary_jolt_verifier::stages::spartan::lane::{
    verify::expand, Output, SpartanLaneBatchChallenges, SpartanLaneBatchInputClaims,
    SpartanLaneBatchSumchecks, SpartanOuterOutputClaims,
};
use binary_jolt_verifier::stages::wire::Plan;
use jolt_field::F128;
use jolt_sumcheck::{prove_batch, SequentialRounds, SumcheckError};
use jolt_transcript::ProverState;

use super::{DeviceOuterProof, OuterError};
use crate::device::schedule::outer::{FoldedOuter, FoldedOuterRows, NativeRounds};
use crate::device::{PlanError, ProofContext, Shape, TableId, OUTER};

#[derive(Debug)]
pub(super) struct Layout {
    draws: TableId<F128>,
    reply: TableId<F128>,
    rounds: usize,
}

impl Layout {
    pub(super) fn declare(shape: &mut Shape, rounds: usize) -> Result<Self, PlanError> {
        Ok(Self {
            draws: shape.table(rounds + 1, OUTER..=OUTER)?,
            reply: shape.table(4, OUTER..=OUTER)?,
            rounds,
        })
    }

    pub(super) fn fields(&self) -> usize {
        self.rounds + 5
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "one shared batch drives the lane and sparse rounds"
    )]
    pub(super) fn prove(
        &self,
        ctx: &ProofContext,
        producer: &FoldedOuter<'_, FoldedOuterRows<'_>>,
        batch: &SpartanLaneBatchSumchecks<F128>,
        challenges: &SpartanLaneBatchChallenges<F128>,
        plan: &Plan,
        transcript: &mut ProverState<LaneKeccak>,
        members: Vec<Box<dyn HostedProver>>,
        out: &mut WireOutput,
    ) -> Result<DeviceOuterProof, OuterError> {
        let mut native = NativeRounds::new(
            ctx,
            producer,
            ctx.reserve(self.draws, self.rounds + 1)?,
            ctx.reserve(self.reply, 4)?,
        )?;
        let inputs = SpartanLaneBatchInputClaims {
            spartan_outer: Default::default(),
        };
        let points = batch.empty_input_points();
        let mut steps = Steps::new("spartan.outer", plan.events());
        let mut sends = ClearSends;
        let recorder = StreamRecorder::new(out, &mut steps, &mut sends);
        let mut recorder = HostedRecorder::new(recorder, members);
        let (head, coefficients) = batch
            .begin_batch(&inputs, challenges, &mut recorder, transcript)
            .map_err(SumcheckError::backend)?;
        recorder.schedule(&head, transcript)?;
        let proved = prove_batch(
            &head,
            &mut [&mut native],
            &mut SequentialRounds,
            &mut recorder,
            transcript,
        )?;
        let wire = native.outputs()?;
        let [az, bz, cz] = wire;
        let values = SpartanOuterOutputClaims { az, bz, cz };
        let claims = expand(&values);
        let outputs = batch
            .derive_opening_points(&proved.challenges, &points)
            .map_err(SumcheckError::backend)?;
        let expected = batch
            .expected_final_claim(
                &head,
                &proved.challenges,
                &coefficients,
                &points,
                &claims,
                &outputs,
                challenges,
            )
            .map_err(SumcheckError::backend)?;
        if expected != proved.final_claim {
            return Err(OuterError::Relation);
        }
        let (recorded, outcomes) = recorder.finish_hosted(&wire, transcript)?;
        Ok(DeviceOuterProof {
            proof: (
                BatchProof {
                    rounds: recorded.proof,
                    values,
                },
                Output {
                    claims: claims.into(),
                    points: outputs,
                },
            ),
            outcomes,
        })
    }
}
