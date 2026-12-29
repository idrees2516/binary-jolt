//! Advice backend dispatch and ownership of the resident genesis oracle.

use jolt_field::F128;
use std::error::Error as StdError;
use std::sync::Arc;

use binary_jolt_arith::ROW_WORDS;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::prover::backend::{AdviceCommitmentState, AdviceReductionRequest};
use binary_jolt_verifier::advice::{reduction::AdviceReductionProof, AdviceRegion};
use binary_jolt_verifier::commitment::BitsOpening;
use binary_jolt_verifier::stages::reduce::cycles::columns::ColumnsClaim;
use binary_jolt_verifier::transcript::PreparedTranscript;
use binary_jolt_verifier::whir::wire::{WhirCommitment, WhirOpeningProof};

use crate::backend::{CudaSession, WireOutput};
use crate::device::advice::AdviceDeviceError;
use crate::device::whir::snapshot::FoldedContinuationOracle;

#[cfg(all(test, feature = "cuda"))]
mod tests;

fn device(error: impl StdError + Send + Sync + 'static) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(Box::new(error))
}

struct ResidentAdvice {
    region: AdviceRegion,
    generation: u64,
    oracle: FoldedContinuationOracle,
}

impl ResidentAdvice {
    fn matches(&self, session: &CudaSession<'_>, expected_generation: Option<u64>) -> bool {
        expected_generation.is_none_or(|expected| expected == self.generation)
            && session
                .snapshots
                .is_advice_generation_active(self.generation)
            && session.context.same_context(&self.oracle.rows().ctx)
    }
}

impl CudaSession<'_> {
    pub(in crate::backend) fn commit_session_advice<T: PreparedTranscript>(
        &self,
        region: AdviceRegion,
        rows: &Arc<[[u64; ROW_WORDS]]>,
        transcript: &mut T,
    ) -> Result<(WhirCommitment, AdviceCommitmentState), BinaryJoltProverError> {
        let Some(layout) = self.shape.advice_layout() else {
            return Err(self.fail_device_stage("advice.commit"));
        };
        let (commitment, oracle) = layout
            .commit(&self.context, region, rows, transcript)
            .map_err(device)?;
        let generation = self.snapshots.allocate_advice_generation();
        let advice = ResidentAdvice {
            region,
            generation,
            oracle,
        };
        Ok((commitment, AdviceCommitmentState::Device(Box::new(advice))))
    }

    pub(in crate::backend) fn reduce_session_advice<T: PreparedTranscript>(
        &self,
        state: &AdviceCommitmentState,
        expected_generation: Option<u64>,
        request: AdviceReductionRequest<'_>,
        transcript: &mut T,
    ) -> Result<(AdviceReductionProof, ColumnsClaim), BinaryJoltProverError> {
        let AdviceCommitmentState::Device(state) = state else {
            return Err(self.fail_device_stage("advice.reduce"));
        };
        let advice = state
            .downcast_ref::<ResidentAdvice>()
            .filter(|advice| {
                advice.region == request.region && advice.matches(self, expected_generation)
            })
            .ok_or_else(|| device(AdviceDeviceError::Binding))?;
        let layout = self
            .shape
            .advice_layout()
            .ok_or_else(|| device(AdviceDeviceError::Binding))?;
        layout
            .reduce(&self.context, &advice.oracle, request, transcript, None)
            .map_err(device)
    }

    pub(in crate::backend) fn reduce_session_advice_stream<T: PreparedTranscript>(
        &self,
        state: &AdviceCommitmentState,
        expected_generation: Option<u64>,
        request: AdviceReductionRequest<'_>,
        transcript: &mut T,
        wire: &mut WireOutput,
    ) -> Result<(F128, ColumnsClaim), BinaryJoltProverError> {
        let AdviceCommitmentState::Device(state) = state else {
            return Err(self.fail_device_stage("advice.reduce"));
        };
        let advice = state
            .downcast_ref::<ResidentAdvice>()
            .filter(|advice| {
                advice.region == request.region && advice.matches(self, expected_generation)
            })
            .ok_or_else(|| device(AdviceDeviceError::Binding))?;
        let layout = self
            .shape
            .advice_layout()
            .ok_or_else(|| device(AdviceDeviceError::Binding))?;
        layout
            .reduce(
                &self.context,
                &advice.oracle,
                request,
                transcript,
                Some(wire),
            )
            .map(|(proof, claim)| (proof.evaluation, claim))
            .map_err(device)
    }

    pub(in crate::backend) fn open_session_advice<T: PreparedTranscript>(
        &self,
        state: AdviceCommitmentState,
        expected_generation: Option<u64>,
        opening: &BitsOpening<'_>,
        transcript: &mut T,
    ) -> Result<WhirOpeningProof, BinaryJoltProverError> {
        let AdviceCommitmentState::Device(state) = state else {
            return Err(self.fail_device_stage("advice.open"));
        };
        let advice = state
            .downcast::<ResidentAdvice>()
            .map_err(|_| device(AdviceDeviceError::Binding))?;
        if !advice.matches(self, expected_generation) {
            return Err(device(AdviceDeviceError::Binding));
        }
        advice.oracle.open(opening, transcript).map_err(device)
    }

    pub(in crate::backend) fn open_session_advice_stream<T: PreparedTranscript>(
        &self,
        state: AdviceCommitmentState,
        expected_generation: Option<u64>,
        opening: &BitsOpening<'_>,
        transcript: &mut T,
        wire: &mut WireOutput,
    ) -> Result<(), BinaryJoltProverError> {
        let AdviceCommitmentState::Device(state) = state else {
            return Err(self.fail_device_stage("advice.open"));
        };
        let advice = state
            .downcast::<ResidentAdvice>()
            .map_err(|_| device(AdviceDeviceError::Binding))?;
        if !advice.matches(self, expected_generation) {
            return Err(device(AdviceDeviceError::Binding));
        }
        advice
            .oracle
            .open_stream(opening, transcript, wire)
            .map_err(device)
    }
}
