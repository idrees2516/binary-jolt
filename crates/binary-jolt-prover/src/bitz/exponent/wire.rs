//! A component proof has a local writer. In an execution, both members of
//! a shared tick borrow the same stream at their scheduled transcript calls.

use binary_jolt_transcript::{event::Sends, schedule::Output};
use binary_jolt_verifier::{
    bitz::exponent::{
        proof::{ExponentSend, ProofWriter},
        BitzError,
    },
    grinding::GrindBits,
};
use jolt_field::F128;
use std::borrow::Cow;

/// The execution wire, absent for a standalone component, and the sink that
/// each field message passes through before the wire takes it.
pub type Stream<'a> = (Option<&'a mut Output>, &'a mut dyn Sends<F128>);

/// The stream a Keccak stage lends to the BitZ member of a tick, or the
/// `standalone` sink when that stage writes no wire.
#[cfg(not(target_os = "zkvm"))]
pub fn lent<'a, 's: 'a>(
    stage: Option<(&'s mut Output, &'s mut dyn Sends<F128>)>,
    standalone: &'a mut dyn Sends<F128>,
) -> Stream<'a> {
    match stage {
        Some((out, sends)) => (Some(out), sends),
        None => (None, standalone),
    }
}

/// Writes each BitZ message once, to the execution stream or the standalone component.
pub struct Messages<'a> {
    writer: &'a mut ProofWriter,
    output: Option<&'a mut Output>,
    sends: &'a mut dyn Sends<F128>,
}

impl<'a> Messages<'a> {
    pub fn new(
        writer: &'a mut ProofWriter,
        output: Option<&'a mut Output>,
        sends: &'a mut dyn Sends<F128>,
    ) -> Self {
        Self {
            writer,
            output,
            sends,
        }
    }

    pub(super) fn borrow(&mut self) -> Messages<'_> {
        Messages::new(self.writer, self.output.as_deref_mut(), self.sends)
    }

    /// Sends a nonempty message and writes the returned fields, which the caller binds.
    pub fn send<'v>(&mut self, message: ExponentSend, values: &'v [F128]) -> Cow<'v, [F128]> {
        if values.is_empty() {
            return Cow::Borrowed(values);
        }
        let event = message.event(values.len());
        let sent = self.sends.send(&event, values);
        match self.output.as_deref_mut() {
            Some(out) => out.fields(event.stage, &sent),
            None => self.writer.values(&sent),
        }
        sent
    }

    pub fn nonce(&mut self, bits: u32, nonce: Option<u64>) -> Result<(), BitzError> {
        let Some(out) = self.output.as_deref_mut() else {
            return self.writer.nonce(bits, nonce);
        };
        match (bits, nonce) {
            (0, None) => Ok(()),
            (bits, Some(word)) if GrindBits::new(bits).is_some_and(|b| word < b.nonce_bound()) => {
                out.append("bitz.grind", "nonce", &word.to_le_bytes());
                Ok(())
            }
            _ => Err(BitzError::Grind),
        }
    }
}

#[cfg(not(target_os = "zkvm"))]
pub(super) use shared::TickRecorder;

#[cfg(not(target_os = "zkvm"))]
mod shared {
    use super::{ExponentSend, Messages, F128};
    use binary_jolt_transcript::sumcheck::{append_scheduled_round, BINARY_ROUND_ENCODING};
    use jolt_poly::UnivariatePoly;
    use jolt_sumcheck::{
        compressed_wire, round_pow_bits, ClearSumcheckRecorder, CompressedSumcheckProof,
        RecordedSumcheck, RoundEncoding, SumcheckError, SumcheckRecorder,
    };
    use jolt_transcript::{FieldTranscript, ProverTranscript, Transcript};

    /// Sends each joint round of layer `layer` before its draw.
    pub(crate) struct TickRecorder<'a> {
        messages: Messages<'a>,
        layer: usize,
        round: usize,
    }

    impl<'a> TickRecorder<'a> {
        pub(in crate::bitz::exponent) fn new(messages: Messages<'a>, layer: usize) -> Self {
            Self {
                messages,
                layer,
                round: 0,
            }
        }
    }

    impl SumcheckRecorder<F128> for TickRecorder<'_> {
        type Proof = CompressedSumcheckProof<F128>;

        fn absorb_input_claims<T: Transcript>(&mut self, claims: &[F128], transcript: &mut T) {
            ClearSumcheckRecorder::new().absorb_input_claims(claims, transcript);
        }

        fn absorb_round<T>(
            &mut self,
            polynomial: &UnivariatePoly<F128>,
            degree: usize,
            transcript: &mut T,
        ) -> Result<F128, SumcheckError<F128>>
        where
            T: FieldTranscript<F128> + ProverTranscript,
        {
            self.absorb_round_with_encoding(polynomial, degree, BINARY_ROUND_ENCODING, transcript)
        }

        fn absorb_round_with_encoding<T>(
            &mut self,
            polynomial: &UnivariatePoly<F128>,
            degree: usize,
            encoding: RoundEncoding,
            transcript: &mut T,
        ) -> Result<F128, SumcheckError<F128>>
        where
            T: FieldTranscript<F128> + ProverTranscript,
        {
            if !matches!(encoding, RoundEncoding::ScheduledWidth) {
                return Err(SumcheckError::UnsupportedRoundEncoding);
            }
            let (layer, round) = (self.layer, self.round);
            let coefficients = compressed_wire(polynomial, degree)?;
            let message = ExponentSend::Round {
                layer,
                round,
                joint: true,
            };
            append_scheduled_round(transcript, &self.messages.send(message, &coefficients));
            let bits = round_pow_bits::<F128, T>(degree)?;
            let rejected = || SumcheckError::ProofOfWorkRejected { round };
            let nonce = FieldTranscript::<F128>::grind_public_nonce(transcript, bits)
                .map_err(|_| rejected())?;
            self.messages.nonce(bits, nonce).map_err(|_| rejected())?;
            self.round += 1;
            Ok(transcript.challenge()?)
        }

        fn finish<T>(
            self,
            outputs: &[F128],
            transcript: &mut T,
        ) -> Result<RecordedSumcheck<F128, Self::Proof>, SumcheckError<F128>>
        where
            T: FieldTranscript<F128> + ProverTranscript,
        {
            ClearSumcheckRecorder::new().finish(outputs, transcript)
        }
    }
}
