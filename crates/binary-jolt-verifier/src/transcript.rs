//! Binary protocol sessions and their exact positional preambles.

mod session;
pub(crate) mod tag;
#[cfg(feature = "prover")]
pub use session::PreparedTranscript;
#[cfg(any(test, feature = "shape-replay"))]
pub use session::ShapeReplayTranscript;
pub use session::{
    absorb, BinaryJoltTranscript, BinaryJoltVerifierTranscript, Digest256, Fields128, Identity,
    Integers128, PaddedBytes, Payload, PayloadBuffer, PayloadError, ProgramMode, ProtocolTag,
    Session, SessionTranscript, Word,
};
pub use tag::{absorb_new, absorb_send, absorb_tag, tag};

use crate::{
    admission::descriptor::{DescriptorDigest, ENVELOPE_VERSION},
    commitment::{BitsCommitmentScheme, Face},
    continuation::Continuation,
    hash_suite::HashSuite,
    statement::CheckedInputs,
    whir::params::ParameterSet,
};
use binary_jolt_arith::{
    family::capacity::{Declared, RecordEntries},
    Configuration, LOG_SHEET_COLUMNS,
};
use common::jolt_device::{JoltDevice, MemoryLayout};
use jolt_field::F128;
use jolt_transcript::{FieldTranscript, VerificationError};

/// A masked transport can bind its hidden claim here. In clear mode the
/// preceding messages already determine the claim, so the duplex stays put.
pub fn bind_derived_clear_hook<T: jolt_transcript::Transcript, F>(_transcript: &mut T, _claim: &F) {
}

impl PayloadBuffer {
    /// Append the complete checked declaration list, including context-only
    /// integer counts, or reservations without them (`V` of `specs/zk-formats.md`).
    /// The length word is present even for a family-free key.
    pub fn push_records<E: Declared>(
        &mut self,
        records: &RecordEntries<E>,
    ) -> Result<(), PayloadError> {
        for word in records.statement_words() {
            self.push(&Word::new(word, u64::MAX)?);
        }
        Ok(())
    }

    /// `S` of `specs/zk-formats.md`: the dimensions `log_T, log_K_bytecode, log_K_ram,
    /// lowest_address, entry_pc`, the layout words, the public inputs and outputs, the
    /// panic bit and the program or key digest.
    pub fn push_statement(
        &mut self,
        dimensions: [u64; 5],
        device: &JoltDevice,
        program: &[u8; 32],
    ) -> Result<(), PayloadError> {
        let m = &device.memory_layout;
        for value in dimensions.into_iter().chain(memory_layout_words(m)) {
            self.push(&Word::new(value, u64::MAX)?);
        }
        self.push(&PaddedBytes::new(&device.inputs, m.max_input_size)?);
        self.push(&PaddedBytes::new(&device.outputs, m.max_output_size)?);
        self.push(&Word::new(u64::from(device.panic), 1)?);
        self.push(&Digest256(*program));
        Ok(())
    }
}

/// Creates a native state from one checked preamble instance. The selected trace
/// parameter set is validated before any effect; identity/session/preamble occur once.
pub fn preamble<S: BitsCommitmentScheme, T: SessionTranscript>(
    checked: &CheckedInputs<'_, S>,
    parameter_set: u8,
) -> Result<T, PayloadError> {
    if checked.preprocessing().descriptor_digest() != checked.families().registration_digest() {
        return Err(PayloadError::FamilyProtocol);
    }
    let parameters = ParameterSet::trace(parameter_set)
        .map_err(|_| PayloadError::ParameterSet(parameter_set))?;
    let program = checked.preprocessing().program();
    let identity = Identity::new(
        checked.layout().configuration(),
        program.mode(),
        parameters.id(),
    )
    .with_hash_suite(checked.preprocessing().hash_suite());
    #[cfg(any(test, feature = "shape-replay"))]
    if checked.families().reservations().is_some() {
        let empty = PayloadBuffer::new();
        return Ok(T::from_session(&Session::new(identity, false, empty)));
    }
    let instance = statement_instance(checked)?;
    Ok(T::from_session(&Session::new(identity, false, instance)))
}

/// Canonical statement digest over the verifier-owned `commit` instance.
pub fn statement_digest<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Result<[u8; 32], PayloadError> {
    let instance = statement_instance(checked)?;
    Ok(checked
        .preprocessing()
        .hash_suite()
        .digest(&instance.into_bytes()))
}

/// The `commit` instance in transcript inventory order: the statement, the
/// program or key digest, `final_pc`, the continuation block when present,
/// then the registration digest for registered configurations without M or Xbigint,
/// and the sparse record declarations. Shape replay ignores the instance; only a
/// shape header that reserves counted records, and so has no live counts, skips
/// building it in [`preamble`]. The zero-knowledge entry builds its own.
pub(crate) fn statement_instance<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Result<PayloadBuffer, PayloadError> {
    let mut instance = PayloadBuffer::new();
    let dimensions = [
        checked.log_T() as u64,
        checked.log_K_bytecode() as u64,
        checked.log_K_ram() as u64,
        checked.layout().lowest_address(),
        checked.entry_pc(),
    ];
    let device = &checked.statement().device;
    let program = checked.preprocessing().program().binding_digest();
    instance.push_statement(dimensions, device, program)?;
    instance.push(&Word::new(checked.final_pc(), u64::MAX)?);
    if let Some(block) = checked.continuation() {
        continuation_payload(&mut instance, block)?;
    }
    let configuration = checked.layout().configuration();
    if !configuration.m() && !configuration.xbigint() {
        if let Some(digest) = checked.families().registration_digest() {
            instance.push(&Digest256(digest.0));
        }
    }
    instance.push_records(
        checked
            .records()
            .map_err(|_| PayloadError::FamilyProtocol)?,
    )?;
    Ok(instance)
}

/// Initializes staged static commitment with registration binding before scheme messages.
/// A zero-knowledge key (`zk` is its admitted trace set and key convention) takes the
/// `static-key` purpose of the ZK session registry and binds the convention.
pub(crate) fn static_descriptor_session(
    registration: DescriptorDigest,
    suite: HashSuite,
    configuration: Configuration,
    zk: Option<(u8, u8)>,
    metadata: [u64; 8],
    digest: [u8; 32],
) -> Result<Session, PayloadError> {
    let identity = Identity::new(
        configuration,
        ProgramMode::Committed,
        zk.map_or(1, |(set, _)| set),
    )
    .with_hash_suite(suite);
    let mut instance = PayloadBuffer::new();
    instance.push(&Word::new(u64::from(ENVELOPE_VERSION), u64::from(u8::MAX))?);
    instance.push(&Digest256(registration.0));
    if let Some((_, convention)) = zk {
        instance.push(&Word::new(u64::from(convention), u64::from(u8::MAX))?);
    }
    for word in metadata {
        instance.push(&Word::new(word, u64::MAX)?);
    }
    instance.push(&Digest256(digest));
    Ok(match zk {
        Some(_) => Session::zk_static_key(identity, instance),
        None => Session::new(identity, true, instance),
    })
}

/// Opens the static-column phase after the scheduled column values. The face is
/// already determined by the enclosing checked batch; no role or count is absorbed.
pub fn static_columns<T: FieldTranscript<F128>>(
    transcript: &mut T,
    _face: Face,
) -> Result<Vec<F128>, VerificationError> {
    transcript.challenge_vector(LOG_SHEET_COLUMNS)
}

#[cfg(test)]
#[path = "transcript/session_tests.rs"]
mod tests;

#[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
pub use crate::test_utils::dump::mutation::{with_recorded_change, with_recorded_statement};
#[cfg(feature = "test-utils")]
pub use session::{
    recorded_fixture, with_keccak_middle_trial, with_recorded_absorb_override,
    with_recorded_init_observer, RecordedTranscript,
};
#[cfg(all(test, not(feature = "test-utils")))]
pub(crate) use session::{recorded_fixture, RecordedTranscript};

fn continuation_payload(
    instance: &mut PayloadBuffer,
    block: &Continuation,
) -> Result<(), PayloadError> {
    instance.push(&ProtocolTag::Continuation);
    instance.push(&Word::new(u64::from(block.role().wire_code()), 3)?);
    instance.push(&Word::new(u64::from(block.index()), u64::from(u32::MAX))?);
    if let (Some(t), Some(pc)) = (block.t_c(), block.pc_out()) {
        instance.push(&Word::new(t, u64::MAX)?);
        instance.push(&Word::new(pc, u64::MAX)?);
    }
    for registers in block.r_in().into_iter().chain(block.r_out()) {
        for &word in registers {
            instance.push(&Word::new(word, u64::MAX)?);
        }
    }
    // Each root is followed by its samples at a Johnson level 0. The typed
    // payload keeps the parse unique with `n` last.
    for snapshot in block.snapshot_in().into_iter().chain(block.snapshot_out()) {
        instance.push(&Digest256(snapshot.root()));
        absorbed_root!(&snapshot.root());
        if let Some(samples) = &snapshot.samples() {
            instance.push(&Fields128::new(samples, 2)?);
        }
    }
    for snapshot in block.snapshot_in().into_iter().chain(block.snapshot_out()) {
        instance.push(&Word::new(u64::from(snapshot.n()), 31)?);
    }
    Ok(())
}

/// The 18 [`MemoryLayout`] fields in the order every statement preamble absorbs them.
pub(crate) fn memory_layout_words(layout: &MemoryLayout) -> [u64; 18] {
    [
        layout.program_size,
        layout.max_trusted_advice_size,
        layout.trusted_advice_start,
        layout.trusted_advice_end,
        layout.max_untrusted_advice_size,
        layout.untrusted_advice_start,
        layout.untrusted_advice_end,
        layout.max_input_size,
        layout.max_output_size,
        layout.input_start,
        layout.input_end,
        layout.output_start,
        layout.output_end,
        layout.stack_size,
        layout.stack_end,
        layout.heap_size,
        layout.heap_end,
        layout.io_end,
    ]
}
