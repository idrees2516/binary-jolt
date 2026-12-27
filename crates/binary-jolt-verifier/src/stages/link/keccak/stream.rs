//! Routed native payloads and the Keccak GKR reduction share one proof cursor.

use super::{failure, BoundaryTargets, RoutedClaims, Routing, SplitTargets};
#[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
use crate::proof::stream::{ProofReads, ReadSection};
use crate::{
    domain::{clear, StageDomain, Sum},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    grinding::{GrindBits, StreamPhases},
    proof::stream::{Source, Stream},
};
use binary_jolt_arith::keccak::KeccakPartition;
use binary_jolt_keccak::{
    output_events, Claims, Error, PermutationStatement, StreamReader, Values, VerifierError,
};
use binary_jolt_transcript::event::EventId;
use jolt_field::F128;
use jolt_transcript::{ClaimDomain, FieldTranscript};
use std::borrow::Cow;
use std::cell::RefCell;

// The challenger stays alive across the BitZ portions of a shared tick. Only the
// active relation borrows the cursor, and a whole round takes a single borrow.
pub(crate) struct NativeReader<'a, 'b, 'wire, S> {
    stream: &'a RefCell<&'b mut Stream<'wire, S>>,
    round_nonce: Option<u32>,
    failure: Option<BinaryJoltVerifierError>,
}

impl<'a, 'b, 'wire, S: Source<'wire>> NativeReader<'a, 'b, 'wire, S> {
    pub(crate) fn new(stream: &'a RefCell<&'b mut Stream<'wire, S>>) -> Self {
        Self {
            stream,
            round_nonce: None,
            failure: None,
        }
    }

    pub(crate) fn finish(self) -> Result<(), BinaryJoltVerifierError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        if self.round_nonce.is_some() {
            let stream = self
                .stream
                .try_borrow()
                .map_err(|_| ProofDecodeError::ProofShape)?;
            return Err(stream.error(ProofDecodeError::ProofShape));
        }
        Ok(())
    }
}

impl<'wire, S: Source<'wire>> StreamReader for NativeReader<'_, '_, 'wire, S> {
    fn fields(&mut self, values: &mut [F128], round: Option<GrindBits>) -> Result<(), Error> {
        if self.round_nonce.is_some() {
            return Err(Error::ExtraNonces);
        }
        let mut stream = self.stream.try_borrow_mut().map_err(|_| Error::Shape)?;
        #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
        let _section = ProofReads::enter(ReadSection::Keccak);
        let (fields, nonce) = stream.round(values.len(), round).map_err(|error| {
            self.failure = Some(error);
            Error::Transcript
        })?;
        self.round_nonce = nonce;
        for (slot, value) in values.iter_mut().zip(fields.lanes()) {
            *slot = F128::from_raw(value);
        }
        Ok(())
    }

    fn nonce(&mut self, bits: GrindBits) -> Result<u64, Error> {
        if let Some(word) = self.round_nonce.take() {
            return Ok(u64::from(word));
        }
        #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
        let _section = ProofReads::enter(ReadSection::Keccak);
        self.stream
            .try_borrow_mut()
            .map_err(|_| Error::Shape)?
            .nonce(Some(bits))
            .map_err(|error| {
                self.failure = Some(error);
                Error::MissingNonce
            })?
            .map(u64::from)
            .ok_or(Error::MissingNonce)
    }

    #[cfg(feature = "test-utils")]
    fn with_trial(
        &self,
        run: &mut dyn FnMut(&mut dyn StreamReader) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut copy = Stream::clone(*self.stream.try_borrow().map_err(|_| Error::Shape)?);
        let cursor = RefCell::new(&mut copy);
        let mut trial = NativeReader::new(&cursor);
        trial.round_nonce = self.round_nonce;
        run(&mut trial)
    }
}

/// The stage domain as the GKR's value domain. It keeps the first stage error,
/// which the GKR's own error type cannot carry.
pub(crate) struct Gkr<'d, D> {
    domain: &'d mut D,
    failure: Option<BinaryJoltVerifierError>,
}

impl<'d, D> Gkr<'d, D> {
    pub(crate) const fn new(domain: &'d mut D) -> Self {
        Self {
            domain,
            failure: None,
        }
    }

    /// The domain's first rejection of a read or check.
    pub(crate) fn failure(self) -> Option<BinaryJoltVerifierError> {
        self.failure
    }

    fn latch(&mut self, error: BinaryJoltVerifierError, check: VerifierError) -> VerifierError {
        self.failure = self.failure.take().or(Some(error));
        check
    }
}

impl<D: StageDomain> ClaimDomain<F128> for Gkr<'_, D> {
    type Value = D::Value;
    type Error = D::Error;

    fn constant(&self, value: F128) -> D::Value {
        self.domain.constant(value)
    }

    fn add(&self, lhs: &D::Value, rhs: &D::Value) -> D::Value {
        self.domain.add(lhs, rhs)
    }

    fn scale(&self, value: &D::Value, scale: F128) -> D::Value {
        self.domain.scale(value, scale)
    }

    fn define_auxiliary(&mut self, value: D::Value) -> Result<D::Value, D::Error> {
        self.domain.define_auxiliary(value)
    }

    fn product(&mut self, x: D::Value, y: D::Value) -> Result<D::Value, D::Error> {
        self.domain.product(x, y)
    }

    fn products_into(
        &mut self,
        first: (D::Value, D::Value),
        rest: Vec<(D::Value, D::Value)>,
        target: D::Value,
    ) -> Result<(), D::Error> {
        self.domain.products_into(first, rest, target)
    }

    fn check_zero(&mut self, value: D::Value) -> Result<(), D::Error> {
        self.domain.check_zero(value)
    }
}

impl<D: StageDomain> Values for Gkr<'_, D> {
    fn sent<'a, const N: usize>(
        &mut self,
        events: &[EventId<'_>],
        wire: &'a [F128; N],
    ) -> Result<Cow<'a, [D::Value; N]>, VerifierError> {
        // A round is one event; each scalar event takes its read before the
        // next opens. The wire-valued domain reads nothing and borrows.
        let values = if events.len() == 1 || D::WIRE_VALUES {
            for event in events {
                self.domain.receive(event);
            }
            self.domain.coefficients(wire)
        } else {
            (events.iter().zip(wire))
                .map(|(event, &field)| {
                    self.domain.receive(event);
                    self.domain.private(field)
                })
                .collect::<Result<_, _>>()
                .map(Cow::Owned)
        };
        match values.map_err(|error| self.latch(error, VerifierError::Truncated))? {
            Cow::Borrowed(values) => values.try_into().map(Cow::Borrowed).ok(),
            Cow::Owned(values) => values.try_into().map(Cow::Owned).ok(),
        }
        .ok_or(VerifierError::Shape)
    }

    fn failed(&mut self, error: D::Error, check: VerifierError) -> VerifierError {
        let error = D::error(error, || failure(Error::Verify(check)));
        self.latch(error, check)
    }

    fn terminal(
        &mut self,
        affine: D::Value,
        (x, y): (D::Value, D::Value),
        weight: F128,
        target: D::Value,
        check: VerifierError,
    ) -> Result<(), VerifierError> {
        let mut sum = Sum::new(affine);
        let added = sum.add_product(&mut *self.domain, x, y);
        added.map_err(|error| self.latch(error, check))?;
        let result = sum
            .scale(&*self.domain, weight)
            .check(&mut *self.domain, &target);
        result.map_err(|error| self.failed(error, check))
    }
}

/// Check the native layers and tail without consuming the following routing split.
pub fn verify_reduction_stream<
    'wire,
    S: Source<'wire>,
    T: FieldTranscript<F128>,
    D: StageDomain,
>(
    transcript: &mut T,
    statement: &PermutationStatement<D::Value>,
    stream: &mut Stream<'wire, S>,
    domain: &mut D,
) -> Result<Claims<D::Value>, BinaryJoltVerifierError> {
    let cursor = RefCell::new(stream);
    let mut reader = NativeReader::new(&cursor);
    let mut values = Gkr::new(domain);
    let result = binary_jolt_keccak::verify_stream(transcript, statement, &mut reader, &mut values);
    // A rejected read can leave its round's nonce unread.
    if let (Err(Error::Verify(_)), Some(stage)) = (&result, values.failure) {
        return Err(stage);
    }
    reader.finish()?;
    result.map_err(failure)
}

pub(crate) struct NativeStatement<V = F128> {
    routing: Routing,
    lanes: Vec<[V; 25]>,
    flags: Vec<[V; 2]>,
    pub(crate) statement: PermutationStatement<V>,
}

impl Routing {
    /// Verify the unsplit GKR after the low instance coordinates have been drawn.
    pub fn verify_stream<'wire, S: Source<'wire>, T: FieldTranscript<F128>, D: StageDomain>(
        self,
        transcript: &mut T,
        phases: &mut StreamPhases,
        stream: &mut Stream<'wire, S>,
        domain: &mut D,
    ) -> Result<RoutedClaims<D::Value>, BinaryJoltVerifierError> {
        let native = self.read_statement(transcript, phases, stream, domain)?;
        let claims = verify_reduction_stream(transcript, &native.statement, stream, domain)?;
        native.finish(domain, &claims, transcript, stream)
    }

    pub(crate) fn read_statement<
        'wire,
        S: Source<'wire>,
        T: FieldTranscript<F128>,
        D: StageDomain,
    >(
        mut self,
        transcript: &mut T,
        phases: &mut StreamPhases,
        stream: &mut Stream<'wire, S>,
        domain: &mut D,
    ) -> Result<NativeStatement<D::Value>, BinaryJoltVerifierError> {
        let partitions = self.partitions.len();
        let mut lanes = vec![[F128::default(); 25]; partitions];
        let mut flags = Vec::with_capacity(partitions);
        let mut lane_values = Vec::with_capacity(partitions);
        let mut flag_values = Vec::with_capacity(partitions);
        for (member, lane) in lanes.iter_mut().enumerate() {
            stream.values_into(lane)?;
            let flag = stream.values::<2>()?;
            let [lane_event, flag_event] = output_events(member);
            domain.receive(&lane_event);
            lane_values.push(domain.private_array(*lane)?);
            domain.receive(&flag_event);
            flag_values.push(domain.private_array(flag)?);
            flags.push(flag);
        }
        let statement = phases.with(stream, transcript, |t, vectors| {
            self.native_statement(&lanes, &flags, (t, vectors))
        })?;
        let statement = if D::WIRE_VALUES {
            clear(statement, "Keccak joint lanes")?
        } else {
            statement.with_values(self.joint_lanes(domain, &lane_values)?)
        };
        Ok(NativeStatement {
            routing: self,
            lanes: lane_values,
            flags: flag_values,
            statement,
        })
    }
}

impl<V: Clone> NativeStatement<V> {
    pub(crate) fn finish<'wire, S: Source<'wire>, T: FieldTranscript<F128>, D>(
        self,
        domain: &mut D,
        claims: &Claims<V>,
        transcript: &mut T,
        stream: &mut Stream<'wire, S>,
    ) -> Result<RoutedClaims<V>, BinaryJoltVerifierError>
    where
        D: StageDomain<Value = V>,
    {
        let partitions = self.routing.partitions.len();
        let short = (self.routing.partitions.iter())
            .any(|partition| partition.geometry.kind == KeccakPartition::Short);
        domain.receive(&SplitTargets::event(partitions, short)?);
        let mut boundary = |domain: &mut D| {
            let [input] = stream.values()?;
            let checkpoints = stream.vector(partitions)?;
            let values = BoundaryTargets {
                input: domain.private(input)?,
                checkpoints: domain.coefficients(&checkpoints)?.into_owned(),
            };
            Ok::<_, BinaryJoltVerifierError>((BoundaryTargets { input, checkpoints }, values))
        };
        let (middle, middle_values) = boundary(domain)?;
        let (inputs, input_values) = boundary(domain)?;
        let flags = short.then(|| stream.values::<2>()).transpose()?;
        let wire = SplitTargets {
            middle,
            inputs,
            input_short_flags: flags,
        };
        let split = SplitTargets {
            middle: middle_values,
            inputs: input_values,
            input_short_flags: flags.map(|flags| domain.private_array(flags)).transpose()?,
        };
        let native = (claims, &self.lanes[..], &self.flags[..]);
        self.routing
            .finish(domain, native, (&wire, &split), transcript)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // keep: (d) Shared ticks must resume at the Keccak terminal after the BitZ children.
    #[test]
    #[expect(
        clippy::unwrap_used,
        reason = "fixed widths and valid grinding difficulty"
    )]
    fn shared_cursor_resumes_after_bitz_children() {
        let bits = GrindBits::new(2).unwrap();
        let mut bytes = 11_u128.to_le_bytes().to_vec();
        bytes.extend_from_slice(&1_u64.to_le_bytes());
        bytes.extend_from_slice(&12_u128.to_le_bytes());
        bytes.extend_from_slice(&13_u128.to_le_bytes());
        bytes.extend_from_slice(&bits.nonce_bound().to_le_bytes());
        let mut stream = Stream::new(&bytes, 72);
        let cursor = RefCell::new(&mut stream);
        let mut reader = NativeReader::new(&cursor);
        let mut fields = [F128::from_raw(0)];
        reader.fields(&mut fields, Some(bits)).unwrap();
        assert_eq!(fields, [F128::from_raw(11)]);
        assert_eq!(reader.nonce(bits).unwrap(), 1);
        assert_eq!(
            cursor.borrow_mut().values::<1>().unwrap(),
            [F128::from_raw(12)]
        );
        #[cfg(feature = "test-utils")]
        reader
            .with_trial(&mut |trial| {
                trial.fields(&mut fields, None)?;
                assert_eq!(fields, [F128::from_raw(13)]);
                Ok(())
            })
            .unwrap();
        reader.fields(&mut fields, None).unwrap();
        assert_eq!(fields, [F128::from_raw(13)]);
        assert!(reader.nonce(bits).is_err());
        assert!(matches!(
            reader.finish(),
            Err(BinaryJoltVerifierError::Wire {
                at: 128,
                error: ProofDecodeError::ProofShape
            })
        ));
    }
}
