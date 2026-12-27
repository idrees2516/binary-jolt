//! Field messages and challenges use the caller's transcript implementation.
use crate::{Shape, VerifierError, F128};
use binary_jolt_transcript::event::{Encoding, EventId, Message, Numbered};
use jolt_field::Ring;
use jolt_transcript::{ClaimDomain, ClearDomain};
use std::borrow::Cow;

/// The values the reduction's checks run over: field elements in the clear,
/// or handles that a check may add, scale by public values and multiply.
pub trait Values: ClaimDomain<F128> {
    /// The values of fields the prover sent under the identities `events`, in
    /// order; the transcript observes the fields.
    ///
    /// # Errors
    /// The domain's rejection of the read.
    fn sent<'a, const N: usize>(
        &mut self,
        events: &[EventId<'_>],
        wire: &'a [F128; N],
    ) -> Result<Cow<'a, [Self::Value; N]>, VerifierError>;

    /// The error of `check` when the domain rejects it with `error`.
    fn failed(&mut self, _: Self::Error, check: VerifierError) -> VerifierError {
        check
    }

    /// The check `weight · (affine + x · y) = target`, failing with `check`.
    ///
    /// # Errors
    /// `check` when the domain rejects it.
    fn terminal(
        &mut self,
        affine: Self::Value,
        pair: (Self::Value, Self::Value),
        weight: F128,
        target: Self::Value,
        check: VerifierError,
    ) -> Result<(), VerifierError>;
}

impl Values for ClearDomain {
    fn sent<'a, const N: usize>(
        &mut self,
        _: &[EventId<'_>],
        wire: &'a [F128; N],
    ) -> Result<Cow<'a, [F128; N]>, VerifierError> {
        Ok(Cow::Borrowed(wire))
    }

    fn terminal(
        &mut self,
        affine: F128,
        (x, y): (F128, F128),
        weight: F128,
        target: F128,
        check: VerifierError,
    ) -> Result<(), VerifierError> {
        require(weight * (affine + x * y) == target, check)
    }
}

/// The check `value = 0`, failing with `check`.
pub(crate) fn check_zero<D: Values>(
    domain: &mut D,
    value: D::Value,
    check: VerifierError,
) -> Result<(), VerifierError> {
    let result = domain.check_zero(value);
    result.map_err(|error| domain.failed(error, check))
}

/// `Σ weights_i · values_i` for public weights.
pub(crate) fn combine<'v, D: ClaimDomain<F128>>(
    domain: &D,
    weights: impl IntoIterator<Item = F128>,
    values: impl IntoIterator<Item = &'v D::Value>,
) -> D::Value
where
    D::Value: 'v,
{
    (weights.into_iter().zip(values)).fold(domain.constant(F128::from_raw(0)), |sum, (w, v)| {
        domain.add(&sum, &domain.scale(v, w))
    })
}

/// The polynomial with coefficients `values`, lowest first, at the public `x`.
pub(crate) fn evaluate<D: ClaimDomain<F128>>(domain: &D, values: &[D::Value], x: F128) -> D::Value {
    (values.iter().rev()).fold(domain.constant(F128::from_raw(0)), |acc, value| {
        domain.add(&domain.scale(&acc, x), value)
    })
}

fn sum<D: ClaimDomain<F128>>(domain: &D, values: &[D::Value]) -> D::Value {
    (values.iter()).fold(domain.constant(F128::from_raw(0)), |sum, value| {
        domain.add(&sum, value)
    })
}
/// The transcript operations required by the reduction.
/// `sample` must be uniform and unpredictable given all prior observations,
/// and must depend on all of them. Observations must use injective encodings
/// with domain separation between labels, field elements, and sampling.
/// Callers bind commitments before deriving the instance point. Any Fiat–Shamir
/// proof-of-work grinding is performed by this implementation before challenges.
pub trait Challenger {
    /// Fetch one unframed GKR payload from an enclosing proof stream.
    /// The reduction observes its fields separately with the usual framing.
    ///
    /// # Errors
    /// Rejects a missing payload. Component proofs supply their own field slice.
    fn read_fields(&mut self, _fields: &mut [F128]) -> Result<(), VerifierError> {
        Err(VerifierError::Truncated)
    }
    /// Observe a length-framed domain label.
    fn observe_label(&mut self, label: &[u8]);
    /// Observe a canonically encoded field element.
    fn observe(&mut self, x: F128);
    /// Sample a fresh field element conditioned on the complete transcript.
    fn sample(&mut self) -> F128;
    /// Draw one more challenge from the current state, with no observation,
    /// grinding or schedule event. The reduction calls it only to redraw a
    /// product point that lies in a proper subfield (see [`product_point`]).
    fn redraw(&mut self) -> F128;
}

/// Redraws after a product point in `F_(2^64)`; four subfield draws occur with probability `2^-256`.
pub(crate) const PRODUCT_REDRAWS: usize = 3;

/// The verifier's product point: the first of at most four draws outside every
/// proper subfield, or `None` when all four satisfy `s^(2^64) = s`.
pub(crate) fn product_point(ch: &mut dyn Challenger) -> Option<F128> {
    let mut s = ch.sample();
    for _ in 0..PRODUCT_REDRAWS {
        if !in_proper_subfield(s) {
            return Some(s);
        }
        s = ch.redraw();
    }
    (!in_proper_subfield(s)).then_some(s)
}

/// Every proper subfield of `F_(2^128)` lies in `F_(2^64)`, the fixed field of `s -> s^(2^64)`.
fn in_proper_subfield(s: F128) -> bool {
    (0..64).fold(s, |power, _| power.square()) == s
}
/// Which coefficient is recovered from the current sumcheck claim.
#[derive(Clone, Copy)]
pub(crate) enum RoundForm {
    /// The unfactored polynomial; recover its linear coefficient.
    Plain,
    /// Factor out equality at this incoming coordinate; recover the constant.
    Equality(F128),
}
pub fn require(ok: bool, e: VerifierError) -> Result<(), VerifierError> {
    if ok {
        Ok(())
    } else {
        Err(e)
    }
}
/// The stage label of the reduction's sends: each round is one event, and
/// each other field is one claim event.
pub const SEND_STAGE: &str = "keccak.gkr";

/// The unread component messages, if any, and the identities already used.
pub(crate) type Cursor<'proof> = (Option<&'proof [F128]>, Numbered<'static>);

pub(crate) fn cursor(messages: Option<&[F128]>) -> Cursor<'_> {
    (messages, Numbered::new(SEND_STAGE))
}

pub(crate) struct Transcript<'ch, 'proof, 'd, D> {
    pub(crate) ch: &'ch mut dyn Challenger,
    pub(crate) domain: &'d mut D,
    messages: Option<&'proof [F128]>,
    events: Numbered<'static>,
}
impl<'ch, 'proof, 'd, D: Values> Transcript<'ch, 'proof, 'd, D> {
    pub fn new(
        ch: &'ch mut dyn Challenger,
        domain: &'d mut D,
        (messages, events): Cursor<'proof>,
    ) -> Self {
        Self {
            ch,
            domain,
            messages,
            events,
        }
    }

    pub fn remaining(&self) -> Cursor<'proof> {
        (self.messages, self.events)
    }
    pub fn sample(&mut self) -> F128 {
        self.ch.sample()
    }
    pub fn samples(&mut self, n: usize) -> Vec<F128> {
        (0..n).map(|_| self.sample()).collect()
    }
    pub fn next_scalar(&mut self) -> Result<D::Value, VerifierError> {
        self.with_scalars::<1, _>(|_, _, [field]| Ok(field.clone()))
    }

    /// Component proofs lend their fields. Only the byte stream needs scratch space.
    pub fn with_scalars<const N: usize, R>(
        &mut self,
        consume: impl FnOnce(&mut dyn Challenger, &mut D, &[D::Value; N]) -> Result<R, VerifierError>,
    ) -> Result<R, VerifierError> {
        self.read(false, consume)
    }

    fn read<const N: usize, R>(
        &mut self,
        round: bool,
        consume: impl FnOnce(&mut dyn Challenger, &mut D, &[D::Value; N]) -> Result<R, VerifierError>,
    ) -> Result<R, VerifierError> {
        let mut decoded;
        let fields = if let Some(messages) = self.messages {
            let (values, rest) = messages
                .split_first_chunk::<N>()
                .ok_or(VerifierError::Truncated)?;
            self.messages = Some(rest);
            values
        } else {
            decoded = [F128::default(); N];
            self.ch.read_fields(&mut decoded)?;
            &decoded
        };
        for &field in fields {
            self.ch.observe(field);
        }
        let events = &mut self.events;
        let values = if round {
            let event = events.next(Message::Round, Encoding::Claims, N);
            self.domain.sent(&[event], fields)
        } else {
            let claims: [_; N] =
                std::array::from_fn(|_| events.next(Message::Output, Encoding::Claims, 1));
            self.domain.sent(&claims, fields)
        }?;
        consume(self.ch, self.domain, &values)
    }
    pub fn finish(self) -> Result<(), VerifierError> {
        require(
            self.messages.is_none_or(<[_]>::is_empty),
            VerifierError::Trailing,
        )
    }
    pub fn sumcheck_round(
        &mut self,
        count: usize,
        claim: &D::Value,
        form: RoundForm,
    ) -> Result<(F128, D::Value), VerifierError> {
        let evaluate = |ch: &mut dyn Challenger, domain: &mut D, fields: &[D::Value]| {
            let (value, tail) = match form {
                RoundForm::Equality(r) => {
                    let constant = domain.add(claim, &domain.scale(&sum(domain, fields), r));
                    let x = ch.sample();
                    let value = domain.scale(&evaluate(domain, fields, x), x);
                    return Ok((x, domain.add(&value, &constant)));
                }
                RoundForm::Plain => fields.split_first().ok_or(VerifierError::Shape)?,
            };
            let linear = domain.add(claim, &sum(domain, tail));
            let x = ch.sample();
            let high = domain.add(&domain.scale(&evaluate(domain, tail, x), x), &linear);
            Ok((x, domain.add(&domain.scale(&high, x), value)))
        };
        match count {
            3 => self.read::<2, _>(true, |ch, domain, fields| evaluate(ch, domain, fields)),
            4 => self.read::<3, _>(true, |ch, domain, fields| evaluate(ch, domain, fields)),
            _ => Err(VerifierError::Shape),
        }
    }
}

pub fn sumcheck<D: Values>(
    transcript: &mut Transcript<'_, '_, '_, D>,
    mut claim: D::Value,
    count: usize,
    point: &mut [F128],
) -> Result<D::Value, VerifierError> {
    for coordinate in point {
        (*coordinate, claim) = transcript.sumcheck_round(count, &claim, RoundForm::Plain)?;
    }
    Ok(claim)
}

/// Domain label of the Keccak GKR reduction.
pub const GKR_DOMAIN: &[u8] = b"binary-jolt-keccak-gkr-v1";

pub(crate) fn bind(ch: &mut dyn Challenger, shape: Shape, output: &[F128]) {
    ch.observe_label(GKR_DOMAIN);
    ch.observe(F128::from_raw(shape.n_log() as u128));
    ch.observe(F128::from_raw(shape.depth() as u128));
    for &lane in output {
        ch.observe(lane);
    }
}

/// Deterministic Keccak-f1600 duplex for reduction tests only.
#[cfg(any(test, feature = "test-utils"))]
pub(crate) mod test_challenger {
    use super::{Challenger, F128};
    use crate::primitives::packed::from_limbs;
    use binary_jolt_keccak_f::permute_one;
    use jolt_field::{CanonicalBytes, One, Zero};

    /// Deterministic Keccak duplex for tests and benchmarks, not a production transcript.
    #[derive(Clone, Default)]
    pub struct TestChallenger {
        state: [u64; 25],
        position: usize,
    }

    impl TestChallenger {
        /// Start a deterministic transcript with a label.
        #[must_use]
        pub fn new(label: &[u8]) -> Self {
            let mut ch = Self::default();
            ch.observe_label(label);
            ch
        }

        fn absorb(&mut self, bytes: &[u8]) {
            for &byte in bytes {
                self.state[self.position / 8] ^= u64::from(byte) << (8 * (self.position % 8));
                self.position += 1;
                if self.position == 136 {
                    permute_one(&mut self.state);
                    self.position = 0;
                }
            }
        }

        fn frame(&mut self, tag: u8, bytes: &[u8]) {
            self.absorb(&[tag]);
            self.absorb(&(bytes.len() as u64).to_le_bytes());
            self.absorb(bytes);
            self.state[self.position / 8] ^= 0x1f << (8 * (self.position % 8));
            self.state[16] ^= 0x80 << 56;
            permute_one(&mut self.state);
            self.position = 0;
        }
    }

    impl Challenger for TestChallenger {
        fn observe_label(&mut self, label: &[u8]) {
            self.frame(1, label);
        }

        fn observe(&mut self, x: F128) {
            let mut bytes = [0; F128::NUM_BYTES];
            x.to_bytes_le(&mut bytes);
            self.frame(2, &bytes);
        }

        fn sample(&mut self) -> F128 {
            self.frame(3, &[]);
            from_limbs(self.state[0], self.state[1])
        }

        fn redraw(&mut self) -> F128 {
            self.sample()
        }
    }

    #[test]
    fn duplex_binds_labels_messages_and_sampling() {
        let mut a = TestChallenger::new(b"test");
        let mut b = TestChallenger::new(b"test");
        for _ in 0..4 {
            a.observe(F128::one());
            b.observe(F128::one());
            assert_eq!(a.sample(), b.sample());
        }
        b.observe(F128::zero());
        assert_ne!(a.sample(), b.sample());
        assert_ne!(a.sample(), a.sample());

        let mut a = TestChallenger::new(&[0; 300]);
        let mut b = TestChallenger::new(&[0; 299]);
        b.observe_label(&[0]);
        assert_ne!(a.sample(), b.sample());
        assert_ne!(
            TestChallenger::new(b"a").sample(),
            TestChallenger::new(b"b").sample()
        );
    }
}
