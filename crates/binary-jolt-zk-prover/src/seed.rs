//! The prover's secret seed and its labelled SHAKE256 streams. Every random
//! value of a ZK proof is the first bytes of SHAKE256 on
//! `Tag(seed) || seed || R || W(role,index,side,object,lane,level,event,slot) || Tag(stream)`,
//! so a proof is a function of its inputs and its seed.

mod session;
#[cfg(test)]
mod tests;

use binary_jolt_verifier::admission::descriptor::DescriptorDigest;
use binary_jolt_verifier::transcript::tag;
use binary_jolt_zk_common::{CutObject, Object, Role, Side, Stream, SEED_LABEL};
use jolt_field::F128;
use shake::digest::{ExtendableOutput, Update, XofReader};
use shake::Shake256;
use std::num::NonZeroU64;
use std::ops::Range;
use thiserror::Error;
use zeroize::Zeroize;

pub use session::{
    Boundary, CommitmentOrdinal, Event, EventOrdinal, Session, TreeLevel, BRIDGE_CELLS,
};

/// The 32 secret bytes behind every random value of one proving invocation.
///
/// The caller supplies the bytes, and they must be fresh and uniform for
/// every proving invocation; a flat invocation covers its whole package.
/// Reusing a seed across invocations reuses every pad and mask. The bytes
/// never go on the wire. The type is not printable, comparable, copyable,
/// cloneable or serializable, and it clears its bytes when dropped.
///
/// ```compile_fail,E0599
/// let seed = binary_jolt_zk_prover::Seed::new([0; 32]);
/// let _copy = seed.clone();
/// ```
///
/// ```compile_fail,E0277
/// let seed = binary_jolt_zk_prover::Seed::new([0; 32]);
/// let _text = format!("{:?}", seed);
/// ```
///
/// ```compile_fail,E0369
/// let seed = binary_jolt_zk_prover::Seed::new([0; 32]);
/// let _same = seed == seed;
/// ```
pub struct Seed([u8; 32]);

impl Seed {
    /// Takes `bytes` by value. An array is a copy, so this does not clear the
    /// caller's own array; the caller clears it.
    pub fn new(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

impl Drop for Seed {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// A secret 32-byte salt of one cut's state hash, shared by its two sides.
/// Like [`Seed`], it is not printable or cloneable and clears itself on drop.
pub struct StateSalt([u8; 32]);

impl StateSalt {
    pub fn bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl Drop for StateSalt {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// A request for a stream tuple that the formats spec does not define, for
/// one already allocated, or for a vector that cannot be allocated.
#[derive(Debug, Error, PartialEq, Eq)]
pub enum StreamError {
    #[error("a boundary session comes from `Streams::boundary`")]
    BoundaryRole,
    #[error("a static key takes no proof randomness")]
    StaticKey,
    #[error("a {role:?} session has no index {index}")]
    Index { role: Role, index: u64 },
    #[error("a {0:?} session has no stage sends or residual cells")]
    NotExecution(Role),
    #[error("event {event} does not follow event {previous} of this session")]
    EventOrder { event: u64, previous: u64 },
    #[error("only a cut equality session draws sends for a side and object")]
    EqualityOnly,
    #[error("a cut equality session draws each send for a side and object")]
    EqualityNeedsObject,
    #[error("a standalone tree cannot commit {0:?}")]
    StandaloneObject(Object),
    #[error("a {role:?} session does not commit a standalone {object:?} tree")]
    StandaloneRole { role: Role, object: Object },
    #[error("only a trace or certificate tree has bridge cells")]
    NotPackingSource,
    #[error("bridge cells belong to level zero, not level {0}")]
    BridgeLevel(u64),
    #[error("the range {start}..{end} is reversed")]
    Range { start: u64, end: u64 },
    #[error("{len} elements cannot be allocated")]
    Allocation { len: u64 },
}

/// The selector words `W(role,index,side,object,lane,level,event,slot)` of one
/// stream element.
#[derive(Clone, Copy, Default)]
struct Words {
    role: u64,
    index: u64,
    side: u64,
    object: u64,
    lane: u64,
    level: u64,
    event: u64,
    slot: u64,
}

impl Words {
    fn session(role: Role, index: u64) -> Self {
        Self {
            role: role.code(),
            index,
            ..Self::default()
        }
    }

    fn encode(&self) -> [u8; 64] {
        let words = [
            self.role,
            self.index,
            self.side,
            self.object,
            self.lane,
            self.level,
            self.event,
            self.slot,
        ];
        let mut bytes = [0; 64];
        for (chunk, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *chunk = word.to_le_bytes();
        }
        bytes
    }
}

/// The seed and registration digest of one proving invocation, which every
/// stream binds. It takes the seed by value, so one invocation owns it.
pub struct Streams {
    seed: Seed,
    registration: DescriptorDigest,
    seed_tag: Vec<u8>,
    /// `Tag(stream)`, indexed by `Stream` in the order of `Stream::ALL`.
    stream_tags: [Vec<u8>; Stream::ALL.len()],
}

impl Streams {
    pub fn new(seed: Seed, registration: DescriptorDigest) -> Self {
        Self {
            seed,
            registration,
            seed_tag: tag(SEED_LABEL),
            stream_tags: Stream::ALL.map(|stream| tag(stream.suffix())),
        }
    }

    /// A session other than a boundary session. Single, First, last-node and
    /// advice sessions take index zero; Middle and Last take their chunk
    /// index, and cut commitment and cut equality sessions their cut index,
    /// both positive. A static key takes no randomness.
    pub fn session(&self, role: Role, index: u64) -> Result<Session<'_>, StreamError> {
        let positive = match role {
            Role::Boundary => return Err(StreamError::BoundaryRole),
            Role::StaticKey => return Err(StreamError::StaticKey),
            Role::Single | Role::First | Role::LastNode | Role::AdviceCommit => false,
            Role::Middle | Role::Last | Role::CutCommit | Role::CutEquality => true,
        };
        if positive != (index > 0) {
            return Err(StreamError::Index { role, index });
        }
        Ok(Session::new(self, role, Words::session(role, index)))
    }

    /// The commitment session of one boundary object of cut `cut`, with its
    /// one root.
    pub fn boundary(&self, cut: NonZeroU64, side: Side, object: CutObject) -> Boundary<'_> {
        let words = Words {
            side: side.code(),
            object: object.object().code(),
            ..Words::session(Role::Boundary, cut.get())
        };
        Boundary::new(self, words)
    }

    /// The salt of the state hash of cut `cut`.
    pub fn state_salt(&self, cut: NonZeroU64) -> StateSalt {
        let words = Words {
            object: Object::State.code(),
            ..Words::session(Role::Boundary, cut.get())
        };
        let mut salt = StateSalt([0; 32]);
        self.fill(Stream::StateSalt, &words, &mut salt.0);
        salt
    }

    /// Writes the first `out.len()` bytes of the stream element `words`.
    fn fill(&self, stream: Stream, words: &Words, out: &mut [u8]) {
        let mut shake = Shake256::default();
        shake.update(&self.seed_tag);
        shake.update(&self.seed.0);
        shake.update(&self.registration.0);
        shake.update(&words.encode());
        shake.update(&self.stream_tags[stream as usize]);
        shake.finalize_xof().read(out);
    }

    fn field(&self, stream: Stream, words: Words) -> F128 {
        let mut bytes = [0; 16];
        self.fill(stream, &words, &mut bytes);
        F128::from_raw(u128::from_le_bytes(bytes))
    }

    fn fields(
        &self,
        stream: Stream,
        words: Words,
        slots: Range<u64>,
    ) -> Result<Vec<F128>, StreamError> {
        let mut fields = allocate(&slots)?;
        fields.extend(slots.map(|slot| self.field(stream, Words { slot, ..words })));
        Ok(fields)
    }

    /// A pad of `width` bits, low bits first, with the unused high bits of
    /// the last byte cleared.
    fn bits(&self, stream: Stream, words: Words, width: u32) -> Result<Vec<u8>, StreamError> {
        let len = width.div_ceil(8);
        let mut bytes = allocate(&(0..u64::from(len)))?;
        bytes.resize(len as usize, 0);
        self.fill(stream, &words, &mut bytes);
        if let (Some(last), partial @ 1..) = (bytes.last_mut(), width % 8) {
            *last &= (1 << partial) - 1;
        }
        Ok(bytes)
    }
}

/// An empty vector with room for one element per slot of `slots`.
fn allocate<T>(slots: &Range<u64>) -> Result<Vec<T>, StreamError> {
    let len = slots
        .end
        .checked_sub(slots.start)
        .ok_or(StreamError::Range {
            start: slots.start,
            end: slots.end,
        })?;
    let mut out = Vec::new();
    usize::try_from(len)
        .ok()
        .and_then(|len| out.try_reserve_exact(len).ok())
        .ok_or(StreamError::Allocation { len })?;
    Ok(out)
}
