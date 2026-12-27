//! Scoped handles over the seed streams. A session numbers the roots it
//! creates and admits each event once. A tree level fixes every selector
//! word except the lane and the slot, which its methods take; an event fixes
//! every word except the slot.

use super::{allocate, StreamError, Streams, Words};
use binary_jolt_verifier::whir::merkle::TreeTag;
use binary_jolt_zk_common::{CutObject, Object, Role, Side, Stream};
use binary_jolt_zk_verifier::tree_tag;
use jolt_field::{Ring, F128};
use std::num::NonZeroU32;
use std::ops::Range;

/// The random packing cells `t_1..t_127, r_b` and the derived `b_b = r_b²`.
pub const BRIDGE_CELLS: usize = 129;

/// The expanded event number of a send: its position on the session's merged
/// stage tape, counting skips and local boundary events.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct EventOrdinal(u64);

impl EventOrdinal {
    pub const fn new(event: u64) -> Self {
        Self(event)
    }
}

/// The number of a new root within the session that creates it. Only
/// [`Session`] and [`Boundary`] hand these out, one per new root.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CommitmentOrdinal(u64);

impl CommitmentOrdinal {
    pub const fn get(self) -> u64 {
        self.0
    }
}

/// One session of the proof other than a boundary commitment: its role and
/// its chunk or cut index.
pub struct Session<'a> {
    streams: &'a Streams,
    role: Role,
    words: Words,
    roots: u64,
    last_event: Option<u64>,
}

impl<'a> Session<'a> {
    pub(super) fn new(streams: &'a Streams, role: Role, words: Words) -> Self {
        Self {
            streams,
            role,
            words,
            roots: 0,
            last_event: None,
        }
    }

    /// The public nonce that starts this session's instance.
    pub fn proof_nonce(&self) -> [u8; 16] {
        nonce(self.streams, &self.words)
    }

    /// The residual mask cells `cells` of an execution session, in S2's local order.
    pub fn binary_mask(&self, cells: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.residual(Stream::BinaryMask, cells)
    }

    pub fn cover_a(&self, cells: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.residual(Stream::CoverA, cells)
    }

    pub fn cover_b(&self, cells: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.residual(Stream::CoverB, cells)
    }

    pub fn target_pad(&self, cells: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.residual(Stream::TargetPad, cells)
    }

    /// The send at `event` of an execution session. Events must arrive in
    /// increasing order, so no two sends of a session share a tuple.
    pub fn event(&mut self, event: EventOrdinal) -> Result<Event<'a>, StreamError> {
        match self.role {
            Role::CutEquality => return Err(StreamError::EqualityNeedsObject),
            role if !is_execution(role) => return Err(StreamError::NotExecution(role)),
            _ => {}
        }
        self.admit(event)?;
        Ok(Event {
            streams: self.streams,
            words: Words {
                event: event.0,
                ..self.words
            },
        })
    }

    /// The pad of the cut equality send for one side and object: one field,
    /// `binary-send` at slot zero. The sends come in S6's order, RAM before
    /// state and outgoing before incoming, which numbers them from zero.
    pub fn equality_send(&mut self, side: Side, object: CutObject) -> Result<F128, StreamError> {
        if self.role != Role::CutEquality {
            return Err(StreamError::EqualityOnly);
        }
        let event = EventOrdinal(match (object, side) {
            (CutObject::Ram, Side::Outgoing) => 0,
            (CutObject::Ram, Side::Incoming) => 1,
            (CutObject::State, Side::Outgoing) => 2,
            (CutObject::State, Side::Incoming) => 3,
        });
        self.admit(event)?;
        let words = Words {
            side: side.code(),
            object: object.object().code(),
            event: event.0,
            ..self.words
        };
        Ok(self.streams.field(Stream::BinarySend, words))
    }

    /// The first level of a new standalone tree over `object`. An execution
    /// session commits the trace and auxiliary trees, the advice session the
    /// advice tree and the certificate session the certificate tree. RAM and
    /// state roots come from [`Streams::boundary`], a join root from
    /// [`Session::join`], and no session creates an opening mask tree.
    pub fn standalone(&mut self, object: Object) -> Result<TreeLevel<'a>, StreamError> {
        let creates = match object {
            Object::Ram | Object::State | Object::Join | Object::OpeningMask => {
                return Err(StreamError::StandaloneObject(object));
            }
            Object::Trace | Object::Auxiliary => is_execution(self.role),
            Object::Advice => self.role == Role::AdviceCommit,
            Object::Certificate => self.role == Role::CutCommit,
        };
        if !creates {
            return Err(StreamError::StandaloneRole {
                role: self.role,
                object,
            });
        }
        let words = Words {
            object: object.code(),
            ..self.words
        };
        Ok(self.root(words, 0))
    }

    /// The level that a transition in this session creates from `previous`,
    /// keeping its side and object.
    pub fn transition(&mut self, previous: &TreeLevel<'_>) -> TreeLevel<'a> {
        let words = Words {
            side: previous.words.side,
            object: previous.words.object,
            ..self.words
        };
        self.root(words, previous.words.level + 1)
    }

    /// The level that a synchronized join in this session creates from
    /// sources at the level of `previous`.
    pub fn join(&mut self, previous: &TreeLevel<'_>) -> TreeLevel<'a> {
        let words = Words {
            object: Object::Join.code(),
            ..self.words
        };
        self.root(words, previous.words.level + 1)
    }

    fn residual(&self, stream: Stream, cells: Range<u64>) -> Result<Vec<F128>, StreamError> {
        if !is_execution(self.role) {
            return Err(StreamError::NotExecution(self.role));
        }
        self.streams.fields(stream, self.words, cells)
    }

    fn admit(&mut self, event: EventOrdinal) -> Result<(), StreamError> {
        if let Some(previous) = self.last_event.filter(|&previous| event.0 <= previous) {
            return Err(StreamError::EventOrder {
                event: event.0,
                previous,
            });
        }
        self.last_event = Some(event.0);
        Ok(())
    }

    fn root(&mut self, words: Words, level: u64) -> TreeLevel<'a> {
        let commitment = self.roots;
        self.roots += 1;
        TreeLevel::new(
            self.streams,
            Words {
                level,
                event: commitment,
                ..words
            },
        )
    }
}

/// The commitment session of one boundary object of a cut. Its side and
/// object are fixed, and it has exactly one root: level zero at commitment
/// zero, the only tree with a second boundary mask block.
pub struct Boundary<'a> {
    tree: TreeLevel<'a>,
}

impl<'a> Boundary<'a> {
    /// `words` has lane, level, event and slot zero, so the root and the
    /// nonce share them.
    pub(super) fn new(streams: &'a Streams, words: Words) -> Self {
        Self {
            tree: TreeLevel::new(streams, words),
        }
    }

    /// The public nonce that starts this commitment's instance.
    pub fn proof_nonce(&self) -> [u8; 16] {
        nonce(self.tree.streams, &self.tree.words)
    }

    /// The root, whose opening mask block the adjacent chunk consumes.
    pub fn tree(&self) -> &TreeLevel<'a> {
        &self.tree
    }

    /// The second boundary mask cells of `lane`, which cut equality consumes.
    pub fn boundary_mask_cut(&self, lane: u64, rows: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.tree.lane_fields(Stream::BoundaryMaskCut, lane, rows)
    }
}

/// One send event of an execution session. Drawing its vector consumes it.
pub struct Event<'a> {
    streams: &'a Streams,
    words: Words,
}

impl Event<'_> {
    /// The pads of a binary send of `width` fields, one per vector element.
    pub fn binary_send(self, width: u64) -> Result<Vec<F128>, StreamError> {
        self.streams
            .fields(Stream::BinarySend, self.words, 0..width)
    }

    /// The pads of an intermediate block of `width` fields.
    pub fn intermediate(self, width: u64) -> Result<Vec<F128>, StreamError> {
        self.streams
            .fields(Stream::Intermediate, self.words, 0..width)
    }

    /// The integer pads of a prime send of `lanes` residues, each `width`
    /// bits, low bits first.
    pub fn integer_pads(self, width: NonZeroU32, lanes: u64) -> Result<Vec<Vec<u8>>, StreamError> {
        let mut pads = allocate(&(0..lanes))?;
        for slot in 0..lanes {
            let words = Words { slot, ..self.words };
            pads.push(self.streams.bits(Stream::IntegerPad, words, width.get())?);
        }
        Ok(pads)
    }
}

/// One level of a private tree: the root that a session creates, with its
/// role, index, side, object, level and commitment ordinal fixed.
pub struct TreeLevel<'a> {
    streams: &'a Streams,
    words: Words,
}

impl<'a> TreeLevel<'a> {
    fn new(streams: &'a Streams, words: Words) -> Self {
        Self { streams, words }
    }

    pub fn commitment(&self) -> CommitmentOrdinal {
        CommitmentOrdinal(self.words.event)
    }

    pub fn level(&self) -> u64 {
        self.words.level
    }

    /// The tag of this tree's leaves: `Tag(leaf) || nonce || W(role, side,
    /// object, c, level)`, with the creating session's `nonce`.
    pub(crate) fn tag(&self, nonce: &[u8; 16]) -> TreeTag {
        let Words {
            role,
            side,
            object,
            level,
            event,
            ..
        } = self.words;
        tree_tag(nonce, [role, side, object, event, level])
    }

    /// The ordinary mask cells of `lane`, by row within its mask block.
    pub fn opening_mask(&self, lane: u64, rows: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.lane_fields(Stream::OpeningMask, lane, rows)
    }

    /// The seed cells of `lane`, including rounding, by row within its seed block.
    pub fn lane_seed(&self, lane: u64, rows: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.lane_fields(Stream::LaneSeed, lane, rows)
    }

    /// The sample pads, indexed across the whole level.
    pub fn sample_mask(&self, pads: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.lane_fields(Stream::SampleMask, 0, pads)
    }

    /// The coefficients of the last tree's independent mask vector `m_star`.
    pub fn base_mask(&self, coefficients: Range<u64>) -> Result<Vec<F128>, StreamError> {
        self.lane_fields(Stream::BaseMask, 0, coefficients)
    }

    /// The bridge cells `t_1..t_127, r_b, b_b` of a trace or certificate
    /// root. Slots 0 to 127 are drawn; `b_b` is derived, never drawn. Only
    /// [`Session::standalone`] creates such a root, in the session that
    /// commits it.
    pub fn bridge(&self) -> Result<[F128; BRIDGE_CELLS], StreamError> {
        let packs = [Object::Trace, Object::Certificate].map(Object::code);
        if !packs.contains(&self.words.object) {
            return Err(StreamError::NotPackingSource);
        }
        if self.words.level != 0 {
            return Err(StreamError::BridgeLevel(self.words.level));
        }
        let mut cells = [F128::from_raw(0); BRIDGE_CELLS];
        let (drawn, derived) = cells.split_at_mut(BRIDGE_CELLS - 1);
        for (slot, cell) in (0..).zip(drawn.iter_mut()) {
            *cell = self
                .streams
                .field(Stream::Bridge, Words { slot, ..self.words });
        }
        if let (Some(r_b), Some(b_b)) = (drawn.last(), derived.first_mut()) {
            *b_b = r_b.square();
        }
        Ok(cells)
    }

    fn lane_fields(
        &self,
        stream: Stream,
        lane: u64,
        slots: Range<u64>,
    ) -> Result<Vec<F128>, StreamError> {
        self.streams
            .fields(stream, Words { lane, ..self.words }, slots)
    }
}

fn is_execution(role: Role) -> bool {
    matches!(
        role,
        Role::Single | Role::First | Role::Middle | Role::Last | Role::LastNode
    )
}

fn nonce(streams: &Streams, words: &Words) -> [u8; 16] {
    let mut nonce = [0; 16];
    streams.fill(Stream::ProofNonce, words, &mut nonce);
    nonce
}
