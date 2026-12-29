//! The zero-knowledge commitment backend. It shares WHIR's types and codecs,
//! keeps its own static key slot ([`StaticSlot`]), and binds its private trace
//! only through [`bind_trace`], since the private schedule depends on the row
//! and the trace exponent, which the scheme's own hooks do not see.

use crate::COMMITMENT_MARKER;
use binary_jolt_arith::Configuration;
use binary_jolt_verifier::admission::descriptor::RegistrationDescriptor;
use binary_jolt_verifier::admission::wire_bound::BackendWireBound;
use binary_jolt_verifier::commitment::{
    BitsCommitmentScheme, BitsGeometry, BitsOpening, ByteSink, CommittedInput, StaticGeometry,
    StaticOpening, StaticWire,
};
use binary_jolt_verifier::error::ProofDecodeError;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::transcript::{tag, SessionTranscript};
use binary_jolt_verifier::whir::error::WhirError;
use binary_jolt_verifier::whir::join::CommittedOpeningProof;
use binary_jolt_verifier::whir::merkle::TreeTag;
use binary_jolt_verifier::whir::params::{ParameterSet, Schedule, TraceOpening};
use binary_jolt_verifier::whir::verify::PrivateTrace;
use binary_jolt_verifier::whir::wire::{StaticOpeningProof, WhirCommitment, WhirOpeningProof};
use binary_jolt_verifier::whir::{WhirBits, WhirStaticState};
use binary_jolt_verifier::FieldTranscript;
use binary_jolt_zk_common::{Object, Role, F128, ZK_BACKEND};

/// The scheme of every zero-knowledge row (`ZK_BACKEND`).
pub struct ZkBits;

/// The leaf tag `Tag(leaf) || nonce || W(role, side, object, c, level)` of a
/// tree that the session with `nonce` creates as its commitment `c`.
pub fn tree_tag(nonce: &[u8; 16], [role, side, object, c, level]: [u64; 5]) -> TreeTag {
    let bytes = [&tag("leaf")[..], nonce].concat();
    let (lanes, _) = bytes.as_chunks::<8>();
    let lanes = lanes.iter().map(|lane| u64::from_le_bytes(*lane));
    let mut out = [0; 11];
    let words = lanes.chain([role, side, object, c, level]);
    out.iter_mut()
        .zip(words)
        .for_each(|(out, word)| *out = word);
    TreeTag(out)
}

/// The tags of a join's `levels` tail trees in the Single session with `nonce`:
/// they follow the trace's root, so tail level `i` is the session's commitment
/// and level `i + 1`.
pub(crate) fn join_tags(nonce: &[u8; 16], levels: usize) -> Vec<TreeTag> {
    let (role, object) = (Role::Single.code(), Object::Join.code());
    let levels = 1..=levels as u64;
    levels
        .map(|l| tree_tag(nonce, [role, 0, object, l, l]))
        .collect()
}

/// A ZK key's static slot `byte(convention) || ff || byte(set) || root`
/// (`specs/zk-formats.md`, S7). A freshly committed slot has no convention until its
/// key takes the row's. The static table has no commit samples.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticSlot {
    pub convention: Option<u8>,
    pub root: [u8; 32],
}

impl StaticSlot {
    /// The static component's set: the Single set, the only one version 1 admits.
    pub const SET: u8 = 128;

    pub fn commitment(&self) -> WhirCommitment {
        WhirCommitment {
            parameters: ParameterSet::UNPREFIXED,
            root: self.root,
            samples: Vec::new(),
        }
    }
}

impl StaticWire for StaticSlot {
    fn write(&self, out: &mut impl ByteSink) {
        let convention = self.convention.unwrap_or_default();
        out.append(&[convention, COMMITMENT_MARKER, Self::SET]);
        out.append(&self.root);
    }

    fn read(bytes: &[u8], _: StaticGeometry) -> Option<Self> {
        let [convention, COMMITMENT_MARKER, Self::SET, root @ ..] = bytes else {
            return None;
        };
        let (convention, root) = (Some(*convention), root.try_into().ok()?);
        Some(Self { convention, root })
    }

    fn under_convention(self, c: u8) -> Option<Self> {
        let convention = Some(c);
        (self.convention.is_none() || self.convention == convention)
            .then_some(Self { convention, ..self })
    }
}

/// Binds the private commitment `root || answers` of `row` on its private
/// `schedule`: `W(set)` in place of the wire prefix, then the root, the sample
/// draws and the answers (`specs/zk-formats.md`, "Standalone commitment C").
/// The tree of `object` is the first that the session of `role` with `nonce`
/// creates, and its level `ℓ` is the session's commitment `ℓ`; a join's tail
/// trees follow the trace's ([`join_tags`]).
pub(crate) fn bind_trace<T: SessionTranscript>(
    row: &RegistrationDescriptor,
    schedule: Schedule,
    (nonce, role, object): (&[u8; 16], Role, Object),
    (root, samples): ([u8; 32], Vec<F128>),
    transcript: &mut T,
) -> Result<PrivateTrace, WhirError> {
    let (role, object) = (role.code(), object.code());
    let levels = 0..schedule.levels().len() as u64;
    let tags = levels.map(|l| tree_tag(nonce, [role, 0, object, l, l]));
    transcript.append(&u64::from(row.fields().parameter_set));
    let commitment = WhirCommitment {
        parameters: ParameterSet::UNPREFIXED,
        root,
        samples,
    };
    let (suite, tags) = (row.hash_suite(), tags.collect());
    PrivateTrace::commit(suite, schedule, tags, &commitment, transcript)
}

impl BitsCommitmentScheme for ZkBits {
    const BACKEND_ID: Option<u16> = Some(ZK_BACKEND);

    type VerifierSetup = ();
    type Commitment = WhirCommitment;
    type VerifierState = PrivateTrace;
    type OpeningProof = WhirOpeningProof;
    type Error = WhirError;
    type StaticKey = StaticSlot;
    type StaticState = WhirStaticState;
    type StaticOpeningProof = StaticOpeningProof;
    type CommittedOpeningProof = CommittedOpeningProof;

    fn write_committed_opening(
        proof: &CommittedOpeningProof,
        out: &mut Vec<u8>,
        geometry: BitsGeometry,
        statics: StaticGeometry,
        configuration: Configuration,
        commitment: &WhirCommitment,
    ) -> Result<(), WhirError> {
        let write = WhirBits::write_committed_opening;
        write(proof, out, geometry, statics, configuration, commitment)
    }

    fn read_committed_opening(
        bytes: &[u8],
        geometry: BitsGeometry,
        statics: StaticGeometry,
        configuration: Configuration,
        commitment: &WhirCommitment,
    ) -> Option<CommittedOpeningProof> {
        let read = WhirBits::read_committed_opening;
        read(bytes, geometry, statics, configuration, commitment)
    }

    /// A private trace opens only from its packing claim.
    fn verify_committed_opening<T: FieldTranscript<F128>>(
        (): &(),
        _: PrivateTrace,
        _: &WhirStaticState,
        _: &BitsOpening<'_>,
        _: &StaticOpening<'_>,
        _: CommittedInput<'_, Self>,
        _: &mut T,
    ) -> Option<Result<(), WhirError>> {
        None
    }

    /// No trace sections: the entry adds the private trace's bytes, since its
    /// schedule depends on the row, which this hook does not see.
    fn trace_backend_bound(
        _: BitsGeometry,
        _: Option<StaticGeometry>,
        _: Configuration,
        _: u8,
    ) -> Result<Option<BackendWireBound>, ProofDecodeError> {
        Ok(Some(BackendWireBound {
            framed_commitment_bytes: 0,
            framed_opening_bytes: 0,
            opening: Default::default(),
        }))
    }

    fn read_opening(
        bytes: &[u8],
        geometry: BitsGeometry,
        opening: TraceOpening,
        commitment: &WhirCommitment,
    ) -> Option<WhirOpeningProof> {
        WhirBits::read_opening(bytes, geometry, opening, commitment)
    }

    /// Binds `W(set)` and the static key at the private trace's width.
    fn verify_static_commit<T: FieldTranscript<F128>>(
        (): &(),
        suite: HashSuite,
        geometry: StaticGeometry,
        key: &StaticSlot,
        transcript: &mut T,
    ) -> Result<WhirStaticState, WhirError> {
        let schedule = Schedule::private_static(geometry)?;
        transcript.append(&u64::from(StaticSlot::SET));
        let key = &key.commitment();
        WhirBits::verify_static_commit_on(suite, (geometry, schedule), key, transcript)
    }

    /// Refuses: the trace binds through [`bind_trace`].
    fn verify_commit<T: FieldTranscript<F128>>(
        (): &(),
        _: HashSuite,
        _: BitsGeometry,
        _: TraceOpening,
        _: &WhirCommitment,
        _: &mut T,
    ) -> Result<PrivateTrace, WhirError> {
        Err(WhirError::InvalidSchedule { level: 0 })
    }

    /// Refuses: a private trace opens through [`PrivateTrace::open`].
    fn verify_opening<T: FieldTranscript<F128>>(
        (): &(),
        _: PrivateTrace,
        _: &BitsOpening<'_>,
        _: &WhirOpeningProof,
        _: &mut T,
    ) -> Result<(), WhirError> {
        Err(WhirError::InvalidSchedule { level: 0 })
    }
}
