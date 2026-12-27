//! The labels and codes that zero-knowledge sessions, private trees and the
//! prover's seed streams write as words: the session roles, the side and
//! object codes of private trees, and the stream suffixes.

/// The suffix of the seed's own label `Tag(seed)`.
pub const SEED_LABEL: &str = "seed";

/// A session role of the ZK registry. Codes 0 to 3 are the execution roles of
/// the clear continuation registry; the others exist only in the ZK registry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Single,
    First,
    Middle,
    Last,
    LastNode,
    StaticKey,
    AdviceCommit,
    Boundary,
    CutCommit,
    CutEquality,
}

impl Role {
    pub const fn code(self) -> u64 {
        match self {
            Self::Single => 0,
            Self::First => 1,
            Self::Middle => 2,
            Self::Last => 3,
            Self::LastNode => 4,
            Self::StaticKey => 5,
            Self::AdviceCommit => 6,
            Self::Boundary => 7,
            Self::CutCommit => 8,
            Self::CutEquality => 9,
        }
    }

    /// The suffix of the session's domain label.
    pub const fn suffix(self) -> &'static str {
        match self {
            Self::Single => "transcript",
            Self::First => "first",
            Self::Middle => "middle",
            Self::Last => "last",
            Self::LastNode => "last-node",
            Self::StaticKey => "static-key",
            Self::AdviceCommit => "advice-commit",
            Self::Boundary => "boundary",
            Self::CutCommit => "cut-commit",
            Self::CutEquality => "cut-equality",
        }
    }
}

/// The side of a cut that a boundary object belongs to. Word zero means no side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Outgoing,
    Incoming,
}

impl Side {
    pub const fn code(self) -> u64 {
        match self {
            Self::Outgoing => 1,
            Self::Incoming => 2,
        }
    }
}

/// The object that a private tree commits to. Word zero means no object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Object {
    Ram,
    State,
    Trace,
    Advice,
    Auxiliary,
    Certificate,
    Join,
    OpeningMask,
}

impl Object {
    pub const fn code(self) -> u64 {
        match self {
            Self::Ram => 1,
            Self::State => 2,
            Self::Trace => 3,
            Self::Advice => 4,
            Self::Auxiliary => 5,
            Self::Certificate => 6,
            Self::Join => 7,
            Self::OpeningMask => 8,
        }
    }
}

/// The object of a cut's boundary commitment and of its equality sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CutObject {
    Ram,
    State,
}

impl CutObject {
    pub const fn object(self) -> Object {
        match self {
            Self::Ram => Object::Ram,
            Self::State => Object::State,
        }
    }
}

/// A labelled stream of the prover's seed. Its suffix ends the stream
/// preimage, so two streams never share a preimage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stream {
    ProofNonce,
    BinarySend,
    Intermediate,
    BinaryMask,
    CoverA,
    CoverB,
    TargetPad,
    IntegerPad,
    StateSalt,
    Bridge,
    OpeningMask,
    BoundaryMaskCut,
    SampleMask,
    LaneSeed,
    BaseMask,
}

impl Stream {
    /// Every stream, in declaration order.
    pub const ALL: [Self; 15] = [
        Self::ProofNonce,
        Self::BinarySend,
        Self::Intermediate,
        Self::BinaryMask,
        Self::CoverA,
        Self::CoverB,
        Self::TargetPad,
        Self::IntegerPad,
        Self::StateSalt,
        Self::Bridge,
        Self::OpeningMask,
        Self::BoundaryMaskCut,
        Self::SampleMask,
        Self::LaneSeed,
        Self::BaseMask,
    ];

    pub const fn suffix(self) -> &'static str {
        match self {
            Self::ProofNonce => "proof-nonce",
            Self::BinarySend => "binary-send",
            Self::Intermediate => "intermediate",
            Self::BinaryMask => "binary-mask",
            Self::CoverA => "cover-a",
            Self::CoverB => "cover-b",
            Self::TargetPad => "target-pad",
            Self::IntegerPad => "integer-pad",
            Self::StateSalt => "state-salt",
            Self::Bridge => "bridge",
            Self::OpeningMask => "opening-mask",
            Self::BoundaryMaskCut => "boundary-mask-cut",
            Self::SampleMask => "sample-mask",
            Self::LaneSeed => "lane-seed",
            Self::BaseMask => "base-mask",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Object, Role, Side, Stream};
    use crate::domain;

    // keep: (d) the role, side and object words are pinned by the formats spec and enter every stream and leaf preimage.
    #[test]
    fn codes_match_the_registry() {
        let roles = [
            (Role::Single, 0, "transcript"),
            (Role::First, 1, "first"),
            (Role::Middle, 2, "middle"),
            (Role::Last, 3, "last"),
            (Role::LastNode, 4, "last-node"),
            (Role::StaticKey, 5, "static-key"),
            (Role::AdviceCommit, 6, "advice-commit"),
            (Role::Boundary, 7, "boundary"),
            (Role::CutCommit, 8, "cut-commit"),
            (Role::CutEquality, 9, "cut-equality"),
        ];
        for (role, code, suffix) in roles {
            assert_eq!((role.code(), role.suffix()), (code, suffix));
        }
        assert_eq!([Side::Outgoing.code(), Side::Incoming.code()], [1, 2]);
        let objects = [
            Object::Ram,
            Object::State,
            Object::Trace,
            Object::Advice,
            Object::Auxiliary,
            Object::Certificate,
            Object::Join,
            Object::OpeningMask,
        ];
        assert_eq!(objects.map(Object::code), [1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(domain("seed"), b"binary-jolt/zk/seed/v1");
        let streams = [
            "proof-nonce",
            "binary-send",
            "intermediate",
            "binary-mask",
            "cover-a",
            "cover-b",
            "target-pad",
            "integer-pad",
            "state-salt",
            "bridge",
            "opening-mask",
            "boundary-mask-cut",
            "sample-mask",
            "lane-seed",
            "base-mask",
        ];
        for (position, (stream, suffix)) in Stream::ALL.into_iter().zip(streams).enumerate() {
            assert_eq!((stream as usize, stream.suffix()), (position, suffix));
        }
    }
}
