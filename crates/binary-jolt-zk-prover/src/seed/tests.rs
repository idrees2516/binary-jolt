#![expect(clippy::unwrap_used, reason = "a panic is how a test fails")]

use super::{EventOrdinal, Seed, StreamError, Streams, TreeLevel, Words};
use binary_jolt_verifier::admission::descriptor::DescriptorDigest;
use binary_jolt_zk_common::{CutObject, Object, Role, Side, Stream};
use jolt_field::F128;
use sha2::{Digest, Sha256};
use std::num::{NonZeroU32, NonZeroU64};
use std::ops::Range;

const CUT: NonZeroU64 = NonZeroU64::MIN;

fn streams_with(registration: u8) -> Streams {
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8);
    Streams::new(Seed::new(seed), DescriptorDigest([registration; 32]))
}

fn streams() -> Streams {
    streams_with(0x11)
}

fn field(hex: &str) -> F128 {
    F128::from_raw(u128::from_le_bytes(
        hex::decode(hex).unwrap().try_into().unwrap(),
    ))
}

fn encode(fields: &[F128]) -> Vec<String> {
    fields
        .iter()
        .map(|cell| hex::encode(cell.to_raw().to_le_bytes()))
        .collect()
}

/// The sends of a stage tape between the two roots of a lone trace, and the
/// first base mask field of each root.
fn replay(tape: &[bool]) -> (Vec<F128>, [F128; 2]) {
    let streams = streams();
    let mut session = streams.session(Role::Single, 0).unwrap();
    let first = session.standalone(Object::Trace).unwrap();
    let sends = (0..)
        .zip(tape)
        .filter(|(_, &send)| send)
        .flat_map(|(e, _)| {
            let event = session.event(EventOrdinal::new(e)).unwrap();
            event.binary_send(1).unwrap()
        })
        .collect();
    let second = session.transition(&first);
    let base = |tree: &TreeLevel<'_>| tree.base_mask(0..1).unwrap()[0];
    (sends, [base(&first), base(&second)])
}

// keep: (d) the formats spec's seed vectors pin the preimage layout, the stream suffixes and the ordinal spaces.
#[test]
fn spec_vectors_reproduce() {
    let streams = streams();
    let nonce = streams.session(Role::Single, 0).unwrap().proof_nonce();
    assert_eq!(hex::encode(nonce), "a2ecd0a0c91e5d21657d76dd61830cef");

    let mut session = streams.session(Role::Single, 0).unwrap();
    let image: Vec<u8> = session
        .standalone(Object::Trace)
        .unwrap()
        .bridge()
        .unwrap()
        .iter()
        .flat_map(|cell| cell.to_raw().to_le_bytes())
        .collect();
    assert_eq!(
        hex::encode(Sha256::digest(&image)),
        "3843adb680a66dcc01a858438ef1a5b82ce8cc02eafe07de0821a6a539410ab6"
    );

    let bases = [
        field("32aaa67960e10410ca1d86589bf52e40"),
        field("1567664203c8e73d4752b696ab0931cc"),
    ];
    let skipped = replay(&[false, true, false, false, true]);
    let sends = [
        field("deb709a9f8ee4a5beef88187d28b1f33"),
        field("f317b67e0b4594fb04a8de6c217fa3a0"),
    ];
    assert_eq!(skipped, (sends.to_vec(), bases));
    let (packed, packed_bases) = replay(&[true, true]);
    assert_eq!(packed_bases, bases);
    assert_eq!(packed[1], skipped.0[0]);

    let ram = streams.boundary(CUT, Side::Outgoing, CutObject::Ram);
    assert_eq!(
        ram.tree().opening_mask(0, 0..1).unwrap(),
        [field("c977b3747b85b7ce0c4b147430e2a0d2")]
    );
    assert_eq!(
        ram.boundary_mask_cut(0, 0..1).unwrap(),
        [field("d821085f4746b0b5051e1354f0097153")]
    );
}

// keep: (c) a stream element is a function of the seed, R, every selector word and the suffix, and of nothing else.
#[test]
fn every_input_separates_streams() {
    let streams = streams();
    let base = Words::default();
    let draw = |stream, words| streams.field(stream, words);
    assert_eq!(
        draw(Stream::BinarySend, base),
        draw(Stream::BinarySend, base)
    );
    let mut seen = vec![draw(Stream::BinarySend, base)];
    for word in 0..8 {
        let mut encoded = [0u64; 8];
        encoded[word] = 1;
        let [role, index, side, object, lane, level, event, slot] = encoded;
        let words = Words {
            role,
            index,
            side,
            object,
            lane,
            level,
            event,
            slot,
        };
        seen.push(draw(Stream::BinarySend, words));
    }
    seen.extend(Stream::ALL[2..].iter().map(|&stream| draw(stream, base)));
    seen.push(draw(Stream::ProofNonce, base));
    let other = Streams::new(Seed::new([1; 32]), DescriptorDigest([0x11; 32]));
    seen.push(other.field(Stream::BinarySend, base));
    seen.push(streams_with(0x12).field(Stream::BinarySend, base));
    for (i, a) in seen.iter().enumerate() {
        assert!(seen[i + 1..].iter().all(|b| a != b), "input {i} collides");
    }
}

// keep: (c) an integer pad keeps its low bits and clears only the unused high bits of its last byte.
#[test]
fn integer_pads_discard_unused_high_bits() {
    let streams = streams();
    let mut raw = [0; 2];
    streams.fill(Stream::IntegerPad, &Words::default(), &mut raw);
    let bits = |width| {
        streams
            .bits(Stream::IntegerPad, Words::default(), width)
            .unwrap()
    };
    assert_eq!(bits(13), [raw[0], raw[1] & 0x1f]);
    assert_eq!(bits(16), raw);
}

/// The draws of `handles_reach_their_tuples`, in order.
const HANDLE_VECTORS: [&str; 25] = [
    "726000294f22f0d58cf9ae31114d8593",
    "a617b99fecd659567e3f989fe99e1f68",
    "6b37dcb88d0eb8d1cf3b40b7d53ef482",
    "ccabced3a96ededccbf944b1b286b7c3",
    "4f6fbb93893d615a5b41a7f914004f8c",
    "5f5374a9b116dd676b80f996db88dba8",
    "6dfc203c082f1706590c853d9590a291",
    "1c12",
    "291b",
    "ad76eb57f8de7b593c6eaf7910896736",
    "54a007877cfc055e4ca7daac28cfa167",
    "85c0dd17d0d671ad342cab54286fc9e6",
    "6c917a9a8afc7d80c54183a987421d58",
    "3c9851b7abab76b7ae7219f0fca224b2",
    "5a48912e25c52a5b5a84eee9ba4fdc61",
    "95522d971b3ad33d3754dbdc8d7d54ce",
    "a54d0c6481e984e4e89c81f3cbc9ef5a",
    "e3bc05c0610dc389369fa76999259ed6",
    "a04d496929b5e30616b419d81dc8e41e",
    "f69107a3b06fe6a0672439c12fbbf594e86c378d15716cf9e26f90f77e6b10db",
    "37018919a4ea7924df9d6df63d7e0ec3",
    "d960930ba5526328d781d57599260640",
    "f25b496a5d4091fe8788879c0607251c",
    "188b044a21ca6795e046ab3c29240a8c",
    "7b87561f3be4fd716436e3f55dab413c",
];

// keep: (d) each public handle reaches its spec tuple; an independent SHAKE256 script computed these bytes.
#[test]
fn handles_reach_their_tuples() {
    let streams = streams();
    let mut middle = streams.session(Role::Middle, 4).unwrap();
    let mut drawn = vec![hex::encode(middle.proof_nonce())];
    drawn.extend(encode(&middle.binary_mask(1..3).unwrap()));
    drawn.extend(encode(&middle.cover_a(0..1).unwrap()));
    drawn.extend(encode(&middle.cover_b(0..1).unwrap()));
    drawn.extend(encode(&middle.target_pad(0..1).unwrap()));
    let intermediate = middle.event(EventOrdinal::new(3)).unwrap().intermediate(2);
    drawn.extend(encode(&intermediate.unwrap()[1..]));
    let width = NonZeroU32::new(13).unwrap();
    let pads = middle
        .event(EventOrdinal::new(5))
        .unwrap()
        .integer_pads(width, 2);
    drawn.extend(pads.unwrap().iter().map(hex::encode));
    let send = middle.event(EventOrdinal::new(6)).unwrap().binary_send(1);
    drawn.extend(encode(&send.unwrap()));
    let trace = middle.standalone(Object::Trace).unwrap();
    let auxiliary = middle.standalone(Object::Auxiliary).unwrap();
    drawn.extend(encode(&auxiliary.opening_mask(0, 0..1).unwrap()));
    let later = middle.transition(&trace);
    assert_eq!((later.level(), later.commitment().get()), (1, 2));
    drawn.extend(encode(&later.opening_mask(3, 5..6).unwrap()));
    drawn.extend(encode(&later.lane_seed(1, 4..5).unwrap()));
    drawn.extend(encode(&later.sample_mask(1..2).unwrap()));
    drawn.extend(encode(&later.base_mask(6..7).unwrap()));
    drawn.extend(encode(&middle.join(&later).opening_mask(0, 0..1).unwrap()));
    let cut = NonZeroU64::new(3).unwrap();
    let ram = streams.boundary(cut, Side::Incoming, CutObject::Ram);
    drawn.push(hex::encode(ram.proof_nonce()));
    drawn.extend(encode(&ram.tree().opening_mask(2, 4..5).unwrap()));
    drawn.extend(encode(&ram.boundary_mask_cut(2, 4..5).unwrap()));
    drawn.push(hex::encode(streams.state_salt(cut).bytes()));
    let mut equality = streams.session(Role::CutEquality, 3).unwrap();
    for object in [CutObject::Ram, CutObject::State] {
        for side in [Side::Outgoing, Side::Incoming] {
            drawn.extend(encode(&[equality.equality_send(side, object).unwrap()]));
        }
    }
    let mut certificate = streams.session(Role::CutCommit, 3).unwrap();
    let bridge = certificate
        .standalone(Object::Certificate)
        .unwrap()
        .bridge();
    drawn.extend(encode(&bridge.unwrap()[127..128]));
    assert_eq!(drawn, HANDLE_VECTORS);
}

// keep: (e) a tuple the spec does not define, one allocated twice, or a vector that cannot be allocated is refused;
// a session commits only its own objects, without using an ordinal on a refusal, and only a root yields bridge cells.
#[test]
fn misuse_is_refused() {
    let streams = streams();
    let refused = |role, index| streams.session(role, index).err();
    assert_eq!(refused(Role::Boundary, 1), Some(StreamError::BoundaryRole));
    assert_eq!(refused(Role::StaticKey, 0), Some(StreamError::StaticKey));
    for (role, index) in [(Role::CutEquality, 0), (Role::Middle, 0), (Role::First, 1)] {
        assert_eq!(
            refused(role, index),
            Some(StreamError::Index { role, index })
        );
    }
    let mut single = streams.session(Role::Single, 0).unwrap();
    assert!(single.event(EventOrdinal::new(2)).is_ok());
    let repeat = single.event(EventOrdinal::new(2)).err();
    assert_eq!(
        repeat,
        Some(StreamError::EventOrder {
            event: 2,
            previous: 2
        })
    );
    let sided = single.equality_send(Side::Incoming, CutObject::Ram);
    assert_eq!(sided.err(), Some(StreamError::EqualityOnly));
    for object in [
        Object::Ram,
        Object::State,
        Object::Join,
        Object::OpeningMask,
    ] {
        let refused = single.standalone(object).err();
        assert_eq!(refused, Some(StreamError::StandaloneObject(object)));
    }
    let auxiliary = single.standalone(Object::Auxiliary).unwrap();
    assert_eq!(auxiliary.commitment().get(), 0);
    let trace = single.standalone(Object::Trace).unwrap();
    let later = single.transition(&trace);
    assert_eq!(later.bridge().err(), Some(StreamError::BridgeLevel(1)));
    assert_eq!(
        auxiliary.bridge().err(),
        Some(StreamError::NotPackingSource)
    );
    assert_eq!(
        auxiliary.opening_mask(0, Range { start: 2, end: 1 }).err(),
        Some(StreamError::Range { start: 2, end: 1 })
    );
    let huge = auxiliary.opening_mask(0, 0..u64::MAX).err();
    assert_eq!(huge, Some(StreamError::Allocation { len: u64::MAX }));
    let mut advice = streams.session(Role::AdviceCommit, 0).unwrap();
    let not_execution = Some(StreamError::NotExecution(Role::AdviceCommit));
    assert_eq!(advice.binary_mask(0..1).err(), not_execution);
    assert_eq!(advice.event(EventOrdinal::new(0)).err(), not_execution);
    let role = Role::AdviceCommit;
    for object in [Object::Trace, Object::Auxiliary, Object::Certificate] {
        let refused = advice.standalone(object).err();
        assert_eq!(refused, Some(StreamError::StandaloneRole { role, object }));
    }
    let root = advice.standalone(Object::Advice).unwrap();
    assert_eq!(root.commitment().get(), 0);
    let mut equality = streams.session(Role::CutEquality, 1).unwrap();
    let bare = equality.event(EventOrdinal::new(0)).err();
    assert_eq!(bare, Some(StreamError::EqualityNeedsObject));
    let (role, object) = (Role::CutEquality, Object::Certificate);
    let refused = equality.standalone(object).err();
    assert_eq!(refused, Some(StreamError::StandaloneRole { role, object }));
    assert!(equality
        .equality_send(Side::Outgoing, CutObject::State)
        .is_ok());
    for (side, object, event) in [
        (Side::Outgoing, CutObject::State, 2),
        (Side::Incoming, CutObject::Ram, 1),
    ] {
        let late = equality.equality_send(side, object).err();
        let order = StreamError::EventOrder { event, previous: 2 };
        assert_eq!(late, Some(order));
    }
}
