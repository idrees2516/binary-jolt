use super::{pads, Padding};
use crate::seed::{Seed, Streams};
use binary_jolt_verifier::admission::descriptor::DescriptorDigest;
use binary_jolt_verifier::domain::StageDomain;
use binary_jolt_zk_common::rows::RowError;
use binary_jolt_zk_common::{Action, Encoding, EventId, Message, Role, Sends, F128};
use binary_jolt_zk_verifier::rows::Plan;
use binary_jolt_zk_verifier::Counting;

fn event(occurrence: usize, width: usize) -> EventId<'static> {
    EventId {
        stage: "synthetic",
        message: Message::Input,
        member: 0,
        occurrence,
        encoding: Encoding::Claims,
        width,
    }
}

/// The plan of `tape`, as the stage replay reports it.
fn plan(tape: &[(Action, usize)]) -> Plan {
    let mut counting = Counting::default();
    for (occurrence, &(action, width)) in tape.iter().enumerate() {
        let event = event(occurrence, width);
        if action == Action::Send {
            counting.receive(&event);
            for _ in 0..width {
                counting.private(F128::default()).unwrap();
            }
        } else {
            counting.step(&event, action);
        }
    }
    counting.finish().unwrap()
}

fn field(hex: &str) -> F128 {
    F128::from_raw(u128::from_le_bytes(
        hex::decode(hex).unwrap().try_into().unwrap(),
    ))
}

// keep: (d) the formats spec's tape Skip, Send, Skip, Skip, Send draws its two
// sends at expanded ordinals 1 and 4 through the plan's steps.
#[test]
fn sends_take_their_expanded_ordinals() {
    let [skip, send] = [(Action::Skip, 1), (Action::Send, 1)];
    let plan = plan(&[skip, send, skip, skip, send]);
    let seed = Seed::new(std::array::from_fn(|i| i as u8));
    let streams = Streams::new(seed, DescriptorDigest([0x11; 32]));
    let pads = pads(&plan, &mut streams.session(Role::Single, 0).unwrap()).unwrap();
    let expected = [
        "deb709a9f8ee4a5beef88187d28b1f33",
        "f317b67e0b4594fb04a8de6c217fa3a0",
    ];
    assert_eq!(pads, expected.map(field));
}

// keep: (e) the sink walks skips and absorbs as planned steps: on a mixed tape
// it pads exactly the planned lanes and finishes, and a call that passes over
// a planned skip sends zeros and fails `finish`.
#[test]
fn padding_walks_every_planned_step() {
    let tape = [
        (Action::Skip, 2),
        (Action::Send, 1),
        (Action::Absorb, 1),
        (Action::Send, 2),
    ];
    let plan = plan(&tape);
    let id = |occurrence: usize| event(occurrence, tape[occurrence].1);
    let pads = [3, 5, 7].map(F128::from_raw);
    let x = [11, 13, 17].map(F128::from_raw);
    let mut padding = Padding::new(&plan, &pads);
    padding.skip(&id(0));
    let first = padding.send(&id(1), &x[..1]).into_owned();
    padding.absorb(&id(2));
    let second = padding.send(&id(3), &x[1..]).into_owned();
    let padded: Vec<_> = x.iter().zip(&pads).map(|(x, p)| *x + *p).collect();
    assert_eq!([first, second].concat(), padded);
    padding.finish().unwrap();

    let mut passed = Padding::new(&plan, &pads);
    assert_eq!(passed.send(&id(1), &x[..1]).into_owned(), [F128::default()]);
    assert_eq!(passed.finish(), Err(RowError::Order { ordinal: 0 }));
}
