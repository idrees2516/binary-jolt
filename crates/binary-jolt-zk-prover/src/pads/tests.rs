use super::{integer_pads, pads, Padding};
use crate::seed::{EventOrdinal, Seed, Streams};
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_integer::Modulus;
use binary_jolt_prover::bitz::piop::{prove_masked, Witness};
use binary_jolt_prover::prover::backend::Output;
use binary_jolt_verifier::admission::descriptor::DescriptorDigest;
use binary_jolt_verifier::bitz::piop::{
    IntegerLayout, IntegerPads, PiopError, PiopSend, MAX_LOG_BITS, RESIDUAL_ROUNDS, RESIDUAL_SLOTS,
};
use binary_jolt_verifier::domain::{PrimeDomain, StageDomain};
use binary_jolt_verifier::proof::stream::Stream;
use binary_jolt_verifier::transcript::{recorded_fixture, PreparedTranscript, SessionTranscript};
use binary_jolt_zk_common::rows::RowError;
use binary_jolt_zk_common::{Action, AffineRow, Encoding, EventId, Message, Role, Sends, F128};
use binary_jolt_zk_verifier::rows::Plan;
use binary_jolt_zk_verifier::{Counting, PrimeRecording};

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

// keep: (c) an M proof records one batched equation, zero at its sampled pads
// and broken by each of P_u, the first residual pad, P_a and P_b; a send off
// by one breaks it; (e) the recording refuses an omitted endpoint, two
// exchanged sends of equal width and a modulus not below 2^b, and the shape
// refuses each log past MAX_LOG_BITS, E outside 1..=12 and r_max of 128.
#[test]
fn prime_rows_hold_at_the_pads() {
    let mut witness = Witness::default();
    witness.records[MOpcode::MUL as usize] =
        vec![MOpcode::MUL.encode(17, 23), MOpcode::MUL.encode(29, 31)];
    let layout = IntegerLayout::new(&witness.counts()).unwrap();
    let shape = |r_max| {
        let (m, e, n) = (
            layout.log_slots(),
            layout.equation_slots(),
            layout.log_bits(),
        );
        IntegerPads::new(m, e, n, r_max).unwrap()
    };
    let shape10 = shape(10);
    let bound = |(m, e, n, r): (usize, usize, usize, u8)| IntegerPads::new(m, e, n, r).map(drop);
    let (top, slots) = (MAX_LOG_BITS, RESIDUAL_SLOTS);
    for dims in [(top, 1, top, 10), (0, slots, 0, 10), (0, 1, 0, 127)] {
        assert_eq!(bound(dims), Ok(()));
    }
    for dims in [
        (top + 1, 1, 0, 10),
        (0, 1, top + 1, 10),
        (0, 0, 0, 10),
        (0, slots + 1, 0, 10),
        (0, 1, 0, 128),
    ] {
        assert_eq!(bound(dims), Err(PiopError::PadShape));
    }
    let streams = Streams::new(Seed::new([7; 32]), DescriptorDigest([0x11; 32]));
    Modulus::new((1 << 118) - 5)
        .unwrap()
        .with_lease(|fq| {
            let mut session = streams.session(Role::Single, 0).unwrap();
            let events: Vec<_> = shape10.events().collect();
            let ordinals: Vec<_> = (0..events.len() as u64).map(EventOrdinal::new).collect();
            assert!(integer_pads(&fq, &shape(11), &mut session, &ordinals).is_err());
            let pads = integer_pads(&fq, &shape10, &mut session, &ordinals).unwrap();
            let pool = fq.lease_pool(1).unwrap();
            let rows = |sent: &[_]| {
                let (mut prover, mut output) = (recorded_fixture(b"zk-prime"), Output::default());
                let transcript = prover.integer_prover_transcript();
                let proved = prove_masked(
                    &fq,
                    &pool,
                    (&layout, &witness),
                    transcript,
                    sent,
                    &mut output,
                )
                .unwrap();
                let mut recording = PrimeRecording::new(fq, &shape10).unwrap();
                let body = output.into_bytes();
                let mut stream = Stream::new(&body, 0);
                let query = recorded_fixture(b"zk-prime")
                    .integer_query_stream(&fq, &layout, &mut stream, &mut recording)
                    .unwrap();
                stream.finish().unwrap();
                assert_eq!(query.point, proved.point);
                recording
                    .check_constant(&query.value, proved.value)
                    .unwrap();
                recording.finish().unwrap()
            };
            let at = |rows: &[AffineRow<_>], pads: &[_]| {
                rows.iter()
                    .map(|row| row.evaluate(pads, &[]).unwrap() != fq.zero())
                    .collect::<Vec<_>>()
            };
            let honest = rows(pads.as_slice());
            assert_eq!(at(&honest, &pads), [false]);
            let [pa, pb] = shape10.free_cells();
            let u = pa - 2 * RESIDUAL_ROUNDS - 1;
            for pad in [u, u + 1, pa, pb] {
                let mut moved = pads.clone();
                moved[pad] = fq.add(moved[pad], fq.one());
                assert_eq!(at(&honest, &moved), [true]);
            }
            let mut shifted = pads.clone();
            shifted[0] = fq.add(shifted[0], fq.one());
            assert_eq!(at(&rows(shifted.as_slice()), &pads), [true]);

            let replay = |events: &[(PiopSend, usize)]| {
                let mut recording = PrimeRecording::new(fq, &shape10).unwrap();
                for &(send, lanes) in events {
                    recording.receive(send);
                    for _ in 0..lanes * usize::from(send != PiopSend::Endpoint) {
                        let _ = recording.private(fq.zero());
                    }
                }
                recording.finish().is_ok()
            };
            assert!(replay(&events));
            assert!(!replay(&events[..events.len() - 1]));
            let mut exchanged = events.clone();
            exchanged.swap(events.len() - 5, events.len() - 4);
            assert!(!replay(&exchanged));
        })
        .unwrap();
}
