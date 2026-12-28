use super::{integer_pads, pads, Padding};
use crate::seed::{EventOrdinal, Seed, Streams};
use binary_jolt_arith::integer::MOpcode;
use binary_jolt_arith::LOG_SHEET_COLUMNS;
use binary_jolt_integer::{Modulus, ProofPrime, Residue};
use binary_jolt_prover::bitz::auxiliary::{commit, open};
use binary_jolt_prover::bitz::exponent::{self, BitzWitness};
use binary_jolt_prover::bitz::piop::{prove_masked, Witness};
use binary_jolt_prover::bitz::witness::packed_bits;
use binary_jolt_prover::prover::backend::Output;
use binary_jolt_prover::stages::hosted::prove_standalone;
use binary_jolt_verifier::admission::descriptor::DescriptorDigest;
use binary_jolt_verifier::bitz::auxiliary::reduce::{AuxDraw, AuxHost};
use binary_jolt_verifier::bitz::auxiliary::{self, commit_session, AuxSource};
use binary_jolt_verifier::bitz::exponent::{
    claims::{BitClaim, ClaimKind, TensorTerm},
    PublicInput,
};
use binary_jolt_verifier::bitz::leaves::{
    compile, query_tensor, AuxiliaryEndpoint, CompiledClaim, PieceClass, PieceWeight,
};
use binary_jolt_verifier::bitz::piop::{
    draw_bits, eq_at_index, sample, IntegerLayout, IntegerPads, PiopError, PiopSend, Support,
    Window, BATCH_LOSS, INNER_DEGREE, MAX_LOG_BITS, OUTER_DEGREE, RESIDUAL_LOSS, RESIDUAL_ROUNDS,
    RESIDUAL_SLOTS,
};
use binary_jolt_verifier::bitz::plan::{AuxRoot, BitzVersion, Levels, PlanError};
use binary_jolt_verifier::bitz::tensor::CoefficientTensor;
use binary_jolt_verifier::domain::{PrimeDomain, StageDomain};
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::proof::stream::Stream;
use binary_jolt_verifier::stages::engine::{HostedOnly, Member};
use binary_jolt_verifier::stages::hosted::HostSchedule;
use binary_jolt_verifier::stages::reduce::cycles::columns::{ColumnsClaim, PARTIALS};
use binary_jolt_verifier::transcript::{
    absorb, absorb_send, absorb_tag, recorded_fixture, Integers128, PreparedTranscript,
    SessionTranscript,
};
use binary_jolt_verifier::{ClearDomain, FieldTranscript};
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

/// `rho` and `theta` of the ZK body `body`, drawn on a fresh fixture
/// transcript in the order of `specs/zk-bitz.md`: the outer and inner sends,
/// the residual rounds and endpoints, then the batch.
fn replayed<'q, T: FieldTranscript<Residue<'q>> + FieldTranscript<Window>>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    body: &[u8],
    t: &mut T,
) -> (Vec<Residue<'q>>, Residue<'q>) {
    let mut stream = Stream::new(body, 0);
    let grind = |t: &mut T, stream: &mut Stream, bits| {
        let nonce = stream.nonce(GrindBits::new(bits)).unwrap();
        t.check_public_grind(bits, nonce.map(u64::from)).unwrap();
    };
    let draw = |t: &mut T, support| {
        sample(fq, support, || FieldTranscript::<Window>::challenge(t)).unwrap()
    };
    let canonical = |values: &[Residue<'q>]| values.iter().map(|&v| fq.to_canonical(v)).collect();
    let send = |t: &mut T, stream: &mut Stream, count| {
        let words: Vec<_> = canonical(&stream.residues(fq, count).unwrap());
        absorb(t, &Integers128::new(&words, count).unwrap());
    };
    let rounds = |t: &mut T, stream: &mut Stream, (count, support, bits)| {
        (0..count)
            .map(|_| {
                let (wire, nonce) = stream.residue_round(fq, GrindBits::new(bits)).unwrap();
                if support == Support::Restricted {
                    absorb_send(t, &canonical(&wire));
                } else {
                    t.append_values(&wire);
                }
                t.check_public_grind(bits, nonce.map(u64::from)).unwrap();
                draw(t, support)
            })
            .collect::<Vec<_>>()
    };
    let (slots, field) = (layout.equation_slots(), Support::Field);
    let price = |loss| draw_bits::<T>(loss).unwrap();
    grind(t, &mut stream, price(layout.outer_draw_loss()));
    let _ = (1..layout.log_slots() + slots)
        .map(|_| draw(t, field))
        .count();
    let outer = layout.zerocheck_rounds().unwrap_or(0);
    let _ = rounds(t, &mut stream, (outer, field, price(OUTER_DEGREE)));
    send(t, &mut stream, 3 * slots);
    grind(t, &mut stream, price(1));
    let _ = (0..3 * slots).map(|_| draw(t, field)).count();
    let _ = rounds(
        t,
        &mut stream,
        (layout.log_bits(), field, price(INNER_DEGREE)),
    );
    send(t, &mut stream, 1);
    absorb_tag(t, "prime-residual");
    let restricted = (
        Support::Restricted,
        Support::Restricted.bits(fq, RESIDUAL_LOSS),
    );
    let rho = rounds(
        t,
        &mut stream,
        (RESIDUAL_ROUNDS, restricted.0, restricted.1.unwrap()),
    );
    absorb_send(t, &canonical(&stream.residues(fq, 2).unwrap()));
    grind(t, &mut stream, field.bits(fq, BATCH_LOSS).unwrap());
    let theta = draw(t, field);
    stream.finish().unwrap();
    (rho, theta)
}

/// The value of the linear form of `terms` on the bit tables of `tables`.
fn claimed(terms: &[TensorTerm], tables: &BitzWitness<'_>, flip: Option<(usize, usize)>) -> F128 {
    let one = F128::from_raw(1);
    let term = |term: &TensorTerm| {
        let words = tables.table(term.table).unwrap();
        let rows = term.rows.len();
        let eq = |j: usize| {
            (term.columns.iter().enumerate())
                .map(|(k, &c)| if j >> k & 1 == 1 { c } else { c + one })
                .product::<F128>()
        };
        (0..rows << term.columns.len())
            .filter(|&s| {
                let bit = words.get(s / 64).is_some_and(|w| w >> (s % 64) & 1 == 1);
                bit != (flip == Some((term.table, s)))
            })
            .map(|s| term.rows[s % rows] * eq(s / rows))
            .sum::<F128>()
    };
    terms.iter().map(term).sum()
}

// keep: (c) an M proof records no row: its bit query equals the clear value
// at its sampled pads, and each of the last inner pad, P_u, the first residual
// pad, P_a and P_b breaks it, whose weights are theta^3 eq(rho, 14) and
// theta^4 eq(rho, 15) for the replayed rho and theta; a send off by one breaks
// it; both transcripts agree after the batch, and the exponent circuit proves
// the batched target from the witness and pad blocks at n = 9 and r_max = 9
// through the committed quotient, with claims that hold on the bits; (e) each
// flipped quotient digit breaks the terminal leaf claim, and k_0 also the
// parity claim; the leaf compiler routes the pad-bit claims, which hold on the
// pads at their J_bits offsets, and the auxiliary claims on the unaligned
// partial tables and the short quotient prove, verify and open through the
// hosted reduction; the split cap and the merged terminal's cap refuse a schedule;
// the recording refuses an omitted
// endpoint, two exchanged sends of equal width and a modulus not below 2^b,
// and the shape refuses each log past MAX_LOG_BITS, E outside 1..=12 and
// r_max of 128.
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
    let shape9 = shape(9);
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
            let events: Vec<_> = shape9.events().collect();
            let ordinals: Vec<_> = (0..events.len() as u64).map(EventOrdinal::new).collect();
            assert!(integer_pads(&fq, &shape(11), &mut session, &ordinals).is_err());
            let pads = integer_pads(&fq, &shape9, &mut session, &ordinals).unwrap();
            let pool = fq.lease_pool(1).unwrap();
            let run = |sent: &[_]| {
                let (mut prover, mut output) = (recorded_fixture(b"zk-prime"), Output::default());
                let proved = prove_masked(
                    &fq,
                    &pool,
                    (&layout, &witness),
                    prover.integer_prover_transcript(),
                    sent,
                    &mut output,
                )
                .unwrap();
                let mut recording = PrimeRecording::new(fq, &shape9).unwrap();
                let body = output.into_bytes();
                let mut stream = Stream::new(&body, 0);
                let mut verifier = recorded_fixture(b"zk-prime");
                let query = verifier
                    .integer_query_stream(&fq, &layout, &mut stream, &mut recording)
                    .unwrap();
                stream.finish().unwrap();
                assert_eq!(query.point, proved.point);
                let batched = recording.batched_target(&query.value).unwrap();
                assert_eq!(recording.finish().unwrap(), []);
                let tensor = query_tensor(&fq, &layout, &query).unwrap().tensor;
                let value = (query.value, proved.value);
                (value, (batched, tensor, body), [prover, verifier])
            };
            let holds = |(row, value): &(AffineRow<_>, _), pads: &[_]| {
                row.evaluate(pads, &[]).unwrap() == *value
            };
            let (honest, (batched, tensor, body), [mut prover, mut verifier]) =
                run(pads.as_slice());
            let [prover, verifier] =
                [&mut prover, &mut verifier].map(|t| t.integer_prover_transcript());
            let draw = |t: &mut _| FieldTranscript::<F128>::challenge(t).unwrap();
            assert_eq!(draw(&mut *prover), draw(&mut *verifier));
            assert!(holds(&honest, &pads));
            let [pa, pb] = shape9.free_cells();
            let u = pa - 2 * RESIDUAL_ROUNDS - 1;
            for pad in [u - 1, u, u + 1, pa, pb] {
                let mut moved = pads.clone();
                moved[pad] = fq.add(moved[pad], fq.one());
                assert!(!holds(&honest, &moved));
            }
            let mut fixture = recorded_fixture(b"zk-prime");
            let (rho, theta) = replayed(&fq, &layout, &body, fixture.integer_prover_transcript());
            let power = |k| (0..k).fold(fq.one(), |x, _| fq.mul(x, theta));
            let cell = |k, cell| fq.mul(power(k), eq_at_index(&fq, &rho, cell));
            assert_eq!(
                [batched.weights[pa], batched.weights[pb]],
                [cell(3, 14), cell(4, 15)]
            );
            let mut shifted = pads.clone();
            shifted[0] = fq.add(shifted[0], fq.one());
            assert!(!holds(&run(shifted.as_slice()).0, &pads));

            let [pad_log, bit_log] = shape9.block_logs();
            let version = BitzVersion::DEFAULT;
            for rows in [(&[8][..], &[10, 10][..]), (&[][..], &[9, 9, 9][..])] {
                let refused = Levels::blocks(9, rows, &shape9, &version);
                assert_eq!(refused, Err(PlanError::NoSchedule));
            }
            let levels = Levels::blocks(9, (&[8], &[9, 9, 9]), &shape9, &version).unwrap();
            let weights = CoefficientTensor::pads(&fq, &batched.weights, &shape9).unwrap();
            let input = PublicInput {
                prime: fq,
                tensor: &tensor,
                target: batched.target,
                levels: &levels,
                pads: Some(&weights),
            };
            let mut bits = vec![0u64; 1 << (pad_log + bit_log - 6)];
            let mut again = streams.session(Role::Single, 0).unwrap();
            let lanes =
                (ordinals.iter().zip(shape9.events())).flat_map(|(&ordinal, (_, lanes))| {
                    let event = again.event(ordinal).unwrap();
                    event.integer_pads(shape9.width(), lanes as u64).unwrap()
                });
            let width = shape9.width().get() as usize;
            let mut j_bits = vec![false; shape9.residues() * width];
            for (i, lane) in lanes.enumerate() {
                for j in (0..8 * lane.len()).filter(|j| lane[j / 8] >> (j % 8) & 1 == 1) {
                    let s = i + (j << pad_log);
                    bits[s / 64] |= 1 << (s % 64);
                    j_bits[i * width + j] = true;
                }
            }
            let root = AuxRoot::planned(&levels, &version).unwrap();
            let source = AuxSource::new(&levels, root.as_ref()).unwrap();
            let x = packed_bits(&layout, &witness).unwrap();
            let tables = BitzWitness::with_pads(&input, (&x, &bits), source.as_ref()).unwrap();
            let rows = tables.rows().unwrap();
            let (commitment, committed) = commit(source.clone().unwrap(), rows, prover).unwrap();
            let opened = commit_session(source, Some(&commitment), verifier).unwrap();
            let proof = exponent::prove(&input, &tables, &mut *prover).unwrap();
            let partials = tables.terminal_partials();
            let claims = binary_jolt_verifier::bitz::exponent::verify(
                &input,
                partials,
                &proof.bytes,
                &mut *verifier,
            )
            .unwrap();
            assert_eq!(partials, []);
            assert_eq!(claims, proof.claims);
            let on_bits =
                |claim: &BitClaim, flip| claimed(&claim.terms, &tables, flip) == claim.value;
            assert!(claims.iter().all(|claim| on_bits(claim, None)));
            let (quotient, digits) = levels.quotient().unwrap();
            for digit in 0..usize::from(digits) {
                let refused = (claims.iter())
                    .filter(|claim| !on_bits(claim, Some((quotient, digit))))
                    .map(|claim| (claim.kind, claim.level));
                let terminal = levels.len() - 1;
                let parity = (digit == 0).then_some((ClaimKind::Parity, terminal));
                let expected = [Some((ClaimKind::LeftLeaf, terminal)), parity];
                assert!(refused.eq(expected.into_iter().flatten()));
            }
            let (mut endpoints, mut read) = (Vec::new(), 0);
            for piece in (compile(&layout, &levels, &claims).unwrap().claims().iter())
                .flat_map(CompiledClaim::pieces)
            {
                let PieceWeight::Auxiliary(terms) = &piece.weight else {
                    continue;
                };
                let value = claimed(terms, &tables, None);
                if piece.class == PieceClass::Pads {
                    let weights = shape9.bit_weights(terms).unwrap().into_iter();
                    let sum = weights
                        .zip(&j_bits)
                        .filter_map(|(w, &bit)| bit.then_some(w));
                    assert_eq!(sum.sum::<F128>(), value);
                    read += 1;
                } else {
                    let terms = terms.clone();
                    endpoints.push(AuxiliaryEndpoint { terms, value });
                }
            }
            assert_eq!(read, 2);
            let member = committed.member(&endpoints, &mut *prover).unwrap();
            let schedule = HostSchedule::standalone(&[member.degrees()]).unwrap();
            let schedule = schedule.into_schedule();
            let (recorded, members) =
                prove_standalone(vec![member], schedule, &mut *prover).unwrap();
            let endpoint: [F128; PARTIALS] = members[0].output_claims[..].try_into().unwrap();
            let (column, row) = members[0].point.split_at(LOG_SHEET_COLUMNS);
            let claim = ColumnsClaim::new(column.to_vec(), row.to_vec(), endpoint);
            let opening = open(committed.into_pending(claim), &mut *prover).unwrap();
            let opened = opened.unwrap();
            let draw = AuxDraw::new(opened.source(), &endpoints, &mut *verifier).unwrap();
            let schedule = HostSchedule::standalone(&[draw.degrees()]).unwrap();
            let schedule = schedule.into_schedule();
            let host = AuxHost {
                draw: &draw,
                index: 0,
            };
            let members = vec![(&host as Member<_>, draw.input_in(&ClearDomain), PARTIALS)];
            let hosted = HostedOnly::new("pad-block", &schedule, members);
            let points =
                (hosted.verify(&mut *verifier, &recorded.proof, endpoint.to_vec())).unwrap();
            let pending = opened.into_pending(&points[0].point, endpoint).unwrap();
            auxiliary::open(pending, &opening, &mut *verifier).unwrap();

            let replay = |events: &[(PiopSend, usize)]| {
                let mut recording = PrimeRecording::new(fq, &shape9).unwrap();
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
