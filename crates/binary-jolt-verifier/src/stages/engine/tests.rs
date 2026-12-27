#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "tests assert successful setup"
)]

use super::*;
use crate::proof::stream::Stream;
use crate::stages::memory::image::verify::Inputs;
use crate::stages::memory::image::{
    ImageInitEval, MemoryImageBatchInputPoints, MemoryImageBatchSumchecks,
};
use crate::transcript::{recorded_fixture, BinaryJoltVerifierTranscript, RecordedTranscript};
use binary_jolt_arith::SHEET_COLUMNS;
use binary_jolt_transcript::sumcheck::BinaryDegreeSchedule;
use binary_jolt_transcript::LaneKeccak;
use jolt_field::{One, Zero};
use jolt_poly::CompressedPoly;
use jolt_sumcheck::round_pow_bits;
use jolt_transcript::Transcript;
use std::cell::Cell;

/// One native member over one round, sharing it with one hosted member.
struct Toy<'c> {
    window: usize,
    extra_term: bool,
    terminal_ran: &'c Cell<bool>,
    hosted_rounds: &'static [usize],
}

struct Member<'c>(&'c Cell<bool>, &'static [usize]);

impl<D: StageDomain> Hosted<D, D::Value, Vec<D::Value>> for Member<'_> {
    fn degrees(&self) -> &[usize] {
        self.1
    }

    fn input(&self, _: &D::Value, domain: &mut D) -> Read<D::Value> {
        Ok(domain.constant(F128::zero()))
    }

    fn terminal(
        &self,
        _: &Vec<D::Value>,
        _: &[F128],
        domain: &mut D,
    ) -> Read<Option<Sum<D::Value>>> {
        self.0.set(true);
        Ok(Some(Sum::new(domain.constant(F128::zero()))))
    }
}

impl<D: StageDomain> Batch<D> for Toy<'_> {
    const STAGE: &'static str = "toy";
    type Inputs = D::Value;
    type Points = ();
    type Outputs = Vec<D::Value>;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        let mut prelude = BatchPrelude::try_new_scheduled(
            vec![geometry(vec![(0, 1)])],
            DegreeSchedule::binary_uniform(1, 1),
        )
        .unwrap();
        prelude.members[0].windows[0].0 = self.window;
        Ok(prelude)
    }

    fn parts(&self) -> Read<(Part, Part)> {
        let sent = Part {
            reads: vec![1],
            events: vec![(Action::Send, 1)],
        };
        Ok((sent.clone(), sent))
    }

    fn hosted(&self) -> Read<Members<'_, Self, D>> {
        Ok(vec![Box::new(Member(
            self.terminal_ran,
            self.hosted_rounds,
        ))])
    }

    fn inputs<E: Evidence<D>>(&self, wire: &mut Wire<'_, D, E>) -> Read<(D::Value, Vec<D::Value>)> {
        let _ = wire.read(1)?;
        let [claim] = wire.decode_array()?;
        Ok((claim.clone(), vec![claim]))
    }

    fn points(&self, _: &[F128]) -> Read<()> {
        Ok(())
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        _: &D::Value,
        (): &(),
    ) -> Read<Vec<D::Value>> {
        let _ = wire.read(1)?;
        wire.decode(1)
    }

    fn native_terminal(
        &self,
        outputs: &Vec<D::Value>,
        (): &(),
        _: &mut D,
    ) -> Read<Vec<Sum<D::Value>>> {
        let terms = 1 + usize::from(self.extra_term);
        Ok((0..terms).map(|_| Sum::new(outputs[0].clone())).collect())
    }
}

/// Serves its fields in order and reduces the rounds to the claim at the zero
/// point, or to the stated value at the point with every coordinate `r`.
struct Scripted {
    transcript: RecordedTranscript,
    fields: Vec<F128>,
    reduced: Option<(F128, F128)>,
}

impl Evidence<ClearDomain> for Scripted {
    type Transcript = RecordedTranscript;

    fn transcript(&mut self) -> &mut RecordedTranscript {
        &mut self.transcript
    }

    fn fields(&mut self, width: usize, fields: &mut Vec<F128>) -> Read<()> {
        fields.extend(self.fields.drain(..width));
        Ok(())
    }

    fn rounds(
        &mut self,
        _: &'static str,
        schedule: &DegreeSchedule,
        claim: F128,
        _: &mut ClearDomain,
    ) -> Read<(Vec<F128>, F128)> {
        let (r, value) = self.reduced.unwrap_or((F128::zero(), claim));
        Ok((vec![r; schedule.num_rounds()], value))
    }
}

type Verifier = BinaryJoltVerifierTranscript<'static>;

fn image() -> Inputs {
    let relation =
        ImageInitEval::new(vec![F128::from_raw(3); 6], vec![F128::from_raw(5); 6], 0, 2).unwrap();
    Inputs {
        points: MemoryImageBatchInputPoints {
            image_init_eval: relation.input_points(),
        },
        batch: MemoryImageBatchSumchecks {
            image_init_eval: relation,
        },
    }
}

/// Zero rounds of the image schedule's widths, with a zero nonce wherever a
/// round grinds.
fn image_rounds(inputs: &Inputs) -> CompressedSumcheckProof<F128> {
    let prelude = <Inputs as Batch<ClearDomain>>::prelude(inputs).unwrap();
    let mut proof = CompressedSumcheckProof {
        round_polynomials: Vec::new(),
        pow_nonces: Vec::new(),
    };
    for width in prelude.degree_schedule().degrees() {
        let coefficients = vec![F128::zero(); width];
        proof
            .round_polynomials
            .push(CompressedPoly::new(coefficients));
        if round_pow_bits::<F128, Verifier>(width).unwrap() > 0 {
            proof.pow_nonces.push(0);
        }
    }
    proof
}

fn verify_image(transcript: &mut Verifier) -> Read<()> {
    let inputs = image();
    let rounds = image_rounds(&inputs);
    let fields = vec![F128::zero(); 1 + SHEET_COLUMNS];
    let mut evidence = Decoded::new("MemoryImageBatch", transcript, &rounds, fields);
    let checked = verify(Instance::new(&inputs)?, &mut evidence, &mut ClearDomain);
    checked.map(drop)
}

fn verifier() -> Verifier {
    jolt_transcript::verifier_transcript::<LaneKeccak>(&[7; 32], &0u64, &[])
}

// keep: (b) a native window that overflows the merged schedule fails before any read or bind
#[test]
fn invalid_native_window_leaves_channel_unchanged() {
    for hosted_rounds in [&[1][..], &[1, 1]] {
        let ran = Cell::new(false);
        let toy = Toy {
            window: usize::MAX,
            extra_term: false,
            terminal_ran: &ran,
            hosted_rounds,
        };
        let mut channel = Channel {
            stream: Stream::new(&[0; 32], 48),
            transcript: recorded_fixture(b"native-window"),
        };
        let before = channel.transcript.events().to_vec();
        let result = Instance::new(&toy)
            .and_then(|instance| verify(instance, &mut channel, &mut ClearDomain));
        assert!(matches!(
            result,
            Err(BinaryJoltVerifierError::Verifier(
                VerifierError::StageClaimSumcheckFailed { .. }
            ))
        ));
        assert_eq!(channel.stream.position(), 48);
        assert_eq!(channel.transcript.events(), before);
    }
}

// keep: (e) one native term too many fails the weight split before any hosted terminal runs
#[test]
fn an_extra_native_term_fails_before_the_hosted_terminals() {
    let ran = Cell::new(false);
    let toy = Toy {
        window: 0,
        extra_term: true,
        terminal_ran: &ran,
        hosted_rounds: &[1],
    };
    let mut evidence = Scripted {
        transcript: recorded_fixture(b"weight-split"),
        fields: vec![F128::zero(); 2],
        reduced: None,
    };
    let result = verify(
        Instance::new(&toy).unwrap(),
        &mut evidence,
        &mut ClearDomain,
    );
    assert!(matches!(
        result,
        Err(BinaryJoltVerifierError::Verifier(
            VerifierError::StageClaimSumcheckFailed { reason, .. }
        )) if reason == "final-claim terms do not match the batch members"
    ));
    assert!(!ran.get());
}

// keep: (e) a structured proof whose transcript refuses the coefficient draw is rejected by the transcript
#[test]
fn structured_refused_draw_is_transcript_rejected() {
    let mut transcript = verifier();
    assert!(transcript.check_public_grind(1, None).is_err());
    assert!(matches!(
        verify_image(&mut transcript),
        Err(BinaryJoltVerifierError::Verifier(
            VerifierError::TranscriptRejected
        ))
    ));
}

// keep: (e) admitted structured rounds that fail replay keep the upstream reduction error, which `batch_label` maps to the stage
#[test]
fn structured_replay_failure_is_the_reduction_error() {
    assert!(matches!(
        verify_image(&mut verifier()),
        Err(BinaryJoltVerifierError::Verifier(VerifierError::StageClaimSumcheckFailed {
            stage,
            reason,
        })) if stage == "memory.image" && reason == "round 0: proof of work rejected"
    ));
}

// keep: (e) a standalone check rejects a schedule of the wrong degree or length before it absorbs a claim
#[test]
fn standalone_rejects_bad_schedules_before_absorbing_claims() {
    let ran = Cell::new(false);
    let member = Member(&ran, &[2]);
    let mut transcript = recorded_fixture(b"standalone");
    let proof = CompressedSumcheckProof::default();
    let verify = |(rounds, degree), transcript: &mut _| {
        let rounds = DegreeSchedule::binary_uniform(rounds, degree);
        let batch = HostedOnly::new("test", &rounds, vec![(&member as _, F128::zero(), 0)]);
        batch.verify(transcript, &proof, Vec::new())
    };
    for shape in [(1, 1), (0, 2), (2, 2)] {
        assert!(matches!(
            verify(shape, &mut transcript),
            Err(BinaryJoltVerifierError::Verifier(VerifierError::StageClaimSumcheckFailed { reason, .. }))
                if reason == "the round schedule does not match the members"
        ));
    }
    assert!(verify((1, 2), &mut transcript).is_err());
    assert_eq!(transcript.events(), []);
}

/// A member over the stated rounds whose final claim is `value`, or which defers it.
struct Fixed(F128, bool, &'static [usize]);

impl Hosted<ClearDomain, F128, Vec<F128>> for Fixed {
    fn degrees(&self) -> &[usize] {
        self.2
    }

    fn input(&self, claim: &F128, _: &mut ClearDomain) -> Read<F128> {
        Ok(*claim)
    }

    fn terminal(&self, _: &Vec<F128>, _: &[F128], _: &mut ClearDomain) -> Read<Option<Sum<F128>>> {
        Ok((!self.1).then(|| Sum::new(self.0)))
    }
}

// keep: (e) a deferring scalar's residual is the reduced value less the other
// weighted terms, also where its idle factor `1 - r` makes its weight zero; a
// false term of another member moves it, and a second deferral is rejected
#[test]
fn a_deferring_member_receives_its_weighted_share_as_residual() {
    let (a, b, value) = (
        F128::from_raw(0xabc),
        F128::from_raw(0xdef),
        F128::from_raw(0x123),
    );
    let rounds = HostSchedule::standalone(&[&[1], &[]])
        .unwrap()
        .into_schedule();
    let check = |first: &Fixed, second: &Fixed| {
        let members = vec![(first as _, a, 0), (second as _, b, 0)];
        let batch = HostedOnly::new("test", &rounds, members);
        let mut evidence = Scripted {
            transcript: recorded_fixture(b"defer"),
            fields: Vec::new(),
            reduced: Some((F128::one(), value)),
        };
        let checked = verify(Instance::new(&batch)?, &mut evidence, &mut ClearDomain)?;
        Ok::<_, BinaryJoltVerifierError>(checked.endpoints)
    };
    let endpoints = check(&Fixed(a, false, &[1]), &Fixed(b, true, &[])).unwrap();
    assert_eq!(endpoints[0].point, [F128::one()]);
    assert_eq!(endpoints[0].residual, None);
    assert_eq!(endpoints[1].weight, F128::zero());
    assert_eq!(endpoints[1].residual, Some(value - endpoints[0].weight * a));
    let moved = check(&Fixed(a + F128::one(), false, &[1]), &Fixed(b, true, &[])).unwrap();
    assert_ne!(moved[1].residual, endpoints[1].residual);
    assert!(check(&Fixed(a, true, &[1]), &Fixed(b, true, &[])).is_err());
}

// keep: (c) a scalar beside a 255-round member idles through every round, and beside a
// 256-round member too unless the padding exponent is refused
#[test]
fn a_scalar_idles_through_up_to_256_rounds() {
    static ONES: [usize; 256] = [1; 256];
    let zero = F128::zero();
    for n in [255, 256] {
        let (long, scalar) = (Fixed(zero, false, &ONES[..n]), Fixed(zero, false, &[]));
        let rounds = DegreeSchedule::binary_uniform(n, 1);
        let members = vec![(&long as _, zero, 0), (&scalar as _, zero, 0)];
        let batch = HostedOnly::new("test", &rounds, members);
        let offsets = Instance::new(&batch).map(|instance| instance.member_offsets);
        let refused = |error| n == 256 && format!("{error:?}").contains("padding exponent 256");
        assert!(offsets.map_or_else(refused, |offsets| offsets == [0, n]));
    }
}

/// A member over zero variables, such as a single-record family's, takes no round:
/// the schedule is the other members' and its window starts after the last round.
// keep: (d) scalar members add no encoded rounds
#[test]
fn a_member_over_zero_variables_has_no_rounds() {
    let schedule = HostSchedule::new(&[(3, 2); 3], &[&[], &[2, 5, 1, 1, 4]]).unwrap();
    let alone = HostSchedule::new(&[(3, 2); 3], &[&[2, 5, 1, 1, 4]]).unwrap();
    assert_eq!(schedule.degrees(), alone.degrees());
    assert_eq!(schedule.member_offsets().collect::<Vec<_>>(), [5, 0]);
    let scalar = HostSchedule::new(&[(3, 2); 3], &[&[]]).unwrap();
    assert_eq!(scalar.degrees(), [3, 3, 3]);
    assert_eq!(scalar.member_offsets().collect::<Vec<_>>(), [3]);
}

// keep: (e) rejects zero degrees and empty native batches
#[test]
fn zero_degrees_and_empty_native_batches_are_refused() {
    assert!(HostSchedule::new(&[(3, 2); 3], &[&[2, 0]]).is_err());
    assert!(HostSchedule::new(&[], &[&[2]]).is_err());
}
