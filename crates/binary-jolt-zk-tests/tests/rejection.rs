//! The first rejection of each wire class of the kind-8 Single.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]

use std::borrow::Cow;
use std::ops::Range;
use std::sync::Mutex;

use binary_jolt_arith::Configuration;
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::transparent::TransparentBits;
use binary_jolt_prover::prover::{self, wire_log::capture};
use binary_jolt_prover::test_programs::{
    asm, program_words_fixture_advised, program_words_fixture_with_facts, Program,
};
use binary_jolt_verifier::admission::descriptor::{ContinuationScope, RegistrationDescriptor};
use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
use binary_jolt_verifier::advice::AdvicePolicy;
use binary_jolt_verifier::error::{BinaryJoltVerifierError as Error, ProofDecodeError};
use binary_jolt_verifier::format::FormatError;
use binary_jolt_verifier::grinding::GrindingError;
use binary_jolt_verifier::key::ProgramKey;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::verifier::{self as clear, ByteAdmission, Single, VerifyRequest};
use binary_jolt_verifier::whir::error::WhirError;
use binary_jolt_zk_common::{EventId, Message, Sends, F128};
use binary_jolt_zk_prover::{prove_changed, Seed, ZkDriver};
use binary_jolt_zk_verifier::opening::OpeningError;
use binary_jolt_zk_verifier::residual::{Grinds, Site};
use binary_jolt_zk_verifier::{
    verify, Context, EntryError, Front, ResidualError, StaticSlot, ZkBits,
};
use jolt_verifier::error::VerifierError;

const ONE: F128 = F128::from_raw(1);

/// The packing messages that [`zero_traces`] corrected in the last proof.
static CORRECTED: Mutex<Vec<usize>> = Mutex::new(Vec::new());

/// The absolute trace `x + x² + … + x^(2^127)`.
fn trace(x: F128) -> F128 {
    let squares = std::iter::successors(Some(x), |y| Some(*y * *y));
    squares.take(128).fold(F128::from_raw(0), |s, y| s + y)
}

fn traced() -> F128 {
    let bit = (0..128).find(|&b| trace(F128::from_raw(1 << b)) == ONE);
    F128::from_raw(1 << bit.unwrap())
}

/// A cheating prover's packing messages: each message of trace one moves by
/// an element of trace one, so the packing check passes and only the joint
/// opening is left to reject the false equations.
fn zero_traces(u: &mut [F128]) {
    let mut corrected = CORRECTED.lock().unwrap();
    corrected.clear();
    for (k, u) in u.iter_mut().enumerate() {
        if trace(*u) == ONE {
            *u += traced();
            corrected.push(k);
        }
    }
}

/// Adds one to field `field` of the first send at `at`.
struct Change {
    at: (&'static str, Message, usize),
    field: usize,
    hit: bool,
}

impl Sends<F128> for &mut Change {
    fn send<'f>(&mut self, event: &EventId<'_>, fields: &'f [F128]) -> Cow<'f, [F128]> {
        let (stage, message, occurrence) = self.at;
        let at = (event.stage, event.message, event.occurrence);
        if self.hit || at != (stage, message, occurrence) {
            return Cow::Borrowed(fields);
        }
        self.hit = true;
        let mut changed = fields.to_vec();
        changed[self.field] += ONE;
        Cow::Owned(changed)
    }
}

/// The first rejection that a case expects, on the route it takes.
enum Expect {
    Zk(Box<dyn Fn(&EntryError) -> bool>),
    Clear(fn(&Error) -> bool),
}

fn wire(at: usize, error: ProofDecodeError) -> Expect {
    Expect::Zk(Box::new(move |e| {
        matches!(e, EntryError::Verifier(Error::Wire { at: got, error: got_error })
            if (*got, got_error) == (at, &error))
    }))
}

/// The WHIR error of a rejected private opening.
fn whir(error: &EntryError) -> Option<&WhirError> {
    let EntryError::Verifier(Error::Opening(source)) = error else {
        return None;
    };
    source.downcast_ref()
}

// keep: (e) each wire class of a kind-8 Single fails at its first check:
// decoding, a grind and dispatch on changed bytes, and for each class of send
// that a prover changes and then finishes honestly, the packing relation, or
// the joint opening once the prover hides the relation's failure. It takes the
// first seed byte whose proof has positive nonces at the sites it lowers.
#[test]
fn kind_8_wire_classes_fail_at_their_first_check() {
    assert!(
        (0..16).any(wire_classes),
        "no seed byte below 16 has positive nonces"
    );
}

/// Whether the proof under seed `[byte; 32]` has positive nonces at the sites
/// that [`kind_8_wire_classes_fail_at_their_first_check`] lowers; if so, each
/// wire class fails at its first check.
fn wire_classes(byte: u8) -> bool {
    let backend = BinaryJoltBackend::optimized();
    let words = vec![asm::addi(5, 0, 1), asm::jolt_success()];
    let mode = ProgramMode::Public;
    let config = Default::default();
    let fixture = program_words_fixture_with_facts::<TransparentBits>;
    let (statement, plain, witness, _) =
        fixture(Program::ShiftXor, 1, words.clone(), 0, mode, config);
    let cleartext = prover::prove(&plain, &statement, &witness, &backend).unwrap();
    let fixture = program_words_fixture_with_facts::<ZkDriver>;
    let (_, zk, witness, _) = fixture(Program::ShiftXor, 1, words, 0, mode, config);
    let seed = || Seed::new([byte; 32]);
    let prove = || binary_jolt_zk_prover::prove(&zk, &statement, &witness, &backend, seed());
    let (hidden, mut items) = capture(prove);
    let (hidden, items) = (hidden.unwrap(), items.pop().unwrap());
    let verifier = zk.verifier();
    let digest = verifier.admission().selected_row().digest();
    let context = Context::new(verifier, &digest, &statement, AdvicePolicy::Forbid, 0).unwrap();
    verify(&hidden, &context, verifier).unwrap();

    let item = |label: &str, kind: &str| {
        let item = items.iter().find(|i| i.label == label && i.kind == kind);
        item.unwrap().range.clone()
    };
    let (residual, opening) = (item("binary-residual", "bytes"), item("opening", "bytes"));
    let header = binary_jolt_zk_verifier::inspect(&hidden, &context).unwrap();
    let shape = (header.log_T, header.log_K_ram);
    let front = Front::new(verifier, &statement, shape, header.reservations.clone()).unwrap();
    let plan = front.plan().unwrap();
    assert!(Grinds::of(plan.shape()).unwrap().rho.is_some());
    let rho = residual.start + 16 * plan.layout().unwrap().auxiliary.len();
    let nonce = |at: Range<usize>| u64::from_le_bytes(hidden[at].try_into().unwrap());
    let cells = opening.start..opening.start + 8;
    let sites = [
        item("spartan.f2", "nonce"),
        item("memory.value", "nonce"),
        rho..rho + 8,
        cells.clone(),
    ];
    if sites.into_iter().any(|at| nonce(at) == 0) {
        return false;
    }
    // The four nonce cases below clear a set bit of the winning nonce. The
    // prover took the least passing nonce, so the smaller candidate fails.
    let lower = |nonce: u64| {
        assert_ne!(nonce, 0, "a zero winning nonce has no smaller candidate");
        nonce & (nonce - 1)
    };
    let flip = |at: usize| {
        let mut bytes = hidden.clone();
        bytes[at] ^= 1;
        bytes
    };
    let clear = |at: Range<usize>| {
        let mut bytes = hidden.clone();
        let nonce = u64::from_le_bytes(bytes[at.clone()].try_into().unwrap());
        bytes[at].copy_from_slice(&lower(nonce).to_le_bytes());
        bytes
    };
    let stage = item("spartan.outer", "fields").start;
    let (residual_start, end) = (residual.start, hidden.len());
    let bytes: [(&str, Vec<u8>, Expect); 10] = [
        (
            "a truncated stage vector",
            hidden[..stage + 8].to_vec(),
            wire(stage, ProofDecodeError::Truncated),
        ),
        (
            "a truncated residual vector",
            hidden[..residual_start + 8].to_vec(),
            wire(residual_start, ProofDecodeError::Truncated),
        ),
        (
            "trailing data",
            [&hidden[..], &[0]].concat(),
            wire(end, ProofDecodeError::TrailingBytes),
        ),
        (
            "the batch nonce of spartan.outer",
            clear(item("spartan.f2", "nonce")),
            Expect::Zk(Box::new(|e| {
                matches!(e, EntryError::Verifier(Error::Batch { batch: "spartan.outer", source })
                    if matches!(**source, Error::Grinding(GrindingError::PredicateFailed { site: 0 })))
            })),
        ),
        (
            "a stage round nonce",
            clear(item("memory.value", "nonce")),
            Expect::Zk(Box::new(|e| {
                matches!(e, EntryError::Verifier(Error::Batch { batch: "memory.value", source })
                    if matches!(&**source, Error::Verifier(VerifierError::StageClaimSumcheckFailed { stage, reason })
                        if stage == "memory.value" && reason == "round 0: proof of work rejected"))
            })),
        ),
        (
            "the residual nonce at rho",
            clear(rho..rho + 8),
            Expect::Zk(Box::new(|e| {
                matches!(e, EntryError::Residual(ResidualError::Grind(Site::Rho)))
            })),
        ),
        (
            "the finalizer nonce of the cells",
            clear(cells),
            Expect::Zk(Box::new(|e| {
                matches!(e, EntryError::Opening(OpeningError::Grind))
            })),
        ),
        (
            "a clear proof on the ZK route",
            cleartext,
            Expect::Zk(Box::new(|e| {
                matches!(
                    e,
                    EntryError::Verifier(Error::ProofDecode(ProofDecodeError::Format(
                        FormatError::DisallowedKind(2)
                    )))
                )
            })),
        ),
        (
            "a kind-8 proof on the clear route",
            hidden.clone(),
            Expect::Clear(|e| {
                matches!(
                    e,
                    Error::ProofDecode(ProofDecodeError::Format(FormatError::DisallowedKind(8)))
                )
            }),
        ),
        // Level 0's query answers start after the packing section and its
        // first WHIR rounds; no transcript draw follows a Merkle path byte.
        (
            "the opening proof",
            flip(opening.start + 20_000),
            Expect::Zk(Box::new(|e| {
                matches!(whir(e), Some(WhirError::MerkleAuthentication { level: 0 }))
            })),
        ),
    ];
    for (class, bytes, expect) in bytes {
        match expect {
            Expect::Zk(expected) => {
                let error = verify(&bytes, &context, verifier).unwrap_err();
                assert!(expected(&error), "{class}: {error:?}");
            }
            Expect::Clear(expected) => {
                let admission = ByteAdmission::Execution;
                let request = VerifyRequest::bytes(
                    plain.verifier(),
                    &statement,
                    &bytes,
                    admission,
                    Single::default(),
                );
                let error = clear::verify(request).unwrap_err();
                assert!(expected(&error), "{class}: {error:?}");
            }
        }
    }

    let sends: [(&str, (&'static str, Message, usize), usize); 10] = [
        ("a stage round", ("spartan.outer", Message::Round, 0), 0),
        (
            "a stage output claim",
            ("memory.value", Message::Output, 0),
            0,
        ),
        (
            "a stage endpoint",
            ("memory.endpoint", Message::Input, 0),
            0,
        ),
        ("the lookup round", ("memory.lookup", Message::Round, 0), 0),
        ("an intermediate", ("intermediates", Message::Input, 0), 0),
        ("the mask sum", ("binary-residual", Message::Input, 0), 0),
        (
            "a residual coefficient",
            ("binary-residual", Message::Round, 0),
            1,
        ),
        ("the endpoint a", ("binary-residual", Message::Output, 0), 0),
        ("the endpoint b", ("binary-residual", Message::Output, 0), 1),
        ("the endpoint c", ("binary-residual", Message::Output, 0), 2),
    ];
    // The finalizer's two positive nonces precede the packing messages.
    let u = opening.start + 16;
    for (class, at, field) in sends {
        let mut change = Change {
            at,
            field,
            hit: false,
        };
        let changes = (&mut change, zero_traces as fn(&mut [F128]));
        let secret = (seed(), None);
        let joint = prove_changed(&zk, &statement, &witness, &backend, secret, changes);
        let joint = joint.unwrap();
        assert!(change.hit, "{class}");
        let error = verify(&joint, &context, verifier).unwrap_err();
        let joint_opening = matches!(whir(&error), Some(WhirError::ClosingIdentityMismatch));
        assert!(joint_opening, "{class}: {error:?}");
        let corrected = CORRECTED.lock().unwrap().clone();
        let mut relation = joint;
        for &k in &corrected {
            let field = &mut relation[u + 16 * k..u + 16 * (k + 1)];
            let honest = F128::from_raw(u128::from_le_bytes((*field).try_into().unwrap()));
            field.copy_from_slice(&(honest + traced()).to_raw().to_le_bytes());
        }
        let error = verify(&relation, &context, verifier).unwrap_err();
        let first =
            matches!(error, EntryError::Opening(OpeningError::Trace(k)) if k == corrected[0]);
        assert!(first, "{class}: {error:?}");
    }
    true
}

// keep: (e) an advised kind-8 Single verifies at each aligned advice capacity, its
// key round-trips under convention 1 and is refused under 0, where each message
// starts does not depend on the advice length below the cap, and a changed advice
// claim, which only the advice source of the joint opening binds, fails there.
#[test]
fn advised_kind_8_hides_the_advice_length_and_opens_the_advice() {
    let backend = BinaryJoltBackend::optimized();
    let (mode, configuration) = (ProgramMode::Committed, Configuration::RV64I);
    let fixture = Admission::fixture::<ZkBits>(configuration, mode);
    let admit = |capacity| {
        let mut fields = fixture.selected_row().fields().clone();
        fields.continuation_scope = ContinuationScope::SingleAdvised;
        fields.statement_caps.advice_bytes_max = capacity;
        let row = RegistrationDescriptor::from_fields_unchecked(fields).encode();
        Admission::admit(DescriptorPolicy::experimental(), &row).unwrap()
    };
    let words = [vec![asm::addi(5, 0, 1); 15], vec![asm::jolt_success()]].concat();
    let prove = |admission: &Admission, advice: &[u8], change: &mut Change| {
        let program = (Program::ShiftXor, 4);
        let (statement, zk, witness, _) = program_words_fixture_advised::<ZkDriver>(
            program,
            words.clone(),
            (mode, configuration),
            (admission, advice),
        );
        let secret = (Seed::new([7; 32]), Some(advice));
        let changes = (change, zero_traces as fn(&mut [F128]));
        let run = || prove_changed(&zk, &statement, &witness, &backend, secret, changes);
        let (proof, mut items) = capture(run);
        let verifier = zk.verifier();
        let digest = verifier.admission().selected_row().digest();
        let context = Context::new(verifier, &digest, &statement, AdvicePolicy::Require, 1);
        let verified = verify(&proof.unwrap(), &context.unwrap(), verifier);
        let items = items.pop().unwrap().into_iter();
        let starts = items.map(|item| (item.label, item.range.start));
        (verified, starts.collect::<Vec<_>>(), zk)
    };
    // The advice reduction sends its columns once, so this change never hits.
    let honest = || Change {
        at: ("advice.reduction", Message::Output, 1),
        field: 0,
        hit: false,
    };
    for capacity in [8, 16, 32, 64, 128, 256] {
        let advice = vec![3; capacity.min(5)];
        let (verified, ..) = prove(&admit(capacity as u64), &advice, &mut honest());
        assert!(verified.is_ok(), "{capacity}: {verified:?}");
    }
    let admission = admit(1 << 12);
    let (short, long) = (
        prove(&admission, &[3; 5], &mut honest()),
        prove(&admission, &[9; 3000], &mut honest()),
    );
    short.0.unwrap();
    long.0.unwrap();
    assert_eq!(short.1, long.1);
    let key = short.2.verifier().key().unwrap();
    let (digest, bytes) = (admission.selected_row().digest(), key.to_bytes());
    let read =
        |bytes: &[u8]| ProgramKey::<ZkBits>::from_bytes_descriptor(&(), digest, bytes, &admission);
    assert_eq!(read(&bytes).unwrap().to_bytes(), bytes);
    let slot = [&[1, 0xff, StaticSlot::SET][..], &key.static_key().root].concat();
    let at = bytes.windows(35).position(|w| w == slot).unwrap();
    let mut bare = bytes.clone();
    bare[at] = 0;
    assert!(read(&bare).is_err());
    let mut change = Change {
        at: ("advice.reduction", Message::Output, 0),
        ..honest()
    };
    let (error, ..) = prove(&admission, &[3; 5], &mut change);
    assert!(change.hit);
    let error = error.unwrap_err();
    let joint_opening = matches!(whir(&error), Some(WhirError::ClosingIdentityMismatch));
    assert!(joint_opening, "{error:?}");
}
