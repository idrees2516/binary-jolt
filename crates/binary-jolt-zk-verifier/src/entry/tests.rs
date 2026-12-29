#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic fails the test, and the fixture offsets lie inside the header"
)]

use super::instance::{push_raw, Inputs};
use super::{inspect, session, session_id, AdvisedHeader, Context, EntryError, Frame, Header};
use crate::run::{boundary_instance, Chunk, Cut, Halt, Identity, Pair, Roots, Run};
use binary_jolt_arith::family::capacity::{RecordType, Reservation, Reservations};
use binary_jolt_arith::{
    Addon, Bytecode, BytecodeRow, Configuration, Layout, Variant, INSTRUCTION_BYTES,
};
use binary_jolt_verifier::transcript::{
    BinaryJoltVerifierTranscript, Digest256, PayloadBuffer, Session, SessionTranscript,
};
use binary_jolt_verifier::FieldTranscript;
use binary_jolt_verifier::{
    admission::{
        descriptor::{
            rows, ContinuationScope, DescriptorFields, DescriptorPolicy, DomainError,
            RegistrationDescriptor,
        },
        Admission,
    },
    advice::{AdviceError, AdvicePolicy, AdviceRegion, AdvisedExecutionError},
    continuation::Continuation,
    error::{BinaryJoltVerifierError, ProofDecodeError},
    format::{FormatError, ProofKind},
    hash_suite::HashSuite,
    key::{FamilyEntry, ProgramMetadata},
    preprocessing::VerifierPreprocessing,
    program::PublicProgram,
    snapshot::SnapshotIdentity,
    statement::Statement,
    whir::WhirBits,
};
use binary_jolt_zk_common::{CutObject, Role, Side, F128};
use common::{
    constants::RAM_START_ADDRESS,
    jolt_device::{JoltDevice, MemoryConfig},
};
use sha2::{Digest, Sha256};
use ContinuationScope::{SingleAdvised, SingleOnly};

const LOG_T: u8 = 12;
/// A RAM of 256 words holds the knobs' I/O region and the program image above it.
const LOG_K_RAM: u8 = 8;
const FRAME: Frame = Frame {
    component_set: 200,
    answers: 2,
};

fn row(
    scope: ContinuationScope,
    edit: impl FnOnce(&mut DescriptorFields),
) -> RegistrationDescriptor {
    row_of(
        Configuration::RV64I.with(Addon::M).with(Addon::Xbigint),
        scope,
        edit,
    )
}

fn row_of(
    configuration: Configuration,
    scope: ContinuationScope,
    edit: impl FnOnce(&mut DescriptorFields),
) -> RegistrationDescriptor {
    let mut fields = rows::fixture(configuration, 2).unwrap().fields().clone();
    fields.commitment_backend = 3;
    fields.parameter_set = 128;
    fields.continuation_scope = scope;
    fields.statement_caps.advice_bytes_max = 256;
    fields.statement_caps.chunk_count_max = 4;
    edit(&mut fields);
    RegistrationDescriptor::from_fields_unchecked(fields)
}

/// The spec's offset fixture: reservations for IDs 6 and 19, then on an
/// advised row the advice fields with two answers.
fn header(row: &RegistrationDescriptor) -> Vec<u8> {
    let mut out = Vec::new();
    ProofKind::ZkExecution.write(&mut out);
    out.extend(row.digest().0);
    out.extend([LOG_T, LOG_K_RAM]);
    out.extend([2, 6, 1, 0, 0, 0, 19, 1, 0, 0, 0]);
    if row.fields().continuation_scope == SingleAdvised {
        out.extend(1u32.to_le_bytes());
        out.extend([0x22; 32]);
        out.extend(256u64.to_le_bytes());
        out.extend([0x44; 16]);
        out.extend([0xff, FRAME.component_set]);
        out.extend([0x55; 64]);
    }
    out.extend([0x77; 16]);
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

/// Bytes, row, a change to the trusted inputs, and the expected error.
type Case<'a> = (&'a [u8], &'a RegistrationDescriptor, fn(&mut Knobs), String);

/// The trusted inputs that each case may change.
struct Knobs {
    n_max: u8,
    advice: Option<Frame>,
    policy: AdvicePolicy,
    horizon_max: u32,
    statement: Statement,
}

impl Default for Knobs {
    fn default() -> Self {
        let device = JoltDevice::new(&MemoryConfig {
            max_input_size: 0,
            max_trusted_advice_size: 0,
            max_untrusted_advice_size: 256,
            max_output_size: 16,
            stack_size: 8,
            heap_size: 512,
            program_size: Some(8),
        });
        Self {
            n_max: 32,
            advice: Some(FRAME),
            policy: AdvicePolicy::Permit,
            horizon_max: 4,
            statement: Statement {
                continuation: None,
                device,
            },
        }
    }
}

/// A public RV64I program of one no-op row at the RAM start, under the
/// statement's layout.
fn program(statement: &Statement) -> PublicProgram {
    let lowest = statement.device.memory_layout.get_lowest_address();
    let layout =
        Layout::new_with_configuration(4, LOG_K_RAM.into(), lowest, Configuration::RV64I).unwrap();
    let noop = BytecodeRow {
        variant: Some(Variant::NOOP),
        pc: RAM_START_ADDRESS,
        fall_through_pc: RAM_START_ADDRESS + INSTRUCTION_BYTES,
        pc_plus_imm: RAM_START_ADDRESS,
        ..BytecodeRow::default()
    };
    let bytecode = Bytecode::with_rows_for_test(vec![noop], &layout);
    PublicProgram::new(&bytecode, Vec::new(), RAM_START_ADDRESS).unwrap()
}

fn with_context<T>(
    row: &RegistrationDescriptor,
    knobs: &Knobs,
    check: impl FnOnce(&Context<'_>) -> T,
) -> T {
    let program = program(&knobs.statement);
    let mut metadata = ProgramMetadata {
        families: FamilyEntry::of(row.fields().configuration),
        ..program.metadata().clone()
    };
    for family in &mut metadata.families {
        family.n_max = knobs.n_max;
    }
    check(&Context {
        row,
        metadata: &metadata,
        program: program.digest(),
        statement: &knobs.statement,
        policy: knobs.policy,
        horizon_max: knobs.horizon_max,
        advice: knobs.advice,
    })
}

fn run<'a>(
    bytes: &'a [u8],
    row: &RegistrationDescriptor,
    knobs: &Knobs,
) -> Result<Header<'a>, EntryError> {
    with_context(row, knobs, |context| inspect(bytes, context))
}

fn failure<T>(result: Result<T, EntryError>) -> String {
    format!("{:?}", result.err().unwrap())
}

fn of(error: impl Into<BinaryJoltVerifierError>) -> String {
    format!("{:?}", EntryError::Verifier(error.into()))
}

fn wire(at: usize, error: ProofDecodeError) -> String {
    of(BinaryJoltVerifierError::Wire { at, error })
}

fn invalid(error: DomainError) -> String {
    of(BinaryJoltVerifierError::InvalidHeader(error))
}

// keep: (d) the offset fixture of the formats spec: the body starts at 72 or 200, and a cut anywhere reports truncation at the start of its field
#[test]
fn truncation_reports_the_start_of_each_field() {
    for (scope, body) in [(SingleOnly, 72), (SingleAdvised, 200)] {
        let row = row(scope, |_| {});
        let bytes = header(&row);
        let mut starts = vec![0, 4, 8, 9, 41, 42, 43, 44, 45, 49, 50];
        if scope == SingleAdvised {
            starts.extend([54, 58, 90, 98, 114, 116, 148, 164]);
        }
        starts.extend(if scope == SingleAdvised {
            [180, 196]
        } else {
            [54, 70]
        });
        let header = run(&bytes, &row, &Knobs::default()).unwrap();
        assert_eq!((bytes.len(), header.body_offset), (body, body));
        for end in 0..body {
            let at = starts
                .iter()
                .copied()
                .filter(|&at| at <= end)
                .max()
                .unwrap();
            let cut = run(&bytes[..end], &row, &Knobs::default());
            assert_eq!(failure(cut), wire(at, ProofDecodeError::Truncated), "{end}");
        }
    }
}

// keep: (d) the session probes of the formats spec
#[test]
fn sessions_match_the_spec_probes() {
    let committed = row(SingleOnly, |_| {});
    for (role, id) in [
        (
            Role::AdviceCommit,
            "eeeef29d845b12eebce76578150ceded8ca3e3470d31f69b95f54ed14ea36435",
        ),
        (
            Role::Single,
            "8fa86f78ba1afa7649f0de5c61680f6745ff0d3ddc3c8bc393b4bd52bc696792",
        ),
    ] {
        assert_eq!(hex::encode(session_id(&committed, role).unwrap()), id);
    }
    let row = row(SingleAdvised, |_| {});
    let sessions = run(&header(&row), &row, &Knobs::default())
        .unwrap()
        .sessions;
    assert_eq!(
        (sessions.execution, sessions.advice),
        (
            session_id(&row, Role::Single).unwrap(),
            Some(session_id(&row, Role::AdviceCommit).unwrap())
        )
    );
}

// keep: (e) each malformed field and each bound fails at its own check with its own error, a carried E other than the recomputed one fails as a binding, and a valid header ends in the refusal with the frame's set in both M and J
#[test]
fn each_field_and_bound_has_its_own_rejection() {
    let advised = row(SingleAdvised, |_| {});
    let base = header(&advised);
    let set = |edits: &[(usize, u8)]| {
        let mut bytes = base.clone();
        for &(at, byte) in edits {
            bytes[at] = byte;
        }
        bytes
    };
    let low_ram = row(SingleAdvised, |f| {
        f.sizes.ram_bits &= f.sizes.ram_bits.wrapping_neg();
    });
    let ram = low_ram.fields().sizes.ram_bits.trailing_zeros() as u8;
    let rows = [
        row(SingleAdvised, |f| f.commitment_backend = 1),
        row(SingleAdvised, |f| f.parameter_set = 129),
        row(ContinuationScope::Advised, |_| {}),
        row(SingleAdvised, |f| f.sizes.trace_bits = 1 << 11),
        row(SingleAdvised, |f| f.statement_caps.advice_bytes_max = 128),
    ];
    let parameter_set = || of(DomainError::Context("parameter set"));
    let mut cases = vec![
        (
            set(&[(0, b'X')])[..9].to_vec(),
            &advised,
            of(FormatError::WrongMagic),
        ),
        (
            set(&[(4, 2)])[..9].to_vec(),
            &advised,
            of(FormatError::WrongEpoch {
                expected: 1,
                received: 2,
            }),
        ),
        (
            set(&[(8, 2)])[..9].to_vec(),
            &advised,
            of(FormatError::DisallowedKind(2)),
        ),
        (
            set(&[(9, !base[9])])[..41].to_vec(),
            &advised,
            of(ProofDecodeError::from(DomainError::Context(
                "header registration",
            ))),
        ),
        (
            set(&[(41, 0)])[..44].to_vec(),
            &advised,
            of(ProofDecodeError::Dimensions),
        ),
        (
            set(&[(42, 0)])[..44].to_vec(),
            &advised,
            of(ProofDecodeError::Dimensions),
        ),
        (
            set(&[(43, 69)])[..44].to_vec(),
            &advised,
            invalid(DomainError::Declarations),
        ),
        (
            set(&[(44, 19), (49, 6)]),
            &advised,
            invalid(DomainError::Declarations),
        ),
        (
            set(&[(49, 6)]),
            &advised,
            invalid(DomainError::Declarations),
        ),
        (
            set(&[(44, 0)]),
            &advised,
            invalid(DomainError::Declarations),
        ),
        (
            set(&[(44, 255)]),
            &advised,
            invalid(DomainError::Declarations),
        ),
        (
            set(&[(45, 0)]),
            &advised,
            invalid(DomainError::Declarations),
        ),
        (
            set(&[(46, 0x10), (51, 0x10)]),
            &advised,
            invalid(DomainError::Resource("live cycles")),
        ),
        (
            set(&[(54, 5)])[..90].to_vec(),
            &advised,
            wire(90, ProofDecodeError::Truncated),
        ),
        (set(&[(91, 2)]), &advised, of(AdviceError::Region)),
        (set(&[(114, 0)]), &advised, of(ProofDecodeError::Scheme)),
        (set(&[(115, 7)]), &advised, parameter_set()),
        (
            set(&[(197, 1)]),
            &advised,
            wire(196, ProofDecodeError::ProofShape),
        ),
    ];
    let mut low = header(&low_ram);
    low[42] = ram + 1;
    cases.push((low, &low_ram, invalid(DomainError::Dimension("RAM"))));
    let expected = [
        of(FormatError::DisallowedKind(8)),
        parameter_set(),
        of(DomainError::Context("continuation scope")),
        of(ProofDecodeError::from(DomainError::Dimension("trace"))),
        invalid(DomainError::Resource("untrusted advice")),
    ];
    for (row, error) in rows.iter().zip(expected) {
        cases.push((header(row), row, error));
    }
    for (bytes, row, error) in &cases {
        assert_eq!(&failure(run(bytes, row, &Knobs::default())), error);
    }
    let bare = row(SingleOnly, |f| f.statement_caps.public_io_words_max = 2);
    let first = |k: &mut Knobs| {
        k.statement.continuation = Some(Continuation::First {
            pc_in: 0,
            t_c: 2,
            pc_out: 0,
            r_out: Vec::new(),
            snapshot_out: SnapshotIdentity::new(5, [0; 32], None).unwrap(),
        });
    };
    let wide = set(&[(45, 2), (50, 2)]);
    let horizon = invalid(DomainError::Resource("execution horizon"));
    let knobs: [Case<'_>; 10] = [
        (
            &wide,
            &advised,
            |k| k.n_max = 0,
            invalid(DomainError::Declarations),
        ),
        (
            &base,
            &advised,
            |k| k.advice = None,
            of(DomainError::Context("advice frame")),
        ),
        (&base, &advised, |k| k.horizon_max = 0, horizon.clone()),
        (&set(&[(54, 5)]), &advised, |k| k.horizon_max = 6, horizon),
        (
            &set(&[(54, 0)]),
            &advised,
            |k| k.advice = None,
            of(AdviceError::Encoding),
        ),
        (
            &base[..9],
            &bare,
            first,
            of(DomainError::Context("continuation scope")),
        ),
        (
            &base[..9],
            &bare,
            |k| k.policy = AdvicePolicy::Require,
            of(AdviceError::Required),
        ),
        (
            &base[..9],
            &advised,
            |k| k.policy = AdvicePolicy::Forbid,
            of(AdviceError::Forbidden),
        ),
        (
            &header(&bare),
            &bare,
            |k| k.statement.device.outputs = vec![1],
            invalid(DomainError::Resource("public I/O words")),
        ),
        (
            &header(&bare),
            &bare,
            |k| k.statement.device.inputs = vec![1],
            of(BinaryJoltVerifierError::InputsTooLong),
        ),
    ];
    for (bytes, row, edit, error) in knobs {
        let mut knobs = Knobs::default();
        edit(&mut knobs);
        assert_eq!(failure(run(bytes, row, &knobs)), error);
    }
    with_context(&advised, &Knobs::default(), |context| {
        assert_eq!(
            failure(session(&base, context)),
            of(AdvisedExecutionError::Binding)
        );
        let header = inspect(&base, context).unwrap();
        let inputs = Inputs::single(context, &header);
        let (advice, set) = inputs.advice.unwrap();
        let mut bytes = base.clone();
        bytes[58..90].copy_from_slice(&inputs.common_digest(advice, set).unwrap());
        assert!(session(&bytes, context).is_ok());
        let header = inspect(&bytes, context).unwrap();
        let instance = Inputs::single(context, &header).instance();
        let instance = instance.unwrap().into_bytes();
        let suffix = &instance[instance.len() - 184..];
        let set = words(&[FRAME.component_set.into()]);
        assert_eq!([&suffix[56..64], &suffix[112..120]], [&set[..]; 2]);
    });
}

// keep: (a) a bare public RV64I header with no reservations has the spec's session ID, ends its instance with R || W(0) and opens its session; a RAM below the I/O region and a count above its enabled types fail first, and neither the routed row nor its clear twin has a ZK context under a clear scheme
#[test]
fn bare_rv64i_opens_its_session() {
    let clear = rows::fixture(Configuration::RV64I, 1).unwrap();
    let mut fields = clear.fields().clone();
    fields.commitment_backend = 3;
    fields.parameter_set = 128;
    let row = RegistrationDescriptor::from_fields_unchecked(fields);
    assert_eq!(
        hex::encode(session_id(&row, Role::Single).unwrap()),
        "b3a41f1e34851aa078740d4766282de6dbbdf157943174fc213c4f030f1be159"
    );
    let mut bytes = header(&row);
    drop(bytes.drain(44..54));
    bytes[43] = 0;
    bytes.truncate(60);
    bytes.resize(64, 0);
    with_context(&row, &Knobs::default(), |context| {
        assert!(session(&bytes, context).is_ok());
        let header = inspect(&bytes, context).unwrap();
        let instance = Inputs::single(context, &header).instance().unwrap();
        let r_v = [row.digest().0.to_vec(), words(&[0])].concat();
        assert!(instance.into_bytes().ends_with(&r_v));
        bytes[42] = row.fields().sizes.ram_bits.trailing_zeros() as u8;
        let small = session(&bytes, context);
        assert_eq!(failure(small), of(BinaryJoltVerifierError::IoRangeTooLarge));
        (bytes[42], bytes[43]) = (LOG_K_RAM, 1);
        let count = inspect(&bytes[..44], context);
        assert_eq!(failure(count), invalid(DomainError::Declarations));
    });
    let knobs = Knobs::default();
    let (statement, policy) = (&knobs.statement, knobs.policy);
    for row in [&row, &clear] {
        let admission = Admission::admit(DescriptorPolicy::experimental(), &row.encode()).unwrap();
        let program = program(statement);
        let preprocessing = VerifierPreprocessing::<WhirBits>::public(program, (), &admission);
        let context = Context::new(&preprocessing, &row.digest(), statement, policy, 4);
        let backend = DomainError::Context("commitment backend");
        assert_eq!(context.err(), Some(backend));
    }
}

fn words(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_le_bytes()).collect()
}

/// `Tag(x)` of `specs/zk-formats.md`, written from its formula.
fn tag(x: &str) -> Vec<u8> {
    let mut out = words(&[x.len() as u64 + 18]);
    out.extend(format!("binary-jolt/zk/{x}/v1").bytes());
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

// keep: (d) the spec's independent codec vectors: the bare Single for t = 3 and the advised Single for each t, with E under horizon 4
#[test]
fn single_instance_matches_the_spec_vector() {
    let mut device = JoltDevice::default();
    device.memory_layout.max_untrusted_advice_size = 256;
    let statement = Statement {
        continuation: None,
        device,
    };
    let entry = |id, capacity| Reservation::new(RecordType::from_id(id).unwrap(), capacity);
    let reservations = Reservations::new([entry(6, 1).unwrap(), entry(19, 1).unwrap()]).unwrap();
    let nonce: [u8; 16] = core::array::from_fn(|i| i as u8);
    let inputs = Inputs {
        nonce: &nonce,
        dimensions: [12, 5, 12, 0, 0],
        statement: &statement,
        program: &[0x22; 32],
        registration: [0x11; 32],
        configuration: Configuration::RV64I.with(Addon::M).with(Addon::Xbigint),
        suite: HashSuite::Sha3_256,
        reservations: &reservations,
        convention: 0,
        advice: None,
        chunk: None,
    };
    let placement = "924f820c65392315d53b413f82a9296353a6822d1179abe66fcb8f2e7c3c0c53";
    let mut layout = [0; 18];
    layout[4] = 256;
    let expected = [
        nonce.to_vec(),
        words(&[8, 0, 12, 5, 12, 0, 0]),
        words(&layout),
        words(&[0, 0, 0]),
        vec![0x22; 32],
        words(&[0, 2, 0x106, 0x113]),
        vec![0x11; 32],
        tag("p7"),
        hex::decode(placement).unwrap(),
        tag("bitz/xbigint"),
        words(&[1, 160_000, 3]),
    ];
    assert_eq!(inputs.instance().unwrap().into_bytes(), expected.concat());
    let (head, r) = (expected[..5].concat(), vec![0x11; 32]);
    let m = words(&[1, 2, 1, 128, 5, 0, 256, 1]);
    let mut j = [vec![0x44; 16], words(&[128]), vec![0x55; 32]].concat();
    j.extend([[0x66; 16], [0x77; 16]].concat());
    let region = AdviceRegion::opening_domain().find(|r| r.log_words() == 5);
    let sets = [vec![], vec![6], vec![19], vec![6, 19]];
    let v = [
        "0000000000000000",
        "01000000000000000601000000000000",
        "01000000000000001301000000000000",
        "020000000000000006010000000000001301000000000000",
    ];
    let sha256 = [
        "9c1535ddee450c576636b6a46cc70ae3dcf151a562948696647afc5de17500e5",
        "8eb054b6d371369a11887119a5e818eb2c1e8429184c8420a91a422369feefcf",
        "b1e492ca6fa5b881f626b861d6e80655596550deb2e9cc2ee916c16213742cfa",
        "8b33a0976ba9b60b7a3405501db4d168fdf016a508bb3f705e042f179ef3f041",
    ];
    for (((t, v), hash), ids) in (0..4).zip(v).zip(sha256).zip(sets) {
        let reservations = Reservations::new(ids.iter().map(|&id| entry(id, 1).unwrap())).unwrap();
        let v = hex::decode(v).unwrap();
        let mut common = [&tag("common")[..], &r, &head[32..]].concat();
        common.extend([&v[..], &words(&[1, 1]), &m, &j].concat());
        let e = HashSuite::Sha3_256.digest(&common);
        let advised = AdvisedHeader {
            horizon: 1,
            execution_digest: &e,
            region: region.unwrap(),
            nonce: &[0x44; 16],
            root: &[0x55; 32],
            answers: &j[56..],
        };
        let advice = Some((&advised, 128));
        let inputs = Inputs {
            reservations: &reservations,
            convention: 1,
            advice,
            ..inputs
        };
        let actual = inputs.instance().unwrap().into_bytes();
        assert_eq!(hex::encode(Sha256::digest(&actual)), hash);
        let four = AdvisedHeader {
            horizon: 4,
            ..advised
        };
        let e4 = inputs.common_digest(&four, 128).unwrap();
        let [e3, e4] = [hex::encode(e), hex::encode(e4)];
        assert!(t < 3 || e3 == "c8c34c53c81ce957404b0a3a06fc4e89037b5ef63a43bbd701e09afa6d5868d6");
        assert!(t < 3 || e4 == "07d2d2c8da5d673a4a42c2eaaf01ab6fe0528af98b7286581775ab6ef4d0417d");
    }
}

// keep: (d) the entry fills the instance from the header: the nonce, then V, R and B, with a placement over U != V
#[test]
fn single_instance_reads_the_header() {
    let zbc = Configuration::RV64I
        .with(Addon::M)
        .with(Addon::Xbigint)
        .with(Addon::Zbc);
    let row = row_of(zbc, SingleOnly, |_| {});
    let mut bytes = header(&row);
    bytes[44..54].copy_from_slice(&[3, 1, 0, 0, 0, 6, 1, 0, 0, 0]);
    let instance = with_context(&row, &Knobs::default(), |context| {
        let header = inspect(&bytes, context).unwrap();
        Inputs::single(context, &header)
            .instance()
            .unwrap()
            .into_bytes()
    });
    let (r, v) = (row.digest().0.to_vec(), words(&[2, 0x103, 0x106]));
    let dimensions = words(&[1, LOG_T.into(), LOG_K_RAM.into(), 1]);
    let preimage = [
        tag("placement"),
        r.clone(),
        dimensions,
        v.clone(),
        words(&[1, 0x106]),
    ];
    let placement = row.hash_suite().digest(&preimage.concat()).to_vec();
    let b = [
        tag("p7"),
        placement,
        tag("bitz/xbigint"),
        words(&[1, 160_000, 1]),
    ];
    let tail = [v, r, b.concat()].concat();
    assert!(instance.starts_with(&[0x77; 16]) && instance.ends_with(&tail));
}

// keep: (d) the formats spec's spacing probe: the root ends, the 32 bytes of fill and both draws
#[test]
fn roots_follow_the_spacing_probe() {
    let bytes: Vec<u8> = (0..112).collect();
    let mut instance = PayloadBuffer::new();
    push_raw(&mut instance, &bytes[32..]).unwrap();
    let mut roots = Roots::default();
    for b in 1..=4 {
        roots.push(&mut instance, &[b; 32]).unwrap();
    }
    let absorbed = [&bytes[..32], instance.as_bytes()].concat();
    let end = |b| absorbed.windows(32).position(|w| w == [b; 32]).unwrap() + 31;
    assert_eq!((1..=4).map(end).collect::<Vec<_>>(), [143, 175, 207, 271]);
    let id = bytes[..32].try_into().unwrap();
    let mut transcript = BinaryJoltVerifierTranscript::from_session(&Session::zk(id, instance));
    let first: F128 = transcript.challenge().unwrap();
    fn absorb<T: SessionTranscript>(transcript: &mut T, root: [u8; 32]) {
        transcript.append(&Digest256(root));
    }
    absorb(&mut transcript, [1; 32]);
    let second: F128 = transcript.challenge().unwrap();
    let hex = [first, second].map(|f| hex::encode(f.to_raw().to_le_bytes()));
    let expected = [
        "62ed8703d0270c686a73092c82d015f6",
        "cae20fc74a39ca06f5a5ba3a58e48b3b",
    ];
    assert_eq!(hex, expected);
}

// keep: (d) the spec's bytes of a run's First chunk under the state hash and a Middle and Last under the state tables, with E computed independently; a chunk outside its run is refused
#[test]
fn chunk_instances_match_the_spec_bytes() {
    let mut device = JoltDevice::default();
    device.memory_layout.max_untrusted_advice_size = 256;
    let statement = Statement {
        continuation: None,
        device,
    };
    let reservations = Reservations::new([]).unwrap();
    let keys: Vec<[u8; 32]> = (0..9).map(|b| [b; 32]).collect();
    let j = |b: usize, set| Identity {
        nonce: keys[b][..16].try_into().unwrap(),
        set,
        root: &keys[b + 1],
        answers: &keys[b + 2],
    };
    let j_bytes =
        |b: usize, set| [&keys[b][..16], &words(&[set]), &keys[b + 1], &keys[b + 2]].concat();
    let cut = |index, pair| Some(Cut { index, pair });
    let (digest, ram) = (&keys[8], [j(0, 129), j(1, 129)]);
    let hash = cut(1, Pair::Hash { digest, ram });
    let tables = cut(
        2,
        Pair::Tables([[j(0, 130), j(1, 130)], [j(2, 130), j(3, 130)]]),
    );
    let region = AdviceRegion::opening_domain().find(|r| r.log_words() == 5);
    type Place<'a> = (u32, u32, Option<Cut<'a>>, Option<Cut<'a>>);
    let instance = |(index, chunks, input, output): Place<'_>, set, e: &[u8; 32]| {
        let halt = Halt::Exact(0x8000_0000);
        let chunk = Chunk {
            index,
            run: Run { halt, chunks },
            input,
            output,
        };
        let advised = AdvisedHeader {
            horizon: 4,
            execution_digest: e,
            region: region.unwrap(),
            nonce: &[0x44; 16],
            root: &[0x55; 32],
            answers: &[0x66; 32],
        };
        let inputs = Inputs {
            nonce: &[0x77; 16],
            dimensions: [16, 5, 12, 0, 0],
            statement: &statement,
            program: &[0x22; 32],
            registration: [0x11; 32],
            configuration: Configuration::RV64I.with(Addon::Zicclsm),
            suite: HashSuite::Sha3_256,
            reservations: &reservations,
            convention: 1,
            advice: Some((&advised, set)),
            chunk: Some(&chunk),
        };
        inputs
            .instance()
            .map(PayloadBuffer::into_bytes)
            .map_err(EntryError::from)
    };
    let e: [[u8; 32]; 2] = [
        "5fc0598a749d3b8f735a59b4aab7babdd21befba2b7d84ce05f0abe0e7025fc6",
        "7d2cade5a01383cde2a640514883e3578d0cda3b9222746c166a60f7b7e09e55",
    ]
    .map(|e| hex::decode(e).unwrap().try_into().unwrap());
    let mut layout = [0; 21];
    layout[4] = 256;
    let s = [words(&[16, 5, 12, 0, 0]), words(&layout), vec![0x22; 32]].concat();
    let p = |n, set| (0..n).flat_map(|b| j_bytes(b, set)).collect::<Vec<_>>();
    let hash_cut = [words(&[1, 12, 1]), keys[8].to_vec(), p(2, 129)].concat();
    let tables_cut = [words(&[2, 12, 2]), p(4, 130)].concat();
    // First and Last belong to separate runs: their profiles, and so their E, differ.
    // Middle shares Last's run, and its two cuts differ only in their index.
    let first = ((0, 3, None, hash), 1, 129, e[0], hash_cut);
    let tables_in = cut(1, tables.unwrap().pair);
    let middle_cut = [words(&[1, 12, 2]), p(4, 130), tables_cut.clone()].concat();
    let middle = ((1, 3, tables_in, tables), 2, 130, e[1], middle_cut);
    let last = ((2, 3, tables, None), 3, 130, e[1], tables_cut);
    for (place, role, set, e, cut) in [first, middle, last] {
        let run = words(&[1, 1, 0x8000_0000, 1, place.0.into(), 3]);
        let m = words(&[1, 2, 1, set.into(), 5, 0, 256, 1]);
        let advice = [vec![0x44; 16], words(&[set.into()]), vec![0x55; 32]].concat();
        let head = [vec![0x77; 16], words(&[8, role]), s.clone(), run].concat();
        let body = [&head[..], &e, &cut, &[0x11; 32], &words(&[0])].concat();
        let ablock = [&e[..], &m, &advice, &[0x66; 32]].concat();
        assert_eq!(instance(place, set, &e).unwrap(), [body, ablock].concat());
    }
    let digests = [&[0x11; 32], &[0x22; 32], &e[1]];
    let out = (Side::Outgoing, CutObject::Ram, j(0, 130));
    let boundary = boundary_instance(digests, (&tables.unwrap(), 12), out).unwrap();
    let tail = words(&[2, 12, 2, 1, 1, 1 << 12, 18, 10]);
    let expected = [&keys[0][..16], &[0x11; 32], &[0x22; 32], &e[1], &tail].concat();
    assert_eq!(boundary.as_bytes(), expected);
    let cap = of(AdvisedExecutionError::Cap);
    let wrong = [3, u32::MAX].map(|j| (j, 3, tables, None));
    let more = [
        (0, 5, None, hash),
        (2, 3, hash, None),
        (2, 3, tables, tables),
        (0, 3, None, None),
    ];
    for place in wrong.into_iter().chain(more) {
        assert_eq!(failure(instance(place, 130, &e[1])), cap);
    }
}
