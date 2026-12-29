import BinaryJoltQed.Piop.Stages.Sail.CommittedAdmit

/-!
# The key reader's, the header's and the registration checks of committed RV64I admission

When it reads the program key at preprocessing, the committed verifier checks the key against
the registration it selected (`ProgramKey::from_bytes_descriptor`,
`crates/binary-jolt-verifier/src/key/staged.rs:63-74`). Before the admission checks that
`committedAdmit` models, it checks the header and the statement against that registration row.
Rust runs these checks
in `admit_geometry` (`crates/binary-jolt-verifier/src/statement/registration.rs:454-484`), which
the execution header's admission calls
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:709-717`,
`crates/binary-jolt-verifier/src/statement/registration/native.rs:113-122`) before
`check_header_geometry`. Before them, the header reader checks the registration digest that the
proof header carries, the trace exponent and the RAM exponent
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:539-564`); after
`check_header_geometry`, it binds the registration by checking the compiled family geometry
against the row (`crates/binary-jolt-verifier/src/statement/registration/native.rs:131-138`).
This file models all of them and adds them to `committedAdmit`.

## The row

The row of a committed RV64I program is the canonical Single row of RV64I in program mode 2
(`fixture_fields`, `crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:132-143`): the
general size law (`general_sizes`,
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:42-52`)
and the largest statement caps (`StatementCaps::MAX`,
`crates/binary-jolt-verifier/src/admission/descriptor/production.rs:39-44`). Its limits that
committed admission does not check are the RAM exponent at most 31, the public I/O words and the
untrusted advice capacity (`WithinCommittedRow`).

## Scope

The model starts from the decoded fields of a valid bare `RegisteredNative` proof envelope and a
decoded key. `expected` stands for a digest that the verifier resolved for the selected canonical
row beforehand: Rust resolves the expected digest against the admitted descriptor
(`Admission::resolve_row`,
`crates/binary-jolt-verifier/src/admission/descriptor/admission.rs:135-144`) before it compares
the key's digest with the row's (`crates/binary-jolt-verifier/src/key/staged.rs:69-72`), while
the model accepts any common vector for `expected`, `env.descriptor` and `digest`. The model
omits these checks:

* the framing of the proof, its kind and its selection by the advice policy (`inspect`,
  `crates/binary-jolt-verifier/src/format.rs:62-81`; `read_execution_kind`,
  `crates/binary-jolt-verifier/src/proof/execution_header.rs:238-251`; run from
  `crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:514`);
* the decoding of each field and the truncation errors, and the record block, which the model
  takes to be empty (`RegistrationRow.checkProofHeader`);
* the zero fill that ends the header at a multiple of eight bytes (`padded`,
  `crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:172-186`, run at
  `crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:584`);
* the recheck at preprocessing of the descriptor, the program metadata and the key's hash suite
  against the row (`crates/binary-jolt-verifier/src/preprocessing.rs:83-98`).

The model covers a single execution with no continuation block, on the stream path, which
supplies the record entries
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:701-704`) so that Rust skips
the family exponent and record checks
(`crates/binary-jolt-verifier/src/statement/registration.rs:611-615`). On that path the following
checks pass by construction, and the model does not repeat them: `check_header_continuation`
(`crates/binary-jolt-verifier/src/statement/registration.rs:369-407`) returns at once without a
continuation block; the commitment backend and the supported parameter set are properties of the
row and the scheme (`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:88-109`); the
parameter set is the row's own, since the native path passes none
(`crates/binary-jolt-verifier/src/statement/registration.rs:552`); the role is Single;
`log_K_bytecode` fits a byte and equals the dimension built from it; the joint continuation
budget does not apply to native records. The record block of an RV64I header is empty, so
`RegisteredHeaderLayout::declared` and `admit_declarations` pass once the trace checks of
`RegistrationRow.checkProofHeader` pass.

After the binding, the header reader checks the parameter set that the binding recorded against
the row's (`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:622-624`), which
holds since both are the row's, and compares the proof's byte count with a budget derived from
the checked geometry (`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:629-630`),
which the model omits since it does not hold the proof bytes.

## The static key

The key reader also decodes the static key and replays its commitment. The static key is a WHIR
commitment under the static schedule (`Schedule::static_table`,
`crates/binary-jolt-verifier/src/whir/params.rs:721-770`), whose only level is of kind `Static0`
and so has no commit-phase out-of-domain samples (`commit_samples`,
`crates/binary-jolt-verifier/src/whir/params.rs:1123-1137`). Its payload is therefore exactly the
32-byte root: the decoder checks only the byte length
(`crates/binary-jolt-verifier/src/whir/wire.rs:439-451`,
`crates/binary-jolt-verifier/src/whir/wire.rs:277-289`). The replay starts a static transcript
whose session binds the configuration, committed mode and the row's hash suite, and whose
instance binds the envelope version, the registration digest, seven metadata words (profile, PC
base, `b`, extent, lowest address, image start, `m`), the static row exponent `log_rows` in place
of the eighth word (the entry PC is not bound), and the inner digest
(`static_transcript_admitted` and `static_session`,
`crates/binary-jolt-verifier/src/key/staged.rs:96-138`, words at
`crates/binary-jolt-verifier/src/key/staged.rs:115-135`; `static_descriptor_session`,
`crates/binary-jolt-verifier/src/transcript.rs:149-179`). It then checks the schedule and the
sample count against the static geometry and absorbs the root, and draws no sample point
(`verify_static_commit`, `crates/binary-jolt-verifier/src/whir/verify.rs:362-371`;
`crates/binary-jolt-verifier/src/whir/verify.rs:688-721`). Neither step reads the static table.
The model reads no static key bytes.

The full key digest is a different value: a hash of a domain tag, the format epoch, the envelope
version, the registration digest, the inner digest, all eight metadata words, the static key and
any continuation extension (`crates/binary-jolt-verifier/src/key.rs:379-389`). The proof
transcript binds this digest (`crates/binary-jolt-verifier/src/transcript.rs:129-130`).

A passing replay therefore does not determine the static table. The smallest counterexample: replace
the root of an honest key by any other 32 bytes. The key still decodes and passes the replay, which
only absorbs the root. Under collision resistance of the digest hash its key digest changes, but the
committed verifier compares that digest with nothing derived from the program, which it does not
hold. The root binds a table only through the binding of the WHIR commitment, which the stages model
with ideal oracles. `StaticEncodes` states, for every committed datum, that the bytecode face of the
ideal static table is the packed sheet of the admitted rows and its image face holds the admitted
image words; it does not mention a WHIR opening or how the key was generated. Its intended
justification is trusted key generation, which commits that table (`commit_static_rows`,
`crates/binary-jolt-prover/src/key.rs:438-461`), together with the binding of the commitment when
the stage opens it. No verifier check gives either part.

## Main definitions

* `RegistrationRow`, `rv64iCommittedRow`: the size limits and statement caps of a row, and the
  committed RV64I row.
* `RegistrationRow.checkProofHeader`: the proof header's checks before `admit_geometry`.
* `RegistrationRow.admitGeometry`: the registration checks, in Rust's order.
* `CompiledGeometry`, `RegistrationRow.checkCompiledGeometry`,
  `CommittedMeta.compiledGeometry`: the registration binding on the compiled geometry of an
  admitted committed RV64I header.
* `KeyEnvelope`, `KeyEnvelope.read`: the key as the key reader parses it, without the static
  key bytes, and the key reader's checks on it.
* `committedAdmitRegistered`: the key reader's checks, the header's checks, the registration
  checks, the admission checks of `committedAdmit`, then the registration binding.

## Main statements

* `committedAdmit_of_committedAdmitRegistered`: a passing registered check is a passing
  `committedAdmit` with the same metadata.
* `committedAdmitRegistered_eq_ok_iff`: within the row's limits, on a key and a header that name
  the selected registration and a key with no pad index, the two accept the same inputs.
* `rv64iCommittedStage_haltingSailRun_sound_of_committedAdmitRegistered`: the soundness of the
  committed RV64I PIOP at a passing registered check.
-/

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Exec (WidthsChecked)
open BinaryJoltQed.Verifier (Admitted AdmissionError)
open BinaryJoltQed.Verifier.Decode (Header RamExponentAdmitted fixtureTraceMax logTMax)
open BinaryJoltQed.Verifier.Transcript (F128 rv64iProfileWord)
open BinaryJoltQed.Spec.Epoch1 (HaltingSailRun Instance Shape)
open scoped ENNReal

/-! ## The registration row -/

/-- **An inclusive exponent range**, the mask `exponent_mask(lo, hi)`
(`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs:282-287`). Every range below has
`hi < 64`, so `contains` (`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs:290-295`)
is membership. -/
structure ExponentMask where
  /-- The least admitted exponent. -/
  lo : ℕ
  /-- The largest admitted exponent. -/
  hi : ℕ

/-- `contains(mask, bits)`: the exponent lies in the range. -/
def ExponentMask.Contains (r : ExponentMask) (n : ℕ) : Prop := r.lo ≤ n ∧ n ≤ r.hi

instance (r : ExponentMask) (n : ℕ) : Decidable (r.Contains n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The fields of a registration row that the registration checks read**: the exponent masks
of `SizeMasks` (`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:42-52`), whether
the row admits committed programs (`program_modes`), and two statement caps (`StatementCaps`,
`crates/binary-jolt-verifier/src/admission/descriptor/production.rs:31-36`). -/
structure RegistrationRow where
  /-- `trace_bits`, the range of `log T`. -/
  trace : ExponentMask
  /-- `ram_bits`, the range of `log K_ram`. -/
  ram : ExponentMask
  /-- `bytecode_bits`, the range of `b = log K_bytecode`. -/
  bytecode : ExponentMask
  /-- `image_bits`, the range of `m = log_image_words`. -/
  image : ExponentMask
  /-- `static_row_bits`, the range of the static row exponent. -/
  staticRows : ExponentMask
  /-- The bit of mask `0x02` of `program_modes` (bit 1, counting from 0): the row admits
  committed programs. -/
  committedMode : Bool
  /-- `public_io_words_max`. -/
  publicIoWordsMax : ℕ
  /-- `advice_bytes_max`. -/
  adviceBytesMax : ℕ
  /-- `committed_row_bits`, the range of the commitment's row exponent. -/
  committedRows : ExponentMask
  /-- `native_sheets_max` of the native policy
  (`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs:159-164`). -/
  nativeSheetsMax : ℕ
  /-- `digit_count_max`: the most read-address digits of one address. -/
  digitCountMax : ℕ
  /-- `digit_width_max`: the most bits of one read-address digit. -/
  digitWidthMax : ℕ
  /-- The row's compilation caps (`ResourceCaps`,
  `crates/binary-jolt-verifier/src/admission/descriptor/mod.rs:166-171`): tiles. -/
  tilesMax : ℕ
  /-- Expanded coefficients. -/
  coefficientEntriesMax : ℕ
  /-- Pointer read entries. -/
  pointerReadEntriesMax : ℕ

/-- **The committed RV64I row** (`fixture_fields(RV64I, 2, _)`,
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:132-143`). The trace exponent runs
to `TRACE_MAX = 28` (`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:35`), the RAM
exponent from `min_log_ram = 5`
(`crates/binary-jolt-arith/src/configuration.rs:182-190`) to `CHUNK_LOG_RAM_MAX = 31`
(`crates/binary-jolt-verifier/src/continuation.rs:18`), `b` to 28, `m` from 2 to 26 and the
static rows from 2 to 29 (`crates/binary-jolt-verifier/src/commitment.rs:63-66`). The caps are
`MAX_PUBLIC_IO_WORDS = 2^22` (`crates/binary-jolt-verifier/src/admission/bounds.rs:28`) and
`8 << MAX_LOG_WORDS = 2^25` advice bytes (`crates/binary-jolt-verifier/src/advice/mod.rs:39`).
The committed row exponent runs to `MAX_LOG_ROWS = 32`
(`crates/binary-jolt-arith/src/family/segments.rs:19`). The native policy is the implementation
limit (`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs:173-203`): `2^(32 - 1)`
native sheets, `MAX_CHUNKS = 12` digits of at most `MAX_EXECUTION_CHUNK_BITS = 6` bits
(`crates/binary-jolt-arith/src/layout.rs:44`, `crates/binary-jolt-arith/src/layout.rs:50`). The
compilation caps are the global ones
(`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:263-267`,
`crates/binary-jolt-verifier/src/admission/bounds.rs:25-27`). -/
def rv64iCommittedRow : RegistrationRow where
  trace := ⟨1, 28⟩
  ram := ⟨5, 31⟩
  bytecode := ⟨1, 28⟩
  image := ⟨2, 26⟩
  staticRows := ⟨2, 29⟩
  committedMode := true
  publicIoWordsMax := 2 ^ 22
  adviceBytesMax := 2 ^ 25
  committedRows := ⟨1, 32⟩
  nativeSheetsMax := 2 ^ 31
  digitCountMax := 12
  digitWidthMax := 6
  tilesMax := 2 ^ 16
  coefficientEntriesMax := 2 ^ 24
  pointerReadEntriesMax := 2 ^ 20

/-- **The rejections of the registration checks**: the `DomainError` values
(`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs::DomainError`) that the modelled
checks raise. The Lean model `AdmissionError` of public admission has no general wrapper for
`DomainError`, so these get their own type, although `AdmissionError` has constructors for two
trace checks (`traceExponentTooLarge`, `traceOutsideRegistration`). -/
inductive RegistrationError where
  /-- `TraceExponentTooLarge`: `log T > LOG_T_MAX = 31`. -/
  | traceExponentTooLarge
  /-- `Context("configuration")`: the key's profile is not RV64I's. -/
  | configuration
  /-- `Context("program mode")`: the row does not admit committed programs. -/
  | programMode
  /-- `Context("program metadata")`: `m > log K_ram` or the extent passes `2^b`. -/
  | programMetadata
  /-- `Dimension("bytecode")`. -/
  | bytecodeDimension
  /-- `Dimension("image")`. -/
  | imageDimension
  /-- `Dimension("static rows")`. -/
  | staticRowsDimension
  /-- `Dimension("trace")`. -/
  | traceDimension
  /-- `Dimension("RAM")`. -/
  | ramDimension
  /-- `Resource("public I/O words")`. -/
  | publicIoWords
  /-- `Resource("untrusted advice")`. -/
  | untrustedAdvice
  /-- `Context("key registration")`: the key names another registration than the selected one. -/
  | keyRegistration
  /-- `Geometry`: the sheet count overflows, or the compilation bound passes a global cap. -/
  | geometry
  /-- `NativeGeometry`: the sheets or the read-address digits pass the native policy. -/
  | nativeGeometry
  /-- `Dimension("committed rows")`. -/
  | committedRowsDimension
  /-- `Resource("tiles")`. -/
  | tiles
  /-- `Resource("expanded coefficients")`. -/
  | coefficientEntries
  /-- `Resource("pointer reads")`. -/
  | pointerReadEntries

/-- **The rejections of the proof header's checks on its decoded fields**: the `ProofDecodeError`
values that `Prefix::check` and `read_ram_exponent` raise on decoded values
(`crates/binary-jolt-verifier/src/admission/descriptor/admission/identity.rs:37-50`,
`crates/binary-jolt-verifier/src/proof.rs:328-360`). The framing, truncation and padding errors
are outside the model (module docstring). -/
inductive HeaderError where
  /-- `Context("header registration")`: the header names another registration than the selected
  one. -/
  | registration
  /-- `TraceExponentTooLarge`: the trace byte exceeds `LOG_T_MAX = 31`. -/
  | traceExponentTooLarge
  /-- `Dimensions`: a zero trace exponent, or a RAM exponent outside `5..=32`. -/
  | dimensions
  /-- `Dimension("trace")`: the row's trace mask does not contain the trace exponent. -/
  | traceDimension

/-! ## The checks -/

/-- `Statement::check_cycles` (`crates/binary-jolt-verifier/src/statement.rs:186-193`) for a
single execution, which `admit_geometry` runs first
(`crates/binary-jolt-verifier/src/statement/registration.rs:463`): a proof needs at least two
cycles. -/
def checkSingleCycles (h : Header) : Except AdmissionError Unit :=
  if h.logT.toNat = 0 then .error .traceExponentZero else .ok ()

/-- `check_trace_exponent`
(`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:171-176`). -/
def RegistrationRow.checkTraceExponent (logT : ℕ) : Except RegistrationError Unit :=
  if logTMax < logT then .error .traceExponentTooLarge else .ok ()

/-- The static row exponent `b_s = 1 + max(b, m - 2)` of a key
(`crates/binary-jolt-verifier/src/commitment.rs:122-127`). -/
def CommittedKey.logStaticRows (key : CommittedKey) : ℕ :=
  1 + max key.logKBytecode (key.logImageWords - 2)

/-- `validate_metadata_restrictions`
(`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:99-143`) on a committed key:
the configuration, the program mode, then the bytecode, image and static row exponents. -/
def RegistrationRow.validateMetadata (row : RegistrationRow) (key : CommittedKey) :
    Except RegistrationError Unit :=
  if key.profile ≠ rv64iProfileWord then .error .configuration
  else if row.committedMode = false then .error .programMode
  else if ¬row.bytecode.Contains key.logKBytecode then .error .bytecodeDimension
  else if ¬row.image.Contains key.logImageWords then .error .imageDimension
  else if ¬row.staticRows.Contains key.logStaticRows then .error .staticRowsDimension
  else .ok ()

/-- `validate_dimensions`
(`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:145-168`): the trace exponent
bound, then the trace, RAM and bytecode masks. -/
def RegistrationRow.validateDimensions (row : RegistrationRow) (logT logKRam logKBytecode : ℕ) :
    Except RegistrationError Unit :=
  if logTMax < logT then .error .traceExponentTooLarge
  else if ¬row.trace.Contains logT then .error .traceDimension
  else if ¬row.ram.Contains logKRam then .error .ramDimension
  else if ¬row.bytecode.Contains logKBytecode then .error .bytecodeDimension
  else .ok ()

/-- `validate_context` (`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:178-210`)
for a single execution of a committed key, with the header's exponents and the key's `b`. The
parameter set and role checks pass on this path (module docstring), and the bytecode exponent
equals the dimension built from it. -/
def RegistrationRow.validateContext (row : RegistrationRow) (key : CommittedKey) (h : Header) :
    Except RegistrationError Unit := do
  RegistrationRow.checkTraceExponent h.logT.toNat
  row.validateMetadata key
  row.validateDimensions h.logT.toNat h.logKRam.toNat key.logKBytecode
  if h.logKRam.toNat < key.logImageWords ∨ 2 ^ key.logKBytecode < key.extent then
    throw .programMetadata

/-- The public I/O words of a device, `ContextBound::io_words`
(`crates/binary-jolt-verifier/src/admission/bounds.rs:297-308`):
`⌈inputs/8⌉ + ⌈outputs/8⌉ + 2`. -/
def CommittedDevice.ioWords (dev : CommittedDevice) : ℕ :=
  (dev.inputs.size + 7) / 8 + (dev.outputs.size + 7) / 8 + 2

/-- `validate_statement_caps` with no advice bytes and no horizon
(`crates/binary-jolt-verifier/src/admission/descriptor/production.rs:95-132`) on a device with no
continuation: the public I/O words, capped by both the row and `MAX_PUBLIC_IO_WORDS`, then the
length of the untrusted advice and the untrusted advice capacity of the layout. -/
def RegistrationRow.validateStatementCaps (row : RegistrationRow) (dev : CommittedDevice) :
    Except RegistrationError Unit :=
  if min row.publicIoWordsMax (2 ^ 22) < dev.ioWords then .error .publicIoWords
  else if row.adviceBytesMax < dev.untrustedAdviceLen ∨
      row.adviceBytesMax < dev.memoryLayout.maxUntrustedAdviceSize.toNat then
    .error .untrustedAdvice
  else .ok ()

/-- The rejections of committed admission with its registration checks. -/
inductive RegisteredAdmitError where
  /-- A key check fails. -/
  | key (e : CommittedKeyError)
  /-- A check of the proof header fails. -/
  | header (e : HeaderError)
  /-- A registration check fails. -/
  | registration (e : RegistrationError)
  /-- `check_cycles` or an admission check fails. -/
  | admission (e : CommittedCheckError)

/-- **The registration checks** of `admit_geometry` for a registered row
(`crates/binary-jolt-verifier/src/statement/registration.rs:454-484`), with
`validate_registration_header` on the stream path
(`crates/binary-jolt-verifier/src/statement/registration.rs:521-617`): `check_cycles`, then
`validate_context`, then `validate_statement_caps`. -/
def RegistrationRow.admitGeometry (row : RegistrationRow) (key : CommittedKey)
    (dev : CommittedDevice) (h : Header) : Except RegisteredAdmitError Unit := do
  (checkSingleCycles h).mapError fun e => .admission (.admission e)
  (row.validateContext key h).mapError .registration
  (row.validateStatementCaps dev).mapError .registration

/-- **The proof header's checks before `admit_geometry`**, in Rust's order: the registration
digest that the header carries (`check_row_digest`,
`crates/binary-jolt-verifier/src/admission/descriptor/admission/identity.rs:37-50`), the decoding
of the trace byte as a `TraceExponent`, at most `LOG_T_MAX = 31`
(`crates/binary-jolt-arith/src/trace_exponent.rs:45-54`), `check_trace_exponent` against the
selected row (`crates/binary-jolt-verifier/src/proof.rs:328-351`), and the RAM byte, which the
registered header reader reads first when it reads the header body
(`crates/binary-jolt-verifier/src/proof/execution_header.rs:109-114`) with the range check of
`read_ram_exponent` (`crates/binary-jolt-verifier/src/proof.rs:353-364`). `digest` is the
header's registration digest and `expected` the selected row's.

Rust then reads the record block, whose entries must name families of the configuration
(`crates/binary-jolt-verifier/src/proof/execution_header.rs:109-127`). RV64I enables no family
(`RecordType::enabled_in`, `crates/binary-jolt-arith/src/family/capacity/entries.rs:102-107`), so
the block of a decoded RV64I header is empty, which `Header` records by having no record field.
On an empty block `RegisteredHeaderLayout::declared`
(`crates/binary-jolt-verifier/src/proof/execution_header.rs:129-150`) cannot fail, and
`admit_declarations` (`crates/binary-jolt-verifier/src/proof/execution_header.rs:322-338`)
repeats the trace checks above and then checks no record. -/
def RegistrationRow.checkProofHeader (row : RegistrationRow) (expected digest : Vector UInt8 32)
    (h : Header) : Except HeaderError Unit :=
  if digest ≠ expected then .error .registration
  else if logTMax < h.logT.toNat then .error .traceExponentTooLarge
  else if h.logT.toNat = 0 then .error .dimensions
  else if ¬row.trace.Contains h.logT.toNat then .error .traceDimension
  else if ¬RamExponentAdmitted h.logKRam.toNat then .error .dimensions
  else .ok ()

/-- **The compiled family geometry that the registration binding reads**
(`check_compiled_geometry`,
`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:391-423`):
the sheet exponent of the layout, the read-address digit widths of the bytecode and of the RAM,
the commitment's row exponent, and the staged compilation bound
(`CompilationBound::staged`, `crates/binary-jolt-verifier/src/admission/bounds.rs:147-185`). -/
structure CompiledGeometry where
  /-- `layout.log_sheets()`. -/
  logSheets : ℕ
  /-- The digit widths of `layout.bytecode_ra()`. -/
  bytecodeDigits : List ℕ
  /-- The digit widths of `layout.ram_ra()`. -/
  ramDigits : List ℕ
  /-- `placement.log_rows()`. -/
  logRows : ℕ
  /-- The tiles of the bound: the placed rectangles. -/
  tiles : ℕ
  /-- The expanded coefficients of the bound. -/
  coefficientEntries : ℕ
  /-- The pointer read entries of the bound. -/
  pointerReadEntries : ℕ

/-- The digits of one address fit the native policy: at most `digit_count_max` of them, each of
at most `digit_width_max` bits. -/
def RegistrationRow.DigitsFit (row : RegistrationRow) (ds : List ℕ) : Prop :=
  ds.length ≤ row.digitCountMax ∧ ∀ d ∈ ds, d ≤ row.digitWidthMax

instance (row : RegistrationRow) (ds : List ℕ) : Decidable (row.DigitsFit ds) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The registration binding** of a native header after `check_header_geometry`
(`crates/binary-jolt-verifier/src/statement/registration/native.rs:131-138`,
`FamilyDescriptor::bind_registration`,
`crates/binary-jolt-verifier/src/statement/registration.rs:83-92`), which runs
`check_compiled_geometry`
(`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:391-423`) in this order: the
sheet count `2^logSheets` must fit a `u64` and the native sheet cap, the bytecode and then the
RAM digits must fit the native policy, the row's committed row mask must contain the row
exponent, the staged bound must fit the global caps
(`crates/binary-jolt-verifier/src/admission/bounds.rs:173-183`), and then the row's caps
(`validate_resources`, `crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:367-389`).
-/
def RegistrationRow.checkCompiledGeometry (row : RegistrationRow) (g : CompiledGeometry) :
    Except RegistrationError Unit :=
  if 64 ≤ g.logSheets then .error .geometry
  else if row.nativeSheetsMax < 2 ^ g.logSheets then .error .nativeGeometry
  else if ¬(row.DigitsFit g.bytecodeDigits ∧ row.DigitsFit g.ramDigits) then .error .nativeGeometry
  else if ¬row.committedRows.Contains g.logRows then .error .committedRowsDimension
  else if 2 ^ 16 < g.tiles ∨ 2 ^ 24 < g.coefficientEntries ∨ 2 ^ 20 < g.pointerReadEntries then
    .error .geometry
  else if row.tilesMax < g.tiles then .error .tiles
  else if row.coefficientEntriesMax < g.coefficientEntries then .error .coefficientEntries
  else if row.pointerReadEntriesMax < g.pointerReadEntries then .error .pointerReadEntries
  else .ok ()

/-- **The compiled geometry of an admitted committed RV64I header.** The layout occupies one
sheet (`Layout.Admissible`, which `Verifier.admitLayout` checks): Rust chooses the chunk counts
among placements within one sheet (`chunk_counts`,
`crates/binary-jolt-arith/src/layout.rs:94-132`, called by the constructor at
`crates/binary-jolt-arith/src/layout.rs:428-447`) and derives the sheet exponent from the used
columns (`crates/binary-jolt-arith/src/layout.rs:565-574`), so it is 0. The digits are the chunk
widths. With no record, the placement places no segment (`Placement::new` on no exponent,
`crates/binary-jolt-arith/src/family/segments.rs:355-357`): its row exponent is
`log T + log_sheets = log T` (`crates/binary-jolt-arith/src/family/segments.rs:246-258`) and it
has no rectangle, hence no tile. The bound counts `2^k` coefficients for each digit of `k` bits
(`cube`, `crates/binary-jolt-verifier/src/admission/bounds.rs:48-52`, summed over the bytecode
and RAM digits at `crates/binary-jolt-verifier/src/admission/bounds.rs:153-157`), and RV64I has
no integer pointer, binary family or Keccak port, which would add coefficients and pointer reads
(`crates/binary-jolt-verifier/src/admission/bounds.rs:158-172`). -/
def CommittedMeta.compiledGeometry (cm : CommittedMeta) : CompiledGeometry where
  logSheets := 0
  bytecodeDigits := cm.widths.bytecode
  ramDigits := cm.widths.ram
  logRows := cm.logT
  tiles := 0
  coefficientEntries := ((cm.widths.bytecode ++ cm.widths.ram).map (2 ^ ·)).sum
  pointerReadEntries := 0

/-! ## The key reader -/

/-- **A committed RV64I program key as the key reader parses it**: the registration digest that
follows the kind byte (`registered_key_prefix`,
`crates/binary-jolt-verifier/src/key/staged.rs:29-35`), the inner digest and the metadata words,
and the pad index of the continuation extension, which the reader takes from the last 40 bytes of
the payload when they start with the continuation tag
(`crates/binary-jolt-verifier/src/key.rs:477-492`). The static key bytes are not part of it. -/
structure KeyEnvelope where
  /-- The registration digest the key names. -/
  descriptor : Vector UInt8 32
  /-- The inner digest and the metadata words. -/
  key : CommittedKey
  /-- The pad index of the continuation extension, if the key carries one. -/
  padIndex : Option UInt64

/-- The registration check of `ProgramKey::from_bytes_descriptor`
(`crates/binary-jolt-verifier/src/key/staged.rs:63-74`): the key names the registration that the
verifier selected, whose digest is `expected`. Rust first resolves `expected` against the admitted
descriptor (`crates/binary-jolt-verifier/src/key/staged.rs:70`); the model takes it as given. -/
def KeyEnvelope.checkRegistration (expected : Vector UInt8 32) (env : KeyEnvelope) :
    Except RegistrationError Unit :=
  if env.descriptor = expected then .ok () else .error .keyRegistration

/-- The padding check of `ProgramMetadata::validate_words`
(`crates/binary-jolt-verifier/src/key.rs:233-243`), which `metadata.validate()` runs once the pad
index is read (`crates/binary-jolt-verifier/src/key.rs:493`): RV64I has no exit lane for
continuation padding (`Configuration::ap`,
`crates/binary-jolt-arith/src/configuration/port.rs:43-46`), so a key with a pad index fails. -/
def KeyEnvelope.checkPadding (env : KeyEnvelope) : Except CommittedKeyError Unit :=
  if env.padIndex = none then .ok () else .error .padPredecessor

/-- **The key reader's checks on the key words**, in Rust's order: the registration digest
(`crates/binary-jolt-verifier/src/key/staged.rs:70-72`), the key checks of `CommittedKey.validate`
(`crates/binary-jolt-verifier/src/key.rs:453-473`), the padding check of `metadata.validate()`
(`crates/binary-jolt-verifier/src/key.rs:493`) and the descriptor compatibility of the metadata,
`validate_metadata` (`crates/binary-jolt-verifier/src/key.rs:494`,
`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:88-97`). RV64I keys carry no
family list (`crates/binary-jolt-verifier/src/key.rs:310-316`), and the backend check of
`validate_metadata` holds for the WHIR scheme of the row. Rust then decodes the static key
(`crates/binary-jolt-verifier/src/key.rs:495`) and verifies the static commitment
(`crates/binary-jolt-verifier/src/key.rs:354-374`), after repeating the checks above; this model
reads no static key bytes, and the module docstring says what `StaticEncodes` assumes in their
place. -/
def KeyEnvelope.read (expected : Vector UInt8 32) (env : KeyEnvelope) :
    Except RegisteredAdmitError (PLift (2 ≤ env.key.logImageWords)) := do
  (env.checkRegistration expected).mapError .registration
  let hm ← env.key.validate.mapError .key
  env.checkPadding.mapError .key
  (rv64iCommittedRow.validateMetadata env.key).mapError .registration
  pure hm

/-- **Committed admission with the key reader's, the header's and the registration checks**, in
Rust's order: the key reader's checks on the key words, which Rust runs when it reads the key at
preprocessing (`KeyEnvelope.read`); the checks of the proof header that carries the registration
digest `digest` (`RegistrationRow.checkProofHeader`); the registration checks of the committed
RV64I row; the admission checks of `committedAdmitChecks`, which include the advice check
(`crates/binary-jolt-verifier/src/statement/registration/native.rs:113-130`); and the
registration binding on the compiled geometry
(`crates/binary-jolt-verifier/src/statement/registration/native.rs:131-138`). `expected` is the
digest that the verifier resolved for the selected registration (module docstring); the model
does not check where it comes from.

The order differs from Rust's in one place: Rust binds the registration after `check_finish` and
before `memory.read`, where it checks the advice regions and the protected words, while the model
checks those regions and words at the end of `committedAdmitChecks`, before the binding. On this
row the difference is invisible: once the layout and trace checks pass, the binding always
succeeds (`rv64iCommittedRow_checkCompiledGeometry`), and the later advice-region and
protected-word checks do not change the widths or the trace exponent that it reads. Both orders
therefore return the same result and the same first error. On a row whose binding can fail after
those checks, the two orders could report different errors. -/
def committedAdmitRegistered (expected : Vector UInt8 32) (env : KeyEnvelope)
    (dev : CommittedDevice) (digest : Vector UInt8 32) (h : Header) :
    Except RegisteredAdmitError CommittedMeta := do
  let ⟨hm⟩ ← env.read expected
  (rv64iCommittedRow.checkProofHeader expected digest h).mapError .header
  rv64iCommittedRow.admitGeometry env.key dev h
  let cm ← (committedAdmitChecks env.key hm dev h).mapError .admission
  (rv64iCommittedRow.checkCompiledGeometry cm.compiledGeometry).mapError .registration
  pure cm

/-! ## Agreement with `committedAdmit` -/

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem mapError_eq_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-- **A passing key reader passes the key checks**, with the same image bound. -/
theorem KeyEnvelope.validate_of_read {expected : Vector UInt8 32} {env : KeyEnvelope}
    {x : PLift (2 ≤ env.key.logImageWords)} (passed : env.read expected = .ok x) :
    env.key.validate = .ok x := by
  simp only [KeyEnvelope.read, bind_eq_ok, mapError_eq_ok] at passed
  obtain ⟨-, -, ⟨hm⟩, hv, -⟩ := passed
  obtain ⟨x⟩ := x
  exact hv

/-- **A passing registered check passes `committedAdmit`** with the same metadata: the key
reader's, the header's and the registration checks only add rejections. -/
theorem committedAdmit_of_committedAdmitRegistered {expected digest : Vector UInt8 32}
    {env : KeyEnvelope} {dev : CommittedDevice} {h : Header} {cm : CommittedMeta}
    (passed : committedAdmitRegistered expected env dev digest h = .ok cm) :
    committedAdmit env.key dev h = .ok cm := by
  simp only [committedAdmitRegistered, bind_eq_ok, mapError_eq_ok] at passed
  obtain ⟨⟨hm⟩, hr, -, -, -, -, cm', hc, -, -, hp⟩ := passed
  cases hp
  simp only [committedAdmit, bind_eq_ok, mapError_eq_ok]
  exact ⟨⟨hm⟩, KeyEnvelope.validate_of_read hr, hc⟩

/-- **The row limits that committed admission does not check**: the RAM exponent at most 31, at
most `2^22` public I/O words, and an untrusted advice capacity of at most `2^25` bytes. Public
admission (`Verifier.admitChecks`) checks none of them: it admits a RAM exponent of 32
(`Verifier.admitLayout`) and bounds the inputs and outputs only by the layout's sizes. -/
structure WithinCommittedRow (dev : CommittedDevice) (h : Header) : Prop where
  /-- `log K_ram` lies below the row's RAM maximum. -/
  ram : h.logKRam.toNat ≤ rv64iCommittedRow.ram.hi
  /-- The public I/O words lie within the row's cap. -/
  ioWords : dev.ioWords ≤ rv64iCommittedRow.publicIoWordsMax
  /-- The layout's untrusted advice capacity lies within the row's cap. -/
  advice : dev.memoryLayout.maxUntrustedAdviceSize.toNat ≤ rv64iCommittedRow.adviceBytesMax

/-- The bounds a passing key check gives. -/
theorem CommittedKey.validate_bounds {key : CommittedKey} {x : PLift (2 ≤ key.logImageWords)}
    (hv : key.validate = .ok x) :
    key.profile = rv64iProfileWord ∧ 1 ≤ key.logKBytecode ∧ key.logKBytecode ≤ 28 ∧
      key.logImageWords ≤ 26 ∧ key.extent ≤ 2 ^ key.logKBytecode := by
  unfold CommittedKey.validate at hv
  split_ifs at hv with c₁ c₂ c₃ c₄ c₅ c₆ c₇
  exact ⟨not_not.mp c₁, by omega, by omega, by omega, Nat.le_of_not_lt c₆⟩

/-- The bounds a passing admission check gives: `1 ≤ log T ≤ 28`, `log K_ram ≥ 5`,
`m ≤ log K_ram` since the image region ends by `2^(log K_ram)` words, no untrusted advice, chunk
widths that pass Rust's width checks, and the header's trace exponent. -/
theorem committedAdmitChecks_bounds {key : CommittedKey} {hm : 2 ≤ key.logImageWords}
    {dev : CommittedDevice} {h : Header} {cm : CommittedMeta}
    (passed : committedAdmitChecks key hm dev h = .ok cm) :
    1 ≤ h.logT.toNat ∧ h.logT.toNat ≤ 28 ∧ 5 ≤ h.logKRam.toNat ∧
      key.logImageWords ≤ h.logKRam.toNat ∧ dev.untrustedAdviceLen = 0 ∧
      WidthsChecked cm.widths ∧ cm.logT = h.logT.toNat := by
  unfold committedAdmitChecks at passed
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at passed
  by_cases c₀ : h.logT.toNat = 0
  · simp only [c₀, ↓reduceIte, reduceCtorEq] at passed
  by_cases c₁ : logTMax < h.logT.toNat
  · simp only [c₀, c₁, ↓reduceIte, reduceCtorEq] at passed
  by_cases c₂ : fixtureTraceMax < h.logT.toNat
  · simp only [c₀, c₁, c₂, ↓reduceIte, reduceCtorEq] at passed
  simp only [c₀, c₁, c₂, ↓reduceIte] at passed
  generalize Verifier.admitLayout _ _ _ _ = layout at passed
  cases layout with
  | error => cases passed
  | ok w =>
  obtain ⟨w, hw⟩ := w
  dsimp only [except_mapError_ok] at passed
  generalize ha : committedAdviceCheck dev = advice at passed
  cases advice with
  | error => cases passed
  | ok =>
  dsimp only at passed
  generalize committedMemoryBounds _ _ _ = memory at passed
  cases memory with
  | error => cases passed
  | ok =>
  dsimp only [except_mapError_ok] at passed
  generalize dev.memoryLayout.remapped Verifier.ramStart = floor at passed
  cases floor with
  | error => cases passed
  | ok floor =>
  dsimp only [except_mapError_ok] at passed
  split at passed
  · cases passed
  split at passed
  · cases passed
  split at passed
  · cases passed
  split at passed
  · cases passed
  rename_i him
  split at passed
  · cases passed
  generalize Verifier.checkFinalPc _ _ _ = fin at passed
  cases fin with
  | error => cases passed
  | ok fin =>
  obtain ⟨fin⟩ := fin
  dsimp only [except_mapError_ok] at passed
  split at passed
  · cases passed
  · cases passed
  split at passed
  · cases passed
  cases passed
  refine ⟨by omega, Nat.le_of_not_lt c₂, hw.2.1.2.2.1 ▸ hw.1.ram.1, ?_,
    (committedAdviceCheck_eq_ok ha).2, hw.2.1.1, rfl⟩
  exact (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.le_add_left _ _).trans (Nat.le_of_not_lt him))

/-- **A key that passes the key checks fits the committed RV64I row's metadata limits.** -/
theorem rv64iCommittedRow_validateMetadata {key : CommittedKey}
    (hp : key.profile = rv64iProfileWord) (hb : 1 ≤ key.logKBytecode ∧ key.logKBytecode ≤ 28)
    (hm : 2 ≤ key.logImageWords ∧ key.logImageWords ≤ 26) :
    rv64iCommittedRow.validateMetadata key = .ok () := by
  have c₂ : rv64iCommittedRow.committedMode = true := rfl
  have c₃ : rv64iCommittedRow.bytecode.Contains key.logKBytecode := hb
  have c₄ : rv64iCommittedRow.image.Contains key.logImageWords := hm
  have c₅ : rv64iCommittedRow.staticRows.Contains key.logStaticRows := by
    show 2 ≤ 1 + max _ _ ∧ 1 + max _ _ ≤ 29
    omega
  simp only [RegistrationRow.validateMetadata, hp, ne_eq, not_true_eq_false, Bool.true_eq_false,
    c₂, c₃, c₄, c₅, ↓reduceIte]

/-- **Within the row's limits, the registration checks pass** on a key that passes the key checks
and a device and header that pass the admission checks. -/
theorem rv64iCommittedRow_admitGeometry {key : CommittedKey} {dev : CommittedDevice} {h : Header}
    (hp : key.profile = rv64iProfileWord) (hb : 1 ≤ key.logKBytecode ∧ key.logKBytecode ≤ 28)
    (hm : 2 ≤ key.logImageWords ∧ key.logImageWords ≤ 26)
    (hx : key.extent ≤ 2 ^ key.logKBytecode)
    (ht : 1 ≤ h.logT.toNat ∧ h.logT.toNat ≤ 28) (hr : 5 ≤ h.logKRam.toNat)
    (hi : key.logImageWords ≤ h.logKRam.toNat) (hu : dev.untrustedAdviceLen = 0)
    (lim : WithinCommittedRow dev h) :
    rv64iCommittedRow.admitGeometry key dev h = .ok () := by
  have c₀ : ¬h.logT.toNat = 0 := by omega
  have c₁ : ¬logTMax < h.logT.toNat := Nat.not_lt.mpr (ht.2.trans (by decide))
  have c₃ : rv64iCommittedRow.bytecode.Contains key.logKBytecode := hb
  have c₆ : rv64iCommittedRow.trace.Contains h.logT.toNat := ht
  have c₇ : rv64iCommittedRow.ram.Contains h.logKRam.toNat := ⟨hr, lim.ram⟩
  have c₈ : ¬(h.logKRam.toNat < key.logImageWords ∨ 2 ^ key.logKBytecode < key.extent) :=
    not_or.mpr ⟨Nat.not_lt.mpr hi, Nat.not_lt.mpr hx⟩
  have c₉ : ¬min rv64iCommittedRow.publicIoWordsMax (2 ^ 22) < dev.ioWords :=
    Nat.not_lt.mpr (le_min lim.ioWords lim.ioWords)
  have c₁₀ : ¬(rv64iCommittedRow.adviceBytesMax < dev.untrustedAdviceLen ∨
      rv64iCommittedRow.adviceBytesMax < dev.memoryLayout.maxUntrustedAdviceSize.toNat) :=
    not_or.mpr ⟨Nat.not_lt.mpr (hu ▸ Nat.zero_le _), Nat.not_lt.mpr lim.advice⟩
  simp only [RegistrationRow.admitGeometry, checkSingleCycles, RegistrationRow.validateContext,
    RegistrationRow.checkTraceExponent, rv64iCommittedRow_validateMetadata hp hb hm,
    RegistrationRow.validateDimensions, RegistrationRow.validateStatementCaps, c₀, c₁, c₃, c₆,
    c₇, c₈, c₉, c₁₀, not_true_eq_false, ↓reduceIte, Except.mapError, bind, Except.bind, pure,
    Except.pure]

/-- **The proof header's checks pass** on a header that names the selected registration, with
`1 ≤ log T ≤ 28` and `5 ≤ log K_ram ≤ 31`. -/
theorem rv64iCommittedRow_checkProofHeader {expected digest : Vector UInt8 32} {h : Header}
    (hd : digest = expected) (ht : 1 ≤ h.logT.toNat ∧ h.logT.toNat ≤ 28)
    (hr : 5 ≤ h.logKRam.toNat ∧ h.logKRam.toNat ≤ 31) :
    rv64iCommittedRow.checkProofHeader expected digest h = .ok () := by
  have c₁ : ¬logTMax < h.logT.toNat := Nat.not_lt.mpr (ht.2.trans (by decide))
  have c₂ : ¬h.logT.toNat = 0 := by omega
  have c₃ : rv64iCommittedRow.trace.Contains h.logT.toNat := ht
  have c₄ : RamExponentAdmitted h.logKRam.toNat := ⟨hr.1, hr.2.trans (by decide)⟩
  simp only [RegistrationRow.checkProofHeader, hd, ne_eq, not_true_eq_false, c₁, c₂, c₃, c₄,
    ↓reduceIte]

/-- Each digit of at most 6 bits adds at most `2^6` coefficients. -/
private theorem sum_two_pow_le {ds : List ℕ} (h : ∀ d ∈ ds, d ≤ 6) :
    (ds.map (2 ^ ·)).sum ≤ ds.length * 64 := by
  refine (List.sum_le_length_nsmul _ 64 ?_).trans ?_
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by decide) (h d hd)
  · rw [List.length_map, smul_eq_mul]

/-- **The registration binding passes on an admitted committed RV64I header**: its widths pass
Rust's width checks and `1 ≤ log T ≤ 28`. -/
theorem rv64iCommittedRow_checkCompiledGeometry {cm : CommittedMeta}
    (hw : WidthsChecked cm.widths) (ht : 1 ≤ cm.logT ∧ cm.logT ≤ 28) :
    rv64iCommittedRow.checkCompiledGeometry cm.compiledGeometry = .ok () := by
  obtain ⟨⟨-, hb, hbw⟩, ⟨-, hr, hrw⟩⟩ := hw
  have c₃ : rv64iCommittedRow.DigitsFit cm.widths.bytecode ∧
      rv64iCommittedRow.DigitsFit cm.widths.ram :=
    ⟨⟨hb, fun d hd => (hbw d hd).2⟩, ⟨hr, fun d hd => (hrw d hd).2⟩⟩
  have c₄ : rv64iCommittedRow.committedRows.Contains cm.logT := ⟨ht.1, ht.2.trans (by decide)⟩
  have hs := sum_two_pow_le (ds := cm.widths.bytecode ++ cm.widths.ram) fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    exacts [(hbw d hd).2, (hrw d hd).2]
  rw [List.length_append] at hs
  have hS : ((cm.widths.bytecode ++ cm.widths.ram).map (2 ^ ·)).sum ≤ 2 ^ 24 :=
    (hs.trans (Nat.mul_le_mul_right 64 (Nat.add_le_add hb hr))).trans (by decide)
  unfold RegistrationRow.checkCompiledGeometry CommittedMeta.compiledGeometry
  dsimp only
  rw [ite_eq_right (show ¬64 ≤ 0 by decide),
    ite_eq_right (show ¬rv64iCommittedRow.nativeSheetsMax < 2 ^ 0 by decide),
    ite_eq_right (show ¬¬(rv64iCommittedRow.DigitsFit cm.widths.bytecode ∧
      rv64iCommittedRow.DigitsFit cm.widths.ram) from not_not.mpr c₃),
    ite_eq_right (show ¬¬rv64iCommittedRow.committedRows.Contains cm.logT from not_not.mpr c₄),
    ite_eq_right (show ¬(2 ^ 16 < 0 ∨ 2 ^ 24 < _ ∨ 2 ^ 20 < 0) from
      not_or.mpr ⟨by decide, not_or.mpr ⟨Nat.not_lt.mpr hS, by decide⟩⟩),
    ite_eq_right (show ¬rv64iCommittedRow.tilesMax < 0 by decide),
    ite_eq_right (show ¬rv64iCommittedRow.coefficientEntriesMax < _ from Nat.not_lt.mpr hS),
    ite_eq_right (show ¬rv64iCommittedRow.pointerReadEntriesMax < 0 by decide)]

/-- **Within the row's limits, committed admission with the key reader's, the header's and the
registration checks accepts exactly the inputs `committedAdmit` accepts**, with the same
metadata, on a key and a header that name the selected registration and a key that carries no
pad index. The statement holds for every key, in particular for the honest key of an instance
(`HonestKey`). Each premise is needed: a header with RAM exponent 32 that `committedAdmit`
accepts fails the row's RAM mask (`Dimension("RAM")`), and `committedAdmit` reads neither
registration digest nor the pad index. -/
theorem committedAdmitRegistered_eq_ok_iff {expected digest : Vector UInt8 32} {env : KeyEnvelope}
    {dev : CommittedDevice} {h : Header} {cm : CommittedMeta} (lim : WithinCommittedRow dev h)
    (hd : env.descriptor = expected) (hpad : env.padIndex = none) (hh : digest = expected) :
    committedAdmitRegistered expected env dev digest h = .ok cm ↔
      committedAdmit env.key dev h = .ok cm := by
  refine ⟨committedAdmit_of_committedAdmitRegistered, fun passed => ?_⟩
  simp only [committedAdmit, bind_eq_ok, mapError_eq_ok] at passed
  obtain ⟨⟨hm⟩, hv, hc⟩ := passed
  obtain ⟨hp, hb₁, hb₂, hm₂, hx⟩ := CommittedKey.validate_bounds hv
  obtain ⟨ht₁, ht₂, hr, hi, hu, hw, hT⟩ := committedAdmitChecks_bounds hc
  have hreg : env.checkRegistration expected = .ok () := ite_eq_left_of_eq_true _ _ (eq_true hd)
  have hpd : env.checkPadding = .ok () := ite_eq_left_of_eq_true _ _ (eq_true hpad)
  have hread : env.read expected = .ok ⟨hm⟩ := by
    simp only [KeyEnvelope.read, hreg, hv, hpd, rv64iCommittedRow_validateMetadata hp ⟨hb₁, hb₂⟩
      ⟨hm, hm₂⟩, except_mapError_ok, bind, Except.bind, pure, Except.pure]
  simp only [committedAdmitRegistered, bind_eq_ok, mapError_eq_ok]
  exact ⟨⟨hm⟩, hread, (), rv64iCommittedRow_checkProofHeader hh ⟨ht₁, ht₂⟩ ⟨hr, lim.ram⟩, (),
    rv64iCommittedRow_admitGeometry hp ⟨hb₁, hb₂⟩ ⟨hm, hm₂⟩ hx ⟨ht₁, ht₂⟩ hr hi hu lim, cm, hc, (),
    rv64iCommittedRow_checkCompiledGeometry hw (hT ▸ ⟨ht₁, ht₂⟩), rfl⟩

/-! ## Soundness at committed admission with its registration checks -/

variable {s : Shape} (hcfg : s.configuration = .rv64i)

/-- **Committed admission with its key reader's, header's and registration checks at an
instance**: the check on a key envelope, the selected registration's digest and the header's
registration digest `digest`, with the device of the instance's statement and the header of the
instance's exponents and final PC. -/
def committedAdmitRegisteredOfInstance (i : Instance s) (expected : Vector UInt8 32)
    (env : KeyEnvelope) (digest : Vector UInt8 32) : Except RegisteredAdmitError CommittedMeta :=
  committedAdmitRegistered expected env (CommittedDevice.ofInstance i) digest
    (admittedOfInstance hcfg i).header

/-- **The committed RV64I PIOP is sound at the public-admission context**, from committed
admission with its key reader's and registration checks. Let `i` be an epoch-1 instance of
configuration `RV64I`, let the key words of the envelope be the honest key of its program
(`HonestKey`), and let committed admission with the key reader's checks under the selected
registration digest `expected` and the registration checks of the committed RV64I row accept the
envelope with the instance's device and header, returning `cm`. Then public admission accepts
the instance's program with a context `adm` whose committed metadata is `cm`, and at `adm` the
committed stage verifier is round-by-round sound against instances with no halting Sail run,
with the error bound of
`rv64iCommittedStage_haltingSailRun_sound_of_committedAdmit`, from which this follows by
`committedAdmit_of_committedAdmitRegistered`. -/
theorem rv64iCommittedStage_haltingSailRun_sound_of_committedAdmitRegistered {i : Instance s}
    {expected digest : Vector UInt8 32} {env : KeyEnvelope} {cm : CommittedMeta}
    (honest : HonestKey hcfg i env.key)
    (passed : committedAdmitRegisteredOfInstance hcfg i expected env digest = .ok cm) :
    ∃ adm : Admitted, Verifier.admit (rv64iStatement hcfg i.base.statement)
        (admittedOfInstance hcfg i).header = .ok adm ∧ adm.committedMeta = cm ∧
      ∀ {O : OracleBundle} (view : TableView adm O) (mirror : MirrorSet adm.widths)
        (bitsOf : O.Data → BitTable adm)
        (staticOf : O.Data → StaticTable adm.committedMeta.shape)
        (traceOracle : TraceOracle view) (staticOracle : StaticFaceOracle staticOf),
        TableAgrees view bitsOf → StaticEncodes adm staticOf →
        (Choreo.oracleVerifier (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle
            staticOracle).script).rbrSoundness {_z | ∃ n, HaltingSailRun i n} Set.univ
            (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle staticOracle).err ∧
        ∀ path, ∑ c ∈ challengeNodesOn oracleRoles
            (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle staticOracle).spec
            path,
            (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle staticOracle).err c ≤
          (4 * adm.logKRam + 2 * adm.logKBytecode + 2 * adm.program.logImageWords +
            (16 + cycleDegree adm) * adm.logT + view.logTraceSheets + 73 : ℝ≥0∞) /
            Fintype.card F128 :=
  rv64iCommittedStage_haltingSailRun_sound_of_committedAdmit hcfg honest
    (committedAdmit_of_committedAdmitRegistered passed)

end BinaryJoltQed.Piop.Stages
