import BinaryJoltQed.Piop.Stages.Sail.Committed

/-!
# Admission of a committed RV64I program

The soundness theorem of the committed RV64I PIOP (`rv64iCommittedStage_haltingSailRun_sound`,
`Piop/Stages/Sail/Committed.lean`) holds at every admitted context that matches an epoch-1
instance. A committed verifier cannot build that context itself: it holds the program key, not
the program rows and image. This file models the checks that the committed verifier runs on the
key metadata, the device and the header after registration, and shows that a passing check under
trusted key generation gives the context that public admission builds for the instance's program.

`Instance.committedContext` (`Piop/Composition/Full/Proofs/Schedule/Span/KeyProgram.lean`)
already defines a committed context, with stand-in rows built from the key. This file adds the
link from committed admission to the matching honest RV64I admission context.

## Scope

The model is a projection onto decoded RV64I key metadata and single-execution devices.
`committedAdmit` runs the key-word checks of `CommittedKey.validate` itself, which Rust runs when
it reads the key. It omits the surrounding checks: the key reader's registration, padding and
descriptor checks, the proof header's checks and the registration checks of `admit_geometry`
(`crates/binary-jolt-verifier/src/statement/registration.rs:454-484`), which Rust runs before
`check_header_geometry`
(`crates/binary-jolt-verifier/src/statement/registration/native.rs:113-130`),
and the registration binding that Rust runs after it
(`crates/binary-jolt-verifier/src/statement/registration/native.rs:131-138`).
`Piop/Stages/Sail/Registration.lean` models all of them for the committed RV64I row and defines
`committedAdmitRegistered`, which adds them to this check in Rust's order. The key reader's
checks it models are the registration digest
(`crates/binary-jolt-verifier/src/key/staged.rs:58-69`), the continuation padding
(`crates/binary-jolt-verifier/src/key.rs:477-493`) and the descriptor compatibility of the
metadata (`crates/binary-jolt-verifier/src/key.rs:494`). The header's checks are the
registration digest the header carries, the trace exponent and the RAM exponent
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:526-551`). The registration
checks are `Statement::check_cycles` (`crates/binary-jolt-verifier/src/statement.rs:184-191`),
`validate_context` (`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:173-205`)
and `validate_statement_caps`
(`crates/binary-jolt-verifier/src/admission/descriptor/production.rs:95-132`) of
`validate_registration_header`
(`crates/binary-jolt-verifier/src/statement/registration.rs:521-617`). The binding is
`check_compiled_geometry` (`crates/binary-jolt-verifier/src/admission/descriptor/domain.rs:386-418`)
on the compiled geometry of the admitted layout. The two checks accept the same inputs under four
conditions (`committedAdmitRegistered_eq_ok_iff`): the device and header lie within the row's
limits (`WithinCommittedRow`), the key names the selected registration
(`env.descriptor = expected`), the key carries no pad index (`env.padIndex = none`), and the
header names the selected registration (`digest = expected`). Without the first they differ, for
example at a RAM exponent of 32, which `Verifier.admitLayout` admits and the row rejects
(`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:48`); without any of the other
three the registered check rejects inputs that `committedAdmit` accepts.

The model covers only the trace range of the standard rows. Rust checks the trace exponent
against the trace mask of the selected registration row (`check_trace_exponent`,
`crates/binary-jolt-verifier/src/proof.rs:329-340`), and every row except the node's caps it at
`TRACE_MAX = 28` (`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:35`,
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:47`); `committedAdmitChecks` uses
that cap (`fixtureTraceMax`).

The model omits these Rust checks:

* the decoding of the static key (`crates/binary-jolt-verifier/src/key.rs:495`) and the
  verification of the static commitment (`crates/binary-jolt-verifier/src/key.rs:363-374`), which
  read the static key bytes; `Piop/Stages/Sail/Registration.lean` says what `StaticEncodes`
  assumes in their place;
* on the native stream, the family exponent and record checks of
  `validate_registration_header`, which Rust runs only when the stream supplies no record entries
  (`crates/binary-jolt-verifier/src/statement/registration.rs:611-615`); the stream reader
  supplies them (`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:688-691`),
  since it checked the record block when it read it;
* after the registration binding, the comparison of the proof's total byte length with a budget
  derived from the checked geometry
  (`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:616-617`), since the model
  does not carry the encoded length of the proof.

`StaticEncodes` is a premise about the static table at the stage. The equivalence
`admitChecks_committedMeta` is with the Lean model `Verifier.admitChecks`, error for error; it
says nothing about Rust's error values.

## The committed check in Rust

The verifier holds a `ProgramKey` (`crates/binary-jolt-verifier/src/key.rs:344-352`): the inner
program digest, the eight metadata words and the static commitment. Both modes run the same
admission (`CheckedInputs::check_header_geometry` and `check_finish`,
`crates/binary-jolt-verifier/src/statement.rs:649-752`) on `preprocessing.program().metadata()`,
which in committed mode is the key's (`crates/binary-jolt-verifier/src/program.rs:281-286`).
`committedAdmit` runs, in Rust's order:

* the key checks: the profile word (`crates/binary-jolt-verifier/src/key.rs:453-455`), the
  static geometry, `1 ≤ b ≤ 28` and `2 ≤ m ≤ 26`
  (`crates/binary-jolt-verifier/src/commitment.rs:73-100`), the entry PC on the text grid
  (`crates/binary-jolt-verifier/src/key.rs:244-246`) and the aperture of the PC range
  (`crates/binary-jolt-verifier/src/key.rs:247-257`,
  `crates/binary-jolt-arith/src/bytecode/table.rs:96-115`);
* the header and layout checks of public admission, at the key's `b` and lowest address
  (`crates/binary-jolt-verifier/src/statement.rs:665-671`);
* the device checks, against the key's lowest address: no trusted or untrusted advice
  (`committedAdviceCheck`), then the checks of `Verifier.checkMemoryBounds`
  (`crates/binary-jolt-verifier/src/statement.rs:132-170`);
* the I/O range and the image region of the key
  (`crates/binary-jolt-verifier/src/statement.rs:96-117`);
* the code range of the key's PC base and extent
  (`crates/binary-jolt-verifier/src/statement.rs:118-125`);
* `check_final_pc` on the key's grid (`crates/binary-jolt-verifier/src/statement.rs:553-585`);
* the advice regions and the protected words, which Rust computes in `memory.read`
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`), as
  `Verifier.admitChecks` does.

Its result is `CommittedMeta`: the selected key metadata and the derived device values that the
committed scripts read. It does not keep the profile word, the extent or the full memory layout.

After trusted preprocessing, the committed verifier checks nothing that reads the rows or the
image: the image order, nonzero words, address bounds and start of `describe`
(`crates/binary-jolt-verifier/src/program.rs:69-99`), the lowering and encoding of the rows, and
both digests. It recomputes neither the inner digest
(`crates/binary-jolt-verifier/src/program.rs:148-177`) nor the outer digest of the public program
(`crates/binary-jolt-verifier/src/program.rs:227-241`), and it compares no program digest. The
transcript binds the key digest instead (`crates/binary-jolt-verifier/src/transcript.rs:128-129`).
The key reader hashes a domain tag, the format epoch, the envelope version and the registration
digest, in that order (`crates/binary-jolt-verifier/src/key.rs:379-383`), then the key: the inner
digest, the metadata words, the static key and, for a padded key, the continuation extension
(`write_key`, `crates/binary-jolt-verifier/src/key.rs:384-389`,
`crates/binary-jolt-verifier/src/key.rs:293-306`); an RV64I key writes no family list
(`crates/binary-jolt-verifier/src/key.rs:273-276`). The committed prover's
cached-key path does recompute the metadata and the inner digest with `describe` and compares
them with the key's (`crates/binary-jolt-prover/src/key.rs:209-230`).

## The trusted key generation premise

`HonestKey` says that the key's inner digest and metadata are those of the instance's program.
Rust derives them with `describe` (`crates/binary-jolt-verifier/src/program.rs:105-133`), which
`commit_program` calls (`crates/binary-jolt-prover/src/key.rs:396`) on the path from
`derive_program_key` (`crates/binary-jolt-prover/src/key.rs:335-341`). The verifier takes the key
from that trusted pipeline (`crates/binary-jolt-verifier/src/preprocessing.rs:62-69`). The static
commitment is not part of this premise; `StaticEncodes` states it at the stage.

## Main definitions

* `CommittedKey`, `CommittedKey.ofProgram`: the key's inner digest and metadata words, and the
  honest key of a trusted program.
* `CommittedDevice`: the device of a statement without the program, with its advice lengths.
* `CommittedCheckError`, `committedAdviceCheck`: the rejections of the committed admission
  checks, which add Rust's `AdviceNotEmpty` to `AdmissionError`, and the check that the device
  carries no advice, with the helper lemmas `committedAdviceCheck_eq_ok` and
  `committedAdviceCheck_ofStatement`.
* `committedAdmit`: the key-word checks and the committed admission checks, from the key, the
  device and the header, without the registration checks around them.
* `HonestKey`: the key is the honest key of an RV64I instance's program.

## Main statements

* `CommittedKey.ofProgram_validate`: the honest key passes the key checks.
* `CommittedKey.ofProgram_outerDigest`: the honest key determines the outer program digest.
* `admitChecks_committedMeta`: on the honest key, committed admission is the Lean model of public
  admission followed by `Admitted.committedMeta`, with each `AdmissionError` injected as
  `CommittedCheckError.admission`.
* `committedAdmit_admit`: a passing committed check on an instance's honest key gives the context
  public admission builds for the instance's program, with the check's metadata, and that
  context matches the instance.
* `rv64iCommittedStage_haltingSailRun_sound_of_committedAdmit`: the committed RV64I PIOP is
  round-by-round sound at that public-admission context.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Verifier (Admitted AdmissionError PublicIo Statement
  TrustedProgram admitChecks admitLayout checkFinalPc adviceRegionsCheck protectedWordsOf
  ramStart)
open BinaryJoltQed.Verifier.Decode (Header fixtureTraceMax logTMax)
open BinaryJoltQed.Verifier.Transcript (F128 le64 rv64iProfileWord)
open BinaryJoltQed.Spec.Epoch1 (HaltingSailRun Instance Shape)
open scoped ENNReal

/-! ## The program key -/

/-- **The verifying key of a committed RV64I program**, without its static commitment: the inner
program digest and the eight metadata words in key order (`ProgramMetadata::words`,
`crates/binary-jolt-verifier/src/key.rs:260-271`), decoded and without continuation padding. The
static commitment enters the stage as the static table (`StaticEncodes`). -/
structure CommittedKey where
  /-- The inner SHA3-256 digest of the text and the image. -/
  programDigest : Vector UInt8 32
  /-- The profile word. -/
  profile : UInt64
  /-- `pc_base`, the PC of row 0. -/
  pcBase : UInt64
  /-- `b = log K_bytecode`. -/
  logKBytecode : ℕ
  /-- The extent, one past the highest valid row. -/
  extent : ℕ
  /-- `lowest_address`, the lowest RAM byte address. -/
  lowestAddress : UInt64
  /-- `image_start`, the RAM word of the first image word. -/
  imageStart : ℕ
  /-- `m = log_image_words`. -/
  logImageWords : ℕ
  /-- `entry_pc`, the PC of the first cycle. -/
  entryPc : UInt64

/-- **The inner program digest** of a trusted RV64I program: SHA3-256 of its valid rows in PC
order and its image words. `crates/binary-jolt-verifier/src/program.rs:148-177` -/
def _root_.BinaryJoltQed.Verifier.TrustedProgram.innerDigest (p : TrustedProgram) :
    Vector UInt8 32 :=
  let text := Verifier.ProgramDigest.nativeRows p.lowestAddress
    (p.rows.toRows p.pcBase p.logKBytecode)
  let bytes := Verifier.ProgramDigest.programPreimage .rv64i p.lowestAddress text p.image
  ⟨(VCVio.Algorithms.Keccak.sha3Digest256 bytes).data,
    VCVio.Algorithms.Keccak.sha3Digest256_size bytes⟩

/-- **The honest key of a trusted program**: the inner digest and the metadata `describe` derives
(`crates/binary-jolt-verifier/src/program.rs:105-133`). -/
def CommittedKey.ofProgram (p : TrustedProgram) : CommittedKey where
  programDigest := p.innerDigest
  profile := rv64iProfileWord
  pcBase := p.pcBase
  logKBytecode := p.logKBytecode
  extent := p.extent
  lowestAddress := p.lowestAddress
  imageStart := p.imageStart
  logImageWords := p.logImageWords
  entryPc := p.entryPc

/-- **The outer program digest a key determines**: SHA3-256 of the domain tag, the inner digest
and the eight metadata words, the digest `PublicProgram::new` computes. The committed verifier
does not compute it. `crates/binary-jolt-verifier/src/program.rs:227-241` -/
def CommittedKey.outerDigest (key : CommittedKey) : Vector UInt8 32 :=
  let metadata := [key.profile, key.pcBase, key.logKBytecode.toUInt64, key.extent.toUInt64,
    key.lowestAddress, key.imageStart.toUInt64, key.logImageWords.toUInt64, key.entryPc]
  let bytes := metadata.foldl (fun bytes word => bytes ++ le64 word)
    ("binary-jolt-public-program-f128-ud-v1".toUTF8 ++ ⟨key.programDigest.toArray⟩)
  ⟨(VCVio.Algorithms.Keccak.sha3Digest256 bytes).data,
    VCVio.Algorithms.Keccak.sha3Digest256_size bytes⟩

/-- **The honest key determines the program's outer digest**: the digest of `CommittedKey.ofProgram
p` is the one `Verifier.TrustedProgram` caches for `p`, since the outer hash reads only the
inner digest and the metadata words. -/
theorem CommittedKey.ofProgram_outerDigest (p : TrustedProgram) :
    (CommittedKey.ofProgram p).outerDigest = p.digest := by
  rw [p.digest_eq]
  unfold CommittedKey.outerDigest Verifier.BytecodeRows.publicDigest
  apply congrArg fun b => (⟨(VCVio.Algorithms.Keccak.sha3Digest256 b).data,
    VCVio.Algorithms.Keccak.sha3Digest256_size b⟩ : Vector UInt8 32)
  have hm : Bytecode.Configuration.rv64i.m = false := rfl
  have hz : Bytecode.Configuration.rv64i.zicclsm = false := rfl
  unfold Verifier.ProgramDigest.publicPreimage
  simp only [CommittedKey.ofProgram, p.extent_eq, rv64iProfileWord, TrustedProgram.imageStart,
    TrustedProgram.logImageWords, hm, hz, Bool.false_eq_true, ite_false, ByteArray.append_empty]
  rfl

/-! ## The key checks -/

/-- The rejections of a program key:
`KeyError` (`crates/binary-jolt-verifier/src/error.rs::KeyError`) for the checks
of `ProgramKey::read_under` and `ProgramMetadata::validate_words`. -/
inductive CommittedKeyError where
  /-- `Profile`: the profile word is not RV64I's. -/
  | profile
  /-- `BytecodeDimension`: `b` lies outside `1..=28`. -/
  | bytecodeDimension
  /-- `ImageDimension`: `m` lies outside `2..=26`. -/
  | imageDimension
  /-- `PcAlignment`: the entry PC or the PC base is not 4-aligned. -/
  | pcAlignment
  /-- `Extent`: the extent exceeds `2^b`. -/
  | extent
  /-- `BaseOverflow`: the `2^b` rows pass `2^64`. -/
  | baseOverflow
  /-- `PadPredecessor`: the key carries a continuation pad index, which RV64I does not admit. -/
  | padPredecessor

/-- **The key checks**, in Rust's order: the profile word
(`crates/binary-jolt-verifier/src/key.rs:453-455`), the static geometry
(`crates/binary-jolt-verifier/src/commitment.rs:73-100`), the entry PC
(`crates/binary-jolt-verifier/src/key.rs:244-246`) and the aperture
(`crates/binary-jolt-verifier/src/key.rs:247-257`,
`crates/binary-jolt-arith/src/bytecode/table.rs:96-115`). A passing check returns `m ≥ 2`, which
the committed metadata records. -/
def CommittedKey.validate (key : CommittedKey) :
    Except CommittedKeyError (PLift (2 ≤ key.logImageWords)) :=
  if key.profile ≠ rv64iProfileWord then .error .profile
  else if key.logKBytecode = 0 ∨ 28 < key.logKBytecode then .error .bytecodeDimension
  else if hm : key.logImageWords < 2 ∨ 26 < key.logImageWords then .error .imageDimension
  else if key.entryPc.toNat % 4 ≠ 0 then .error .pcAlignment
  else if key.pcBase.toNat % 4 ≠ 0 then .error .pcAlignment
  else if 2 ^ key.logKBytecode < key.extent then .error .extent
  else if 2 ^ 64 < key.pcBase.toNat + 4 * 2 ^ key.logKBytecode then .error .baseOverflow
  else .ok ⟨by omega⟩

/-- **The honest key passes the key checks**: a trusted program has `1 ≤ b ≤ 28`, an image
exponent of at most 26, an aligned entry PC, an aligned and non-wrapping PC range, and an extent
of at most `2^b`. -/
theorem CommittedKey.ofProgram_validate (p : TrustedProgram) :
    (CommittedKey.ofProgram p).validate = .ok ⟨two_le_logImageWords p⟩ := by
  have hm : 2 ≤ p.logImageWords := two_le_logImageWords p
  have hm' : p.logImageWords ≤ 26 := p.imageOk.2.2.2.2
  have hx : p.extent ≤ 2 ^ p.logKBytecode := by
    rw [p.extent_eq, ← p.sized.2.2.2.2.2.2.2.2.2]
    exact bytecodeRows_extent_le_size p.rows
  have ha : p.pcBase.toNat % 4 = 0 := p.pcRange.aligned
  have hf : p.pcBase.toNat + 4 * 2 ^ p.logKBytecode ≤ 2 ^ 64 := p.pcRange.fits
  have hb := p.dimension
  have he := p.entryAligned
  have c₁ : ¬(p.logKBytecode = 0 ∨ 28 < p.logKBytecode) := by omega
  have c₂ : ¬(p.logImageWords < 2 ∨ 26 < p.logImageWords) := by omega
  have c₃ : ¬2 ^ p.logKBytecode < p.extent := by omega
  have c₄ : ¬2 ^ 64 < p.pcBase.toNat + 4 * 2 ^ p.logKBytecode := by omega
  unfold CommittedKey.validate
  simp only [CommittedKey.ofProgram, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte, c₁,
    c₂, c₃, c₄, he, ha]

/-! ## The committed admission check -/

/-- **The device of a statement**: `device.memory_layout`, the inputs, the outputs, the panic
bit and the lengths of the trusted and untrusted advice, which the committed verifier receives
with no program. The advice enters admission only through its lengths: the statement caps bound
the untrusted advice length
(`crates/binary-jolt-verifier/src/admission/descriptor/production.rs:109-114`), and
`Statement::check_device` rejects nonempty advice
(`crates/binary-jolt-verifier/src/statement.rs:137-140`). -/
structure CommittedDevice where
  /-- `device.memory_layout`. -/
  memoryLayout : BinaryJoltQed.Verifier.Transcript.MemoryLayout
  /-- `device.inputs`. -/
  inputs : ByteArray
  /-- `device.outputs`. -/
  outputs : ByteArray
  /-- `device.panic`. -/
  panic : Bool
  /-- The length of `device.trusted_advice` in bytes. -/
  trustedAdviceLen : ℕ
  /-- The length of `device.untrusted_advice` in bytes. -/
  untrustedAdviceLen : ℕ

/-- The device of a verifier statement, which carries no advice (`Verifier.Statement`). -/
def CommittedDevice.ofStatement (st : Statement) : CommittedDevice :=
  ⟨st.memoryLayout, st.inputs, st.outputs, st.panic, 0, 0⟩

/-- **The rejections of the committed admission checks**: Rust's `AdviceNotEmpty`
(`crates/binary-jolt-verifier/src/error.rs::BinaryJoltVerifierError`), for which the Lean model
`AdmissionError` has no constructor, or a check of that model. -/
inductive CommittedCheckError where
  /-- `AdviceNotEmpty`: the device carries trusted or untrusted advice. -/
  | adviceNotEmpty
  /-- A check of `Verifier.admitChecks` fails. -/
  | admission (e : AdmissionError)

/-- **The advice check** of `Statement::check_device`
(`crates/binary-jolt-verifier/src/statement.rs:137-140`): the single-execution statement carries
no trusted and no untrusted advice. -/
def committedAdviceCheck (dev : CommittedDevice) : Except CommittedCheckError Unit :=
  if dev.trustedAdviceLen = 0 ∧ dev.untrustedAdviceLen = 0 then .ok () else .error .adviceNotEmpty

/-- A device that passes the advice check carries no advice. -/
theorem committedAdviceCheck_eq_ok {dev : CommittedDevice} {u : Unit}
    (passed : committedAdviceCheck dev = .ok u) :
    dev.trustedAdviceLen = 0 ∧ dev.untrustedAdviceLen = 0 := by
  unfold committedAdviceCheck at passed
  split_ifs at passed with h
  · exact h

/-- The device of a verifier statement passes the advice check. -/
theorem committedAdviceCheck_ofStatement (st : Statement) :
    committedAdviceCheck (CommittedDevice.ofStatement st) = .ok () :=
  rfl

/-- **The device checks at the key's lowest address** (`Statement::check_device`,
`crates/binary-jolt-verifier/src/statement.rs:141-170`, after the advice check at lines 137-140,
`committedAdviceCheck`):
the checks of `Verifier.checkMemoryBounds`, with the lowest address of the key in place of the
program's. -/
def committedMemoryBounds (key : CommittedKey) (dev : CommittedDevice) (logKRam : ℕ) :
    Except AdmissionError Unit := do
  let m := dev.memoryLayout
  let canonical ← m.canonical.mapError .memoryLayout
  if canonical.words ≠ m.words then throw .nonCanonicalMemoryLayout
  if key.lowestAddress.toNat ≠ m.lowestAddress then throw .lowestAddressMismatch
  let maxRamK ← m.maxRamK.mapError .ramBound
  if Nat.log2 maxRamK < logKRam then throw .ramTooLarge
  if m.maxInputSize.toNat < dev.inputs.size then throw .inputsTooLong
  if m.maxOutputSize.toNat < dev.outputs.size then throw .outputsTooLong

/-- **The admission checks of the committed verifier after registration** on a key, a device
and a header: the checks of `Verifier.admitChecks`, in the same order, with every program field
read from the key's metadata (`CheckedInputs::check_header_geometry`, `check_finish`,
`crates/binary-jolt-verifier/src/statement.rs:649-752`), with the advice check of
`Statement::check_device` before the device checks. Rust runs the registration checks of
`admit_geometry` first (`crates/binary-jolt-verifier/src/statement/registration.rs:454-484`,
called at `crates/binary-jolt-verifier/src/statement/registration/native.rs:113-122`); this
function omits them, so it accepts some inputs that Rust rejects, for example a RAM exponent of
32 (`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:48`). The result is
`CommittedMeta`: the selected key metadata, the header's trace exponent and final PC, the
device's panic bit, inputs and outputs, and the chunk widths, I/O indices and protected words
that admission computes. -/
def committedAdmitChecks (key : CommittedKey) (hm : 2 ≤ key.logImageWords) (dev : CommittedDevice)
    (h : Header) :
    Except CommittedCheckError CommittedMeta := do
  let logT := h.logT.toNat
  if logT = 0 then throw (.admission .traceExponentZero)
  if logTMax < logT then throw (.admission .traceExponentTooLarge)
  if fixtureTraceMax < logT then throw (.admission .traceOutsideRegistration)
  let logKRam := h.logKRam.toNat
  let ⟨w, hw⟩ ←
    (admitLayout logT key.logKBytecode logKRam key.lowestAddress.toNat).mapError .admission
  committedAdviceCheck dev
  (committedMemoryBounds key dev logKRam).mapError .admission
  let floor ← (dev.memoryLayout.remapped ramStart).mapError fun e => .admission (.publicIo e)
  match PublicIo.of dev.memoryLayout dev.inputs dev.outputs with
  | .error e => throw (.admission (.publicIo e))
  | .ok io =>
  if 2 ^ logKRam < io.maskEnd then throw (.admission .ioRangeTooLarge)
  else if key.imageStart < floor then throw (.admission .imageInsideIo)
  else if him : 2 ^ logKRam < key.imageStart + 2 ^ key.logImageWords then
    throw (.admission .imageOutsideRam)
  else if key.pcBase.toNat < dev.memoryLayout.lowestAddress ∨
      2 ^ logKRam < (key.pcBase.toNat - dev.memoryLayout.lowestAddress + 4 * key.extent + 7) / 8
    then throw (.admission .codeOutsideRam)
  else
    let ⟨hfin⟩ ← (checkFinalPc key.pcBase key.logKBytecode h.finalPc).mapError .admission
    match adviceRegionsCheck dev.memoryLayout (2 ^ logKRam) with
    | some (some e) => throw (.admission (.protectionLayout e))
    | some none => throw (.admission .adviceRegion)
    | none =>
    match protectedWordsOf dev.memoryLayout key.pcBase.toNat key.extent (2 ^ logKRam) with
    | .error e => throw (.admission (.protectionLayout e))
    | .ok pw =>
    pure
      { logT := logT, widths := w, lowestAddress := key.lowestAddress, pcBase := key.pcBase,
        entryPc := key.entryPc, finalPc := h.finalPc, imageStart := key.imageStart,
        logImageWords := key.logImageWords, imageGeTwo := hm,
        imageInRam := hw.2.1.2.2.1 ▸ Nat.le_of_not_lt him,
        finalChecked := by rw [hw.2.1.2.2.2]; exact hfin, panic := dev.panic, io := io,
        inputs := dev.inputs, outputs := dev.outputs, protectedWords := pw }

/-- The rejections of committed admission: a key check or an admission check. -/
inductive CommittedAdmitError where
  /-- A key check fails. -/
  | key (e : CommittedKeyError)
  /-- An admission check fails. -/
  | admission (e : CommittedCheckError)

/-- **Committed admission without the registration checks**: the key checks that Rust runs when it
reads the key words (`crates/binary-jolt-verifier/src/key.rs:453-473`), then the admission checks on
the key's metadata, the device and the header. It omits the key reader's registration, padding and
descriptor checks (`crates/binary-jolt-verifier/src/key/staged.rs:58-69`,
`crates/binary-jolt-verifier/src/key.rs:477-494`), the proof header's checks, the registration
checks of `admit_geometry` (`crates/binary-jolt-verifier/src/statement/registration.rs:454-484`) and
the registration binding, which `committedAdmitRegistered` adds, and it reads no static key bytes,
so it models neither the decoding of the static key nor the replay of its commitment
(`crates/binary-jolt-verifier/src/key.rs:495`, `crates/binary-jolt-verifier/src/key.rs:363-374`).
-/
def committedAdmit (key : CommittedKey) (dev : CommittedDevice) (h : Header) :
    Except CommittedAdmitError CommittedMeta := do
  let ⟨hm⟩ ← key.validate.mapError .key
  (committedAdmitChecks key hm dev h).mapError .admission

/-- On the honest key, committed admission is its admission checks. -/
theorem committedAdmit_ofProgram (p : TrustedProgram) (dev : CommittedDevice) (h : Header) :
    committedAdmit (CommittedKey.ofProgram p) dev h =
      (committedAdmitChecks (CommittedKey.ofProgram p) (two_le_logImageWords p) dev h).mapError
        .admission := by
  unfold committedAdmit
  rw [CommittedKey.ofProgram_validate]
  rfl

/-- On the honest key, the device checks are those of `Verifier.checkMemoryBounds`. -/
theorem checkMemoryBounds_committed (st : Statement) (logKRam : ℕ) :
    Verifier.checkMemoryBounds st logKRam =
      committedMemoryBounds (CommittedKey.ofProgram st.program) (CommittedDevice.ofStatement st)
        logKRam :=
  rfl

/-- Relabelling the errors keeps a success. -/
theorem except_mapError_ok {ε ε' α : Type} (f : ε → ε') (a : α) :
    (Except.ok a : Except ε α).mapError f = .ok a :=
  rfl

/-- **On the honest key, committed admission is public admission.** The admission checks of the
committed verifier on the key of a statement's program and the statement's device accept or reject
as the Lean model `Verifier.admitChecks` does on the statement, with each `AdmissionError` injected
as `CommittedCheckError.admission`; on acceptance they return the committed metadata of the context
`Verifier.admitChecks` builds. The statement's device carries no advice, so the advice check passes.
Both sides start after the registration checks of `admit_geometry`
(`crates/binary-jolt-verifier/src/statement/registration.rs:454-484`), so the equality says nothing
about those checks or about Rust's error values. -/
theorem admitChecks_committedMeta (st : Statement) (hdr : Header) :
    ((admitChecks st hdr).map Admitted.committedMeta).mapError .admission =
      committedAdmitChecks (CommittedKey.ofProgram st.program) (two_le_logImageWords st.program)
        (CommittedDevice.ofStatement st) hdr := by
  unfold admitChecks committedAdmitChecks
  rw [committedAdviceCheck_ofStatement]
  simp only [← checkMemoryBounds_committed]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  dsimp only [CommittedKey.ofProgram, CommittedDevice.ofStatement]
  by_cases h0 : hdr.logT.toNat = 0
  · simp only [h0, ↓reduceIte]
    rfl
  by_cases h31 : logTMax < hdr.logT.toNat
  · simp only [h0, h31, ↓reduceIte]
    rfl
  by_cases h28 : fixtureTraceMax < hdr.logT.toNat
  · simp only [h0, h31, h28, ↓reduceIte]
    rfl
  simp only [h0, h31, h28, ↓reduceIte]
  generalize admitLayout _ _ _ _ = layout
  cases layout with
  | error => rfl
  | ok w =>
  dsimp only
  generalize Verifier.checkMemoryBounds _ _ = memory
  cases memory with
  | error => rfl
  | ok =>
  dsimp only
  generalize st.memoryLayout.remapped ramStart = floor
  cases floor with
  | error => rfl
  | ok floor =>
  dsimp only [except_mapError_ok]
  split
  · rename_i he
    simp only [he]
    rfl
  rename_i io hio
  simp only [hio]
  by_cases c₁ : 2 ^ hdr.logKRam.toNat < io.maskEnd
  · simp only [c₁, ↓reduceIte, ↓reduceDIte]
    rfl
  by_cases c₂ : st.program.imageStart < floor
  · simp only [c₁, c₂, ↓reduceIte, ↓reduceDIte]
    rfl
  by_cases c₃ : 2 ^ hdr.logKRam.toNat < st.program.imageStart + 2 ^ st.program.logImageWords
  · simp only [c₁, c₂, c₃, ↓reduceIte, ↓reduceDIte]
    rfl
  by_cases c₄ : st.program.pcBase.toNat < st.memoryLayout.lowestAddress ∨
      2 ^ hdr.logKRam.toNat < (st.program.pcBase.toNat - st.memoryLayout.lowestAddress +
        4 * st.program.extent + 7) / 8
  · simp only [c₁, c₂, c₃, c₄, ↓reduceIte, ↓reduceDIte]
    rfl
  simp only [c₁, c₂, c₃, c₄, ↓reduceIte, ↓reduceDIte]
  generalize checkFinalPc _ _ _ = final
  cases final with
  | error => rfl
  | ok final =>
  obtain ⟨final⟩ := final
  dsimp only
  generalize adviceRegionsCheck _ _ = advice
  cases advice with
  | some advice => cases advice <;> rfl
  | none =>
  dsimp only
  split
  · rename_i he
    simp only [he]
    rfl
  rename_i pw hpw
  simp only [hpw]
  rfl

/-! ## Committed admission of an RV64I instance -/

variable {s : Shape} (hcfg : s.configuration = .rv64i)

/-- **Trusted key generation for an RV64I instance.** The key's inner digest and its metadata
words are those of the instance's program read at RV64I. This is the trust premise of committed
mode: no verifier check gives it. Rust derives the key from the program with `describe`
(`crates/binary-jolt-verifier/src/program.rs:105-133`), which `commit_program` calls
(`crates/binary-jolt-prover/src/key.rs:396`) on the path from `derive_program_key`
(`crates/binary-jolt-prover/src/key.rs:335-341`), and the verifier retains a key that it derived
or that the trusted pipeline supplied (`crates/binary-jolt-verifier/src/preprocessing.rs:62-69`).
The premise says nothing about the static commitment, which `StaticEncodes` covers. -/
def HonestKey (i : Instance s) (key : CommittedKey) : Prop :=
  key = CommittedKey.ofProgram (rv64iTrustedProgram hcfg i.base.statement.program)

/-- The device of an instance's statement, which carries no advice. -/
def CommittedDevice.ofInstance (i : Instance s) : CommittedDevice :=
  ⟨i.statement.memoryLayout, i.statement.inputs, i.statement.outputs, i.statement.panic, 0, 0⟩

/-- **Committed admission at an instance**: the check on a key, with the device of the instance's
statement and the header of the instance's trace exponent, RAM exponent and final PC. -/
def committedAdmitOfInstance (i : Instance s) (key : CommittedKey) :
    Except CommittedAdmitError CommittedMeta :=
  committedAdmit key (CommittedDevice.ofInstance i) (admittedOfInstance hcfg i).header

/-- The statement of an RV64I instance read at RV64I carries the instance's fields. -/
theorem rv64iStatement_matchesInstance (i : Instance s) :
    StatementMatchesInstance i (rv64iStatement hcfg i.base.statement) := by
  rw [(admitBase_fields i.checked).1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Committed admission gives public admission.** Let the key be the honest key of an RV64I
instance's program (`HonestKey`), and let committed admission accept the key, the device of the
instance's statement and a header with the shape's trace and RAM exponents and the instance's
final PC. Then public admission (`Verifier.admit`) accepts the instance's statement read at
RV64I and the header, the context it builds has the committed metadata that committed admission
returned, and that context matches the instance. -/
theorem committedAdmit_admit {i : Instance s} {key : CommittedKey} {hdr : Header}
    {cm : CommittedMeta} (honest : HonestKey hcfg i key) (ht : hdr.logT.toNat = s.logT)
    (hr : hdr.logKRam = s.logKRam) (hf : hdr.finalPc = i.finalPc)
    (passed : committedAdmit key (CommittedDevice.ofInstance i) hdr = .ok cm) :
    ∃ adm, Verifier.admit (rv64iStatement hcfg i.base.statement) hdr = .ok adm ∧
      adm.committedMeta = cm ∧ AdmittedMatchesInstance hcfg i adm := by
  have hdev : CommittedDevice.ofInstance i =
      CommittedDevice.ofStatement (rv64iStatement hcfg i.base.statement) := by
    rw [(admitBase_fields i.checked).1]
    rfl
  have eq : ((admitChecks (rv64iStatement hcfg i.base.statement) hdr).map
      Admitted.committedMeta).mapError .admission =
      committedAdmitChecks (CommittedKey.ofProgram (rv64iTrustedProgram hcfg
        i.base.statement.program)) (two_le_logImageWords _)
        (CommittedDevice.ofStatement (rv64iStatement hcfg i.base.statement)) hdr :=
    admitChecks_committedMeta _ hdr
  rw [honest, hdev, committedAdmit_ofProgram, ← eq] at passed
  cases h : admitChecks (rv64iStatement hcfg i.base.statement) hdr with
  | error e =>
    rw [h] at passed
    cases passed
  | ok adm =>
    rw [h] at passed
    have accepted : Verifier.admit (rv64iStatement hcfg i.base.statement) hdr = .ok adm := by
      unfold Verifier.admit
      rw [h]
      rfl
    exact ⟨adm, accepted, Except.ok.inj passed,
      admit_matchesInstance hcfg (rv64iStatement_matchesInstance hcfg i) ht hr hf accepted⟩

/-- **Committed admission at an instance gives public admission**: `committedAdmit_admit` at the
header of the instance's dimensions and final PC. -/
theorem committedAdmitOfInstance_admit {i : Instance s} {key : CommittedKey} {cm : CommittedMeta}
    (honest : HonestKey hcfg i key) (passed : committedAdmitOfInstance hcfg i key = .ok cm) :
    ∃ adm, Verifier.admit (rv64iStatement hcfg i.base.statement)
        (admittedOfInstance hcfg i).header = .ok adm ∧
      adm.committedMeta = cm ∧ AdmittedMatchesInstance hcfg i adm := by
  have m := admittedOfInstance_matches hcfg i
  refine committedAdmit_admit hcfg honest m.logT ?_ m.finalPc passed
  apply UInt8.toNat_inj.mp
  exact (UInt8.toNat_ofNatLT).trans (admitBase_fields i.checked).2.2.2.1

/-! ## Soundness at committed admission -/

/-- **The committed RV64I PIOP is sound at the public-admission context.** Let `i` be an epoch-1
instance of configuration `RV64I`, let the key be the honest key of its program (`HonestKey`,
trusted key generation), and let committed admission accept the key with the instance's device
and header, returning the metadata `cm`. Then public admission accepts the instance's program
with a context `adm` whose committed metadata is `cm` (`adm.committedMeta = cm`). At `adm`, for
every trace view and bit table that read the same committed data (`TableAgrees`) and every
static table that is the honest key's (`StaticEncodes`): if `i` has no halting Sail run, the
committed stage verifier is round-by-round sound, with the errors along every run summing to at
most `(4a + 2b + 2m + (16 + D) t + s + 73) / |F|` (`rv64iCommittedStage_haltingSailRun_sound`).

The theorem is stated at this witness `adm`, not at every context with metadata `cm`. To
generalize it one would need that the committed script depends on the context only through
`committedMeta`, and also a way to carry `StaticEncodes` to the honest program: two contexts with
equal `committedMeta` can hold different rows and images, and `StaticEncodes` reads them.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) -/
theorem rv64iCommittedStage_haltingSailRun_sound_of_committedAdmit {i : Instance s}
    {key : CommittedKey} {cm : CommittedMeta} (honest : HonestKey hcfg i key)
    (passed : committedAdmitOfInstance hcfg i key = .ok cm) :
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
            Fintype.card F128 := by
  obtain ⟨adm, accepted, hcm, m⟩ := committedAdmitOfInstance_admit hcfg honest passed
  exact ⟨adm, accepted, hcm, fun view mirror bitsOf staticOf traceOracle staticOracle agrees
    encodes => rv64iCommittedStage_haltingSailRun_sound m view mirror bitsOf staticOf traceOracle
    staticOracle agrees encodes⟩

end BinaryJoltQed.Piop.Stages
