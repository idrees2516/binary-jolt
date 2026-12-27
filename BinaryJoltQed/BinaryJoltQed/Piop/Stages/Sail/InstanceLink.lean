import BinaryJoltQed.Piop.Stages.Sail.BaseStart
import BinaryJoltQed.Spec.Defs.Instance.Admission
import BinaryJoltQed.Run.Sail.Offset

/-!
# The admitted context of a plain RV64I public instance

The stage layer runs the plain RV64I PIOP over a `Verifier.Admitted` context, while the public
relation `Spec.Epoch1.HaltingSailRun` is stated over an epoch-1 instance `Spec.Epoch1.Instance s`,
whose statement is configured and whose base passed `Spec.admitBase`. This file builds the
admitted context of an instance of configuration `RV64I` and transfers to it the facts the lift
of a proved table to a Sail run takes as premises: the source program is aligned, lists no M
instruction and lists every valid row, the Sail start represents the initial machine state, and
every code word is protected.

The lift itself is `rv64iPre_admissibleSailRun` (`Piop/Stages/Sail/CoreLift.lean`), stated over
an admitted context, and `AdmittedMatchesInstance.admissibleSailRun_iff` moves its conclusion
back to the form that `Spec.Epoch1.PublicRun` reads. The start facts come from
`startAndCodeOfBase` (`Piop/Stages/Sail/BaseStart.lean`).

The configuration must be `RV64I`. With M or Zicclsm the configured rows carry `ADVICE` rows
and crossing accesses that the plain RV64I PIOP does not constrain, so every statement here takes
`s.configuration = .rv64i` as a premise.

## Main definitions

* `rv64iTrustedProgram`, `rv64iStatement`: a configured program and statement read at RV64I.
* `admittedOfInstance`: the admitted context of an RV64I instance.
* `AdmittedMatchesInstance`: an admitted context whose statement, widths, I/O, trace exponent and
  final PC are those of an instance.

## Main statements

* `admitBase_fields`: what a successful `Spec.admitBase` records about its base.
* `instanceSourceFacts`: the source of an RV64I instance is aligned, has no M instruction and
  lists every valid row.
* `admittedOfInstance_matches`: the admitted context of an instance matches it.
* `AdmittedMatchesInstance.sourceFacts`, `AdmittedMatchesInstance.startFacts`,
  `AdmittedMatchesInstance.admissibleSailRun_iff`: the premises and the conclusion of the lift,
  moved between a matching admitted context and the instance.

## Implementation notes

The admitted public rows have type `PublicRows a (Tables.logKBytecode widths)`, while the base's
rows have type `PublicRows a b` with `b` the program's bytecode exponent; the two exponents are
equal only propositionally (`Admitted.bytecode`). `AdmittedMatchesInstance.transport` moves any
statement about the window and the public rows across this equality once, so the other
statements need no cast.

`admittedOfInstance` does not come from `Verifier.admit`, which a valid instance need not pass:
`Verifier.admit` caps the trace exponent at 28 while `Spec.admitBase` admits up to 31. When the
trace exponent is at most 28, `Verifier.admit` accepts the instance and builds a matching
context (`admit_ofInstance`, `Piop/Stages/Sail/Admit.lean`). The context takes the digest that
its rows, image and metadata determine. That digest hashes the rows read back from the encoding
and the instance's digest hashes its source listing, but at RV64I the two hash the same bytes
(`rv64i_programDigest_eq`). The stage layer does not read the commitment bytes of the header, so
the context takes empty ones.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Bytecode (BytecodeRow Configuration)
open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Rv64i (CodeWord Instr Program Represents Window Word)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Spec (BaseAdmitted ConfiguredProgram ConfiguredStatement ramImage ramWindow)
open BinaryJoltQed.Spec.Epoch1 (Instance Shape)
open BinaryJoltQed.Machine.Run (AdmissibleSailRun)

/-! ## Base admission and RV64I rows -/

/-- **What base admission records.** A successful `Spec.admitBase` at trace exponent `logT`, RAM
exponent `logKRam` and final PC `finalPc` keeps the statement, the trace exponent and the final
PC, takes RAM exponent `logKRam`, passes the memory check, and fits the I/O mask and the image
region in the `2^logKRam` RAM words.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem admitBase_fields {cfg : Configuration} {statement : ConfiguredStatement cfg}
    {logT logKRam : ℕ} {finalPc : UInt64} {base : BaseAdmitted cfg}
    (accepted : Spec.admitBase statement logT logKRam finalPc = .ok base) :
    base.statement = statement ∧ base.traceExponent = logT ∧ base.finalPc = finalPc ∧
      base.logKRam = logKRam ∧ Spec.checkMemoryBounds base.statement logKRam = .ok () ∧
      base.io.maskEnd ≤ 2 ^ logKRam ∧
      base.statement.program.imageStart + 2 ^ base.statement.program.logImageWords ≤
        2 ^ logKRam := by
  unfold Spec.admitBase Spec.checkFinish at accepted
  cases layout : Verifier.admitLayout logT statement.program.logKBytecode logKRam
      statement.program.lowestAddress.toNat <;>
    simp only [layout, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at accepted
  case error => repeat' first | contradiction | split at accepted
  case ok widths =>
    cases memory : Spec.checkMemoryBounds statement logKRam <;> rw [memory] at accepted <;>
      repeat' first | contradiction | split at accepted
    cases accepted
    exact ⟨rfl, rfl, rfl, widths.property.2.1.2.2.1, memory, Nat.le_of_not_lt (by assumption),
      Nat.le_of_not_lt (by assumption)⟩

/-- **RV64I lowering is `rowOf`.** At configuration `RV64I`, an instruction that lowers is not
an M instruction, and its row is the plain RV64I row `rowOf`.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem configuredLower_rv64i {cfg : Configuration} (hcfg : cfg = .rv64i) {low pc : Word}
    {i : Instr} {row : BytecodeRow} (h : Rv64i.Configured.lower cfg low pc i = some row) :
    i.inM = false ∧ row = Rv64i.rowOf low pc i := by
  subst hcfg
  unfold Rv64i.Configured.lower at h
  split at h
  · cases h
  rename_i hm
  have base : i.inM = false := by
    cases hi : i.inM
    · rfl
    · exact absurd (by rw [hi]; rfl) hm
  refine ⟨base, ?_⟩
  dsimp only at h
  split at h
  · cases base
  · cases base
  · exact (Option.some.inj h).symm

/-- A row that the public rows store under configuration `RV64I` is stored in the sense of the
plain RV64I rows: the configured selectors, kind digits and flags are those of RV64I. -/
theorem storesRow_of_configured_rv64i {cfg : Configuration} (hcfg : cfg = .rv64i) {a b : ℕ}
    {pub : PublicRows a b} {k : Fin (2 ^ b)} {row : BytecodeRow}
    (h : Constraints.Run.StoresRow cfg pub k row) : Protocol.StoresRow pub k row := by
  subst hcfg
  exact ⟨h.valid, h.variant, h.shiftKind, h.accessKind, h.keyKind, h.branch, h.store, h.rs1_lt,
    h.rs2_lt, h.rd_lt, h.rs1, h.rs2, h.rd, h.imm, h.pcImm⟩

/-- Configured source rows at `RV64I` are plain RV64I source rows: each valid row stores the
`rowOf` row of an instruction outside M with an even offset. -/
theorem sourceRows_of_configured_rv64i {cfg : Configuration} (hcfg : cfg = .rv64i) {low : Word}
    {a b : ℕ} {pub : PublicRows a b} (h : Spec.ConfiguredSourceRows cfg low pub) :
    Run.SourceRows low pub := by
  intro k hv
  obtain ⟨i, row, he, lower, stored⟩ := h k hv
  obtain ⟨hm, rfl⟩ := configuredLower_rv64i hcfg lower
  exact ⟨i, hm, he, storesRow_of_configured_rv64i hcfg stored⟩

/-! ## The admitted context -/

/-- **A configured RV64I program as a trusted program.** The fields and checks of
`Verifier.TrustedProgram` read off a program configured at RV64I. The digest is the one the
rows, the image and the metadata determine, which `PublicProgram::new` computes.
`crates/binary-jolt-verifier/src/program.rs::PublicProgram::new` -/
def rv64iTrustedProgram {cfg : Configuration} (hcfg : cfg = .rv64i)
    (p : ConfiguredProgram cfg) : Verifier.TrustedProgram where
  logKBytecode := p.logKBytecode
  pcBase := p.pcBase
  entryPc := p.entryPc
  lowestAddress := p.lowestAddress
  rows := p.rows
  image := p.image
  digest := p.rows.publicDigest p.logKBytecode p.pcBase p.entryPc p.lowestAddress p.image
  digest_eq := rfl
  dimension := p.dimension
  sized := p.sized
  imageOk := p.imageOk
  pcRange := p.pcRange
  entryAligned := p.entryAligned
  encoded := by
    subst hcfg
    exact (Protocol.rowsEncoded_iff _ _).mpr p.encoded
  source := sourceRows_of_configured_rv64i hcfg p.source
  first := p.first
  extent := p.rows.extent
  extent_eq := rfl

/-- A configured RV64I statement as a verifier statement: the trusted program of
`rv64iTrustedProgram` with the same device.
`crates/binary-jolt-verifier/src/statement.rs::Statement` -/
def rv64iStatement {cfg : Configuration} (hcfg : cfg = .rv64i) (st : ConfiguredStatement cfg) :
    Verifier.Statement :=
  ⟨rv64iTrustedProgram hcfg st.program, st.memoryLayout, st.inputs, st.outputs, st.panic⟩

variable {s : Shape} (hcfg : s.configuration = .rv64i) (i : Instance s)

/-- **The admitted context of an RV64I instance.** The statement (read at RV64I), chunk widths, I/O
indices and protected words of the instance's base, and a header that carries the base's trace
exponent, RAM exponent and final PC with empty commitment bytes.
Every admission fact of `Verifier.Admitted` is one that `Spec.admitBase` checked on the base.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
def admittedOfInstance : Admitted where
  statement := rv64iStatement hcfg i.base.statement
  header := ⟨UInt8.ofNatLT i.base.traceExponent (i.base.layout.1.trace.2.trans_lt (by decide)),
    UInt8.ofNatLT i.base.logKRam (i.base.layout.1.ram.2.trans_lt (by decide)), i.base.finalPc,
    .empty⟩
  widths := i.base.widths
  ram := rfl
  io := i.base.io
  ioOf := i.base.ioOf
  maskEnd_le := by
    obtain ⟨-, -, -, h, -, hm, -⟩ := admitBase_fields i.checked
    rw [← h] at hm
    exact hm
  dims := i.base.layout.1
  widthsChecked := i.base.layout.2.1
  admissible := i.base.layout.2.2.1
  bytecode := i.base.layout.2.2.2.2
  ramAligned := i.base.ramAligned
  ramFits := i.base.ramFits
  imageInRam := by
    obtain ⟨-, -, -, h, -, -, hi⟩ := admitBase_fields i.checked
    rw [← h] at hi
    exact hi
  finalChecked := i.base.finalChecked
  protectedWords := i.base.protectedWords
  protectedOf := i.base.protectedOf

/-- **An admitted context matches an RV64I instance** when it has the instance's statement read
at RV64I, the base's chunk widths and I/O indices, the shape's trace exponent and the
instance's final PC. These fields determine the other fields the stage layer reads:
`AdmittedMatchesInstance.transport`, `lowestAddress_eq`, `panic_eq` and `protectedWords_eq`
show it for each field used. -/
structure AdmittedMatchesInstance (adm : Admitted) : Prop where
  /-- The admitted statement is the base's statement read at RV64I. -/
  statement : adm.statement = rv64iStatement hcfg i.base.statement
  /-- The admitted chunk widths are the base's. -/
  widths : adm.widths = i.base.widths
  /-- The admitted I/O word indices are the base's. -/
  io : adm.io = i.base.io
  /-- The admitted trace exponent is the shape's. -/
  logT : adm.logT = s.logT
  /-- The admitted final PC is the instance's. -/
  finalPc : adm.finalPc = i.finalPc

/-- The admitted context of an RV64I instance matches the instance. -/
theorem admittedOfInstance_matches :
    AdmittedMatchesInstance hcfg i (admittedOfInstance hcfg i) where
  statement := rfl
  widths := rfl
  io := rfl
  logT := (admitBase_fields i.checked).2.1
  finalPc := (admitBase_fields i.checked).2.2.1

/-! ## Facts about the instance -/

include hcfg in
/-- **The source facts of an RV64I instance.** The source program of an instance of
configuration `RV64I` is aligned, lists no M instruction, and lists every valid public row
with the row it stores.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem instanceSourceFacts :
    i.source.Aligned ∧ i.source.Admits false ∧
      Run.ListsProgram i.source i.base.lowestAddress.toBitVec i.base.pub := by
  have aperture : i.base.pub.PcRangeFits :=
    ⟨i.base.statement.program.pcRange.aligned, i.base.statement.program.pcRange.fits⟩
  refine ⟨fun pc instr hi => ?_, fun pc instr hi hm => ?_, fun k hv => ?_⟩
  · obtain ⟨_, _, hk, _⟩ := i.sourceProgram.lowers pc instr hi
    refine ⟨Run.rowIndex_aligned hk, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hd, _⟩ := i.sourceProgram.decodes pc instr hi
    have he := Run.evenOffset_of_sourceDecodes hd
    cases instr <;> first | trivial | exact (Bool.not_eq_true' _).mp he
  · obtain ⟨_, _, _, lower, _⟩ := i.sourceProgram.lowers pc instr hi
    rw [(configuredLower_rv64i hcfg lower).1] at hm
    exact hm
  · have hk := Run.rowIndex_pc aperture k
    obtain ⟨instr, hi⟩ := Option.isSome_iff_exists.mp (i.sourceProgram.listed _ k hk hv)
    obtain ⟨j, row, hj, lower, stored⟩ := i.sourceProgram.lowers _ instr hi
    obtain rfl := Option.some.inj (hj.symm.trans hk)
    obtain ⟨-, rfl⟩ := configuredLower_rv64i hcfg lower
    exact ⟨instr, hi, storesRow_of_configured_rv64i hcfg stored⟩

/-! ## Moving facts to a matching admitted context -/

variable {hcfg i} {adm : Admitted}

/-- The admitted public rows are the rows at the program's bytecode exponent, for any statement
about the window and the rows. -/
private theorem admitted_pub_iff (P : (a b : ℕ) → Window (2 ^ a) → PublicRows a b → Prop) :
    P _ _ adm.window adm.pub ↔ P _ _ adm.window (adm.pubAt adm.program.logKBytecode) := by
  have key : ∀ b', b' = adm.program.logKBytecode → (P _ _ adm.window (adm.pubAt b') ↔
      P _ _ adm.window (adm.pubAt adm.program.logKBytecode)) := by
    rintro _ rfl
    exact Iff.rfl
  exact key _ adm.bytecode

/-- **Transport to a matching admitted context.** Any statement about the RAM window and the
public rows holds at a matching admitted context exactly when it holds at the instance's base,
with the window of configuration `RV64I`. -/
theorem AdmittedMatchesInstance.transport (m : AdmittedMatchesInstance hcfg i adm)
    (P : (a b : ℕ) → Window (2 ^ a) → PublicRows a b → Prop) :
    P _ _ adm.window adm.pub ↔ P _ _ (ramWindow s.configuration i.base) i.base.pub := by
  rw [admitted_pub_iff P]
  obtain ⟨hst, hw, hio, -, hfin⟩ := m
  revert hst hw hio hfin
  cases adm with
  | mk statement header widths _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  cases header with
  | mk _ _ finalPc _ =>
  intro hst hw hio hfin
  dsimp only at hst hw hio hfin
  have hbase : finalPc = i.base.finalPc := hfin.trans (admitBase_fields i.checked).2.2.1.symm
  subst hst hw hio hbase
  have hz : s.configuration.zicclsm = false := by rw [hcfg]; rfl
  unfold ramWindow
  rw [hz]
  exact Iff.rfl

/-- A matching admitted context has the base's lowest address. -/
theorem AdmittedMatchesInstance.lowestAddress_eq (m : AdmittedMatchesInstance hcfg i adm) :
    adm.lowestAddress = i.base.lowestAddress :=
  congrArg (·.program.lowestAddress) m.statement

/-- A matching admitted context has the base's panic bit. -/
theorem AdmittedMatchesInstance.panic_eq (m : AdmittedMatchesInstance hcfg i adm) :
    adm.statement.panic = i.base.statement.panic :=
  congrArg (·.panic) m.statement

/-- A matching admitted context has the base's protected words: both are `ProtectedWords::new`
of the same layout, PC base, extent and RAM size.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem AdmittedMatchesInstance.protectedWords_eq (m : AdmittedMatchesInstance hcfg i adm) :
    adm.protectedWords = i.base.protectedWords := by
  have h := adm.protectedOf
  rw [m.statement, m.widths] at h
  exact Except.ok.inj (h.symm.trans i.base.protectedOf)

/-- **The source facts at a matching admitted context.** The instance's source program is
aligned, lists no M instruction, and lists every valid row of the admitted public rows: the
program premises of the lift of a proved table to a Sail run. -/
theorem AdmittedMatchesInstance.sourceFacts (m : AdmittedMatchesInstance hcfg i adm) :
    i.source.Aligned ∧ i.source.Admits false ∧
      Run.ListsProgram i.source adm.lowestAddress.toBitVec adm.pub := by
  obtain ⟨aligned, admits, lists⟩ := instanceSourceFacts hcfg i
  rw [m.lowestAddress_eq]
  exact ⟨aligned, admits,
    (m.transport fun _ _ _ pub => Run.ListsProgram i.source i.base.lowestAddress.toBitVec pub).mpr
      lists⟩

/-- **The Sail start at a matching admitted context.** Every RAM word of the admitted window that
holds a byte of a listed instruction is an admitted protected word, and the Sail start
`Spec.Epoch1.initial i.base` represents the initial machine state of the admitted public rows:
the code and start premises of the lift of a proved table to a Sail run.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem AdmittedMatchesInstance.startFacts (m : AdmittedMatchesInstance hcfg i adm) :
    (∀ k, CodeWord i.source adm.window k → ProtectedWord adm.protectedWords k) ∧
      Represents i.source (ramImage i.base) adm.window (Run.initialState adm.pub)
        (Spec.Epoch1.initial i.base) := by
  obtain ⟨-, -, -, hram, memory, -⟩ := admitBase_fields i.checked
  rw [← hram] at memory
  obtain ⟨rep, cover⟩ := startAndCodeOfBase i.base i.source i.sourceProgram memory
  rw [m.protectedWords_eq]
  exact (m.transport fun _ _ w pub =>
    (∀ k, CodeWord i.source w k → ProtectedWord i.base.protectedWords k) ∧
      Represents i.source (ramImage i.base) w (Run.initialState pub)
        (Spec.Epoch1.initial i.base)).mpr ⟨cover, rep⟩

/-- **Admissible Sail runs at a matching admitted context.** A sequence of Sail states is an
admissible run over the admitted window, public rows, panic bit and protected words exactly when
it is one over the instance's base with the window of configuration `RV64I`: the form the public
relation `Spec.Epoch1.PublicRun` reads. -/
theorem AdmittedMatchesInstance.admissibleSailRun_iff (m : AdmittedMatchesInstance hcfg i adm)
    {image : ℕ → Option (BitVec 8)} {n : ℕ} {st : Fin (n + 1) → SailState} :
    AdmissibleSailRun i.source image adm.window adm.pub adm.statement.panic
        (ProtectedWord adm.protectedWords) n st ↔
      AdmissibleSailRun i.source image (ramWindow s.configuration i.base) i.base.pub
        i.base.statement.panic (ProtectedWord i.base.protectedWords) n st := by
  rw [m.panic_eq, m.protectedWords_eq]
  exact m.transport fun _ _ w pub => AdmissibleSailRun i.source image w pub
    i.base.statement.panic (ProtectedWord i.base.protectedWords) n st

end BinaryJoltQed.Piop.Stages
