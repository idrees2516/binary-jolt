import BinaryJoltQed.Spec.Full.Epoch1.Relation
import BinaryJoltQed.Spec.Defs.Instance.Admission
import BinaryJoltQed.Spec.Proofs.PublicRows
import BinaryJoltQed.Piop.Composition.Full.Embedding.Frame
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.LayoutBounds

/-!
# Under a base configuration the full relation is today's relation

Take a shape that `shapeOf` builds from today's shape: a public program and no advice. Assume a
base configuration, with Zbc, Xgf128, Xkeccak and Xbigint off (masks 0 to 3). Assume the
record typing types each base instruction as `rv64imTyping` does. Then the full halting
relation holds exactly when today's `HaltingSailRun` does.

The full program is today's source with each instruction tagged as a base instruction. Under a
base configuration the full run of that program is today's Sail run, by
`Full.admissibleRun_iff_rv64im_of_base` and `Full.rv64im_admissibleRun_iff_admissibleSailRun`.
The second needs an aligned program whose code bytes are protected. Today's instance supplies
both: alignment from the decoded source, and protection from the extent and the protected-word
intervals that admission computes. So neither direction is conditional. Today's relation also
asks that Sail's step function reproduce the run. That conjunct follows from the retiring steps.

At a configuration with an add-on on, the two relations differ by design. `fullSet` decodes the
add-on's words, and today's relation leaves them to Sail.

## Main definitions

* `liftProgram`: today's source as a program of `fullSet`.
* `BaseTyped`, `baseTyping`: a typing that agrees with `rv64imTyping` on base instructions.
* `Instance.ofEpoch1`: the full instance of today's instance.
* `baseSupplement`: the supplement with today's typing of base instructions.

## Main results

* `runsTo_iff_publicRun`: the full run of a lifted base program is today's public run.
* `haltingRun_shapeOf_iff`: under a base configuration the full relation at `shapeOf` is
  today's `HaltingSailRun`.
* `haltingRun_ofEpoch1_iff`: the same at today's instance, given only the full admission.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier Rv64i Run
open BinaryJoltQed.Machine.Run (AdmissibleSailRun)
open Protocol (ProtectedWord)
open Protocol.Tables (PublicRows)
open BinaryJoltQed.Full (InstructionSet fullSet fullHaltSelector baseProgram BaseConfiguration)

/-- Today's source as a program of `fullSet`: each instruction is tagged as a base instruction. -/
def liftProgram (configuration : Configuration) (source : Rv64i.Program) :
    (fullSet configuration).Program :=
  fun pc => (source pc).map fun i => ⟨⟨.base, rfl⟩, i⟩

/-- The base part of a lifted program is the program itself. -/
theorem baseProgram_liftProgram {configuration : Configuration} (source : Rv64i.Program) :
    baseProgram (liftProgram configuration source) = source := by
  funext pc
  show ((source pc).map _).bind Full.baseInstr? = source pc
  cases source pc <;> rfl

/-- An instruction that a lifted program lists is a tagged base instruction. -/
theorem liftProgram_eq_some {configuration : Configuration} {source : Rv64i.Program}
    {pc : Word} {i : (fullSet configuration).Instr}
    (listed : liftProgram configuration source pc = some i) :
    ∃ j, source pc = some j ∧ i = ⟨⟨.base, rfl⟩, j⟩ := by
  revert listed
  change (source pc).map _ = some i → _
  cases source pc with
  | none => intro h; cases h
  | some j => intro h; exact ⟨j, rfl, (Option.some.inj h).symm⟩

/-- A lifted source program meets the conditions of `SourceProgram` when today's does. -/
theorem sourceProgram_liftProgram {configuration : Configuration} {a b : ℕ}
    {lowestAddress : UInt64} {pub : PublicRows a b} {image : ℕ → Option (BitVec 8)}
    {source : Rv64i.Program}
    (h : SourceProgram Full.rv64im configuration lowestAddress pub image source) :
    SourceProgram (fullSet configuration) configuration lowestAddress pub image
      (liftProgram configuration source) where
  lowers pc i listed := by
    obtain ⟨j, hs, rfl⟩ := liftProgram_eq_some listed
    exact h.lowers pc j hs
  listed pc k hk hv := by
    have listed := h.listed pc k hk hv
    revert listed
    change (source pc).isSome = true → ((source pc).map _).isSome = true
    cases source pc <;> exact id
  decodes pc i listed := by
    obtain ⟨j, hs, rfl⟩ := liftProgram_eq_some listed
    exact h.decodes pc j hs

/-- A record typing of `fullSet` that types each base instruction as `rv64imTyping` does. -/
def BaseTyped {configuration : Configuration} (typing : RecordTyping (fullSet configuration)) :
    Prop :=
  ∀ (i : Rv64i.Instr) state,
    typing.recordType ⟨⟨.base, rfl⟩, i⟩ state = rv64imTyping.recordType i state

/-- The typing of `fullSet` that types base instructions as `rv64imTyping` and no other. -/
def baseTyping (configuration : Configuration) : RecordTyping (fullSet configuration) where
  recordType i state := (Full.baseInstr? i).bind fun j => rv64imTyping.recordType j state

/-- `baseTyping` types base instructions as `rv64imTyping` does. -/
theorem baseTyping_baseTyped (configuration : Configuration) :
    BaseTyped (baseTyping configuration) :=
  fun _ _ => rfl

/-- A lifted program has the record type of today's source at every state. -/
theorem stepType_liftProgram {configuration : Configuration}
    {typing : RecordTyping (fullSet configuration)} (typed : BaseTyped typing)
    (source : Rv64i.Program) (state : SailState) :
    stepType typing (liftProgram configuration source) state =
      stepType rv64imTyping source state := by
  unfold stepType
  cases sailPc state with
  | none => rfl
  | some pc =>
    change ((source pc).map _).bind _ = (source pc).bind _
    cases source pc with
    | none => rfl
    | some j => exact typed j state

/-- Under a base configuration the full run of a lifted program is today's Sail run.

Read the premises as follows. `aligned` says the source is aligned. `covered` says that every
code byte lies in a protected word. The reverse direction needs both. -/
theorem fullRun_iff {configuration : Configuration} (baseCfg : BaseConfiguration configuration)
    {a b : ℕ} {source : Rv64i.Program} {image : ℕ → Option (BitVec 8)} {w : Window (2 ^ a)}
    {pub : PublicRows a b} {panic : Bool} {isProtected : Fin (2 ^ a) → Prop} {n : ℕ}
    {s : Fin (n + 1) → SailState} (aligned : source.Aligned)
    (covered : ∀ k, CodeWord source w k → isProtected k) :
    Full.AdmissibleRun (fullSet configuration) (liftProgram configuration source) image w pub
        (fullHaltSelector configuration) panic isProtected n s ↔
      AdmissibleSailRun source image w pub panic isProtected n s := by
  have h := Full.admissibleRun_iff_rv64im_of_base baseCfg
    (prog := liftProgram configuration source) (image := image) (w := w) (pub := pub)
    (panic := panic) (isProtected := isProtected) (n := n) (s := s)
  rw [baseProgram_liftProgram] at h
  exact h.trans (Full.rv64im_admissibleRun_iff_admissibleSailRun aligned covered)

/-! ### Facts that today's admission supplies -/

section Admission

variable {configuration : Configuration} {base : BaseAdmitted configuration}

/-- The admitted rows have an aligned PC range that does not wrap. -/
theorem pcRangeOf (base : BaseAdmitted configuration) : base.pub.PcRangeFits :=
  ⟨base.statement.program.pcRange.aligned, base.statement.program.pcRange.fits⟩

/-- A source program of today's admission is aligned: each PC is a multiple of four, and
each branch or jump offset is even. -/
theorem sourceAligned_of {source : Rv64i.Program}
    (h : Spec.SourceProgram configuration base source) : source.Aligned := by
  intro pc i hi
  obtain ⟨_, _, hk, _⟩ := h.lowers pc i hi
  refine ⟨rowIndex_aligned hk, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hd, _⟩ := h.decodes pc i hi
  have he := evenOffset_of_sourceDecodes hd
  cases i <;> first | trivial | exact (Bool.not_eq_true' _).mp he

/-- Each listed instruction lowers to the valid row at its PC. -/
theorem programRows_of {source : Rv64i.Program}
    (h : Spec.SourceProgram configuration base source) :
    Constraints.Run.ProgramRows configuration source base.lowestAddress.toBitVec base.pub := by
  intro pc i hi
  obtain ⟨k, row, hk, lower, stored⟩ := h.lowers pc i hi
  exact ⟨k, row, pc_of_rowIndex (pcRangeOf base) hk, lower, stored⟩

/-- The memory checks fix the program's lowest address to the layout's. -/
theorem lowestAddress_of_bounds {statement : ConfiguredStatement configuration} {logKRam : ℕ}
    (h : checkMemoryBounds statement logKRam = .ok ()) :
    statement.program.lowestAddress.toNat = statement.memoryLayout.lowestAddress := by
  unfold checkMemoryBounds at h
  cases hc : statement.memoryLayout.canonical <;>
    simp only [hc, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  exact not_not.mp (by assumption)

/-- Every byte of every valid row lies in a protected word. The extent bounds every valid
row, and admission protects the code interval up to the extent.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem codeProtected_of {logKRam : ℕ}
    (bounds : checkMemoryBounds base.statement logKRam = .ok ()) :
    CodeProtected base.lowestAddress.toBitVec base.pub base.protectedWords := by
  intro k b word hv hb hw
  let program := base.statement.program
  have size : program.rows.flags.size = 2 ^ base.logKBytecode :=
    program.sized.2.2.2.2.2.2.2.2.2
  have he := BinaryJoltQed.Verifier.BytecodeRows.lt_extent_of_valid program.rows k.val
    (by rw [size]; exact k.isLt) hv
  have hfit := (pcRangeOf base).fits
  have hpc : (base.pub.pc k).toNat = program.pcBase.toNat + 4 * k.val := by
    rw [PublicRows.pc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  refine BinaryJoltQed.Verifier.protectedWordsOf_covers_code _ _ _ _ base.protectedOf word
    ((base.pub.pc k).toNat + b) ?_ ?_ ?_
  · change program.pcBase.toNat ≤ _
    omega
  · change _ < program.pcBase.toNat + 4 * program.rows.extent
    omega
  · rw [← lowestAddress_of_bounds bounds]
    exact hw

/-- Every RAM word that holds a code byte is protected. -/
theorem codeCovered_of {source : Rv64i.Program} {logKRam : ℕ}
    (h : Spec.SourceProgram configuration base source)
    (bounds : checkMemoryBounds base.statement logKRam = .ok ()) :
    ∀ k, CodeWord source (ramWindow configuration base) k →
      ProtectedWord base.protectedWords k :=
  Machine.Run.covers_code (w := ramWindow configuration base) (programRows_of h)
    (codeProtected_of bounds)

end Admission

/-! ### The run -/

/-- Sail's step function reproduces every prefix of a run whose steps retire. -/
theorem sailRun_of_retires {n : ℕ} {st : Fin (n + 1) → SailState} {start : SailState}
    (first : st 0 = start)
    (steps : ∀ m : Fin n, Machine.Run.SailRetires (st m.castSucc) (st m.succ))
    (j : Fin (n + 1)) : WholeRun.sailRun j.val start = .ok () (st j) := by
  induction j using Fin.induction with
  | zero => rw [first]; rfl
  | succ j ih => exact Run.Sail.sailRun_snoc _ _ _ _ _ ih (steps j).1

/-- Under a base configuration the full run of a lifted base program from today's admission is
today's public run. `typed` says the typing agrees with `rv64imTyping` on base instructions.
`aligned` and `covered` are the premises of `fullRun_iff`. `valid` is the entry check of the
header, which gives today's M slot clause from the census. `checks` are the frame checks that
admission makes on the base statement.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem runsTo_iff_publicRun {configuration : Configuration} {t : ℕ}
    (baseCfg : BaseConfiguration configuration) {typing : RecordTyping (fullSet configuration)}
    (typed : BaseTyped typing) (header : Spec.Epoch1.Header configuration t)
    (valid : header.records.valid = true)
    (base : BaseAdmitted configuration) (checks : BaseChecks base) (source : Rv64i.Program)
    (aligned : source.Aligned)
    (covered : ∀ k, CodeWord source (ramWindow configuration base) k →
      ProtectedWord base.protectedWords k) (n : ℕ) :
    RunsTo (fullSet configuration) typing (fullHaltSelector configuration) base.statement.panic
        header (Frame.ofBase base checks) base.statement.program.rows (baseMemory base)
        (liftProgram configuration source) n ↔
      Spec.Epoch1.PublicRun header base source n := by
  have fitsIff : ∀ st : Fin (n + 1) → SailState,
      CensusFits header typing (liftProgram configuration source) st ↔
        Spec.Epoch1.FitsCapacity header (selectedPlan header.integerCapacity) source st :=
    fun st => (censusFits_congr (stepType_liftProgram typed source)).trans
      (censusFits_rv64im_iff header valid source st)
  constructor
  · rintro ⟨hn, st, first, run, fits, last⟩
    have sail : AdmissibleSailRun source (ramImage base) (ramWindow configuration base) base.pub
        base.statement.panic (ProtectedWord base.protectedWords) n st :=
      (fullRun_iff baseCfg aligned covered).mp run
    exact ⟨hn, st, first, sail, (fitsIff st).mp fits, sailRun_of_retires first sail.steps, last⟩
  · rintro ⟨hn, st, first, run, fits, -, last⟩
    exact ⟨hn, st, first, (fullRun_iff baseCfg aligned covered).mpr run, (fitsIff st).mpr fits,
      last⟩

/-! ### The instance -/

/-- The public source of today's instance: its rows, image and source program. -/
def publicSourceOf {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    PublicSource (fullSet core.configuration) core.configuration
      (Frame.ofBase i.base (baseChecks_of_admitBase i.checked)) where
  rows := i.base.statement.program.rows
  image := i.base.statement.program.image
  source := liftProgram core.configuration i.source
  sized := i.base.statement.program.sized
  imageOk := i.base.statement.program.imageOk
  pcRange := i.base.statement.program.pcRange
  first := i.base.statement.program.first
  extentOf := rfl
  invalidZero := i.base.statement.program.encoded.invalidRowsZero
  imageFloor := by
    have floor := (admitBase_finishChecks i.checked).2.2
    rw [← (admitBase_checks i.checked).1.1] at floor
    exact floor
  imageEnd := by
    obtain ⟨⟨-, -, ram, -, -⟩, -, image⟩ := admitBase_checks i.checked
    rw [← ram] at image
    exact image
  sourceProgram :=
    sourceProgram_liftProgram ((sourceProgram_rv64im_iff i.base i.source).mpr i.sourceProgram)

/-- The full instance of today's instance at `shapeOf`. The frame is today's admission, and
the program is today's public program. `admitted` says the full shape passed admission. The
instance reads no placement field, but admission does: `admitted` is a premise that today's
instance does not supply. -/
def Instance.ofEpoch1 {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (oracle : CommittedOracle (fullSet core.configuration)) (i : Spec.Epoch1.Instance core)
    (admitted : (shapeOf core placement plan).Admitted) :
    Instance (fullSet core.configuration) oracle (shapeOf core placement plan) where
  frame := Frame.ofBase i.base (baseChecks_of_admitBase i.checked)
  admitted := admitted
  ramExponent := (admitBase_checks i.checked).1.2.2.1
  bytecodeExponent := by
    change i.base.statement.program.logKBytecode = core.logKBytecode
    rw [(admitBase_checks i.checked).1.1]
    exact i.bytecode
  keyMatches _ h := by cases h
  keyLowestAddress _ h := by cases h
  keyAboveIo _ h := by cases h
  adviceMatches _ h := by cases h
  statementCaps := by
    show wordCount i.base.statement.inputs + wordCount i.base.statement.outputs + 2 ≤ _ ∧
      i.base.statement.memoryLayout.maxUntrustedAdviceSize.toNat ≤ _
    rw [(admitBase_checks i.checked).1.1]
    exact ⟨i.domain.io, i.domain.advice⟩
  finalInText h := absurd ((ap_eq_false_of_inScope i.scope).symm.trans h) Bool.false_ne_true
  program := publicSourceOf i
  registered := by
    show Full.maskContains _ (logImageWordsOf i.base.statement.program.image) = true ∧
      Full.maskContains _ (1 + max i.base.statement.program.logKBytecode
        (logImageWordsOf i.base.statement.program.image - 2)) = true
    rw [(admitBase_checks i.checked).1.1]
    exact ⟨i.domain.image, i.domain.staticRows⟩

/-- Under a base configuration the full relation at `shapeOf` is today's `HaltingSailRun`.

Read the premises as follows. `baseCfg` says Zbc, Xgf128, Xkeccak and Xbigint are off. `typed`
says the supplement types base instructions as today's census does. The witness has no advice
bytes, so it is the step count `n` alone. `admitted` says the full shape passed admission.
The relation reads no placement field, so the equivalence holds at every admitted placement and
plan. It does not show that one exists. `haltingRun_ofEpoch1_iff` drops the first two premises.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem haltingRun_shapeOf_iff (sup : Supplement) {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (baseCfg : BaseConfiguration core.configuration)
    (typed : BaseTyped (sup.typing core.configuration)) (i : Spec.Epoch1.Instance core)
    (admitted : (shapeOf core placement plan).Admitted) (n : ℕ) :
    HaltingRun sup (s := shapeOf core placement plan)
        (Instance.ofEpoch1 (sup.oracle core.configuration) i admitted) ((n, ()) : ℕ × Unit) ↔
      Spec.Epoch1.HaltingSailRun i n := by
  obtain ⟨⟨-, finalPc, -, -, bounds⟩, -⟩ := admitBase_checks i.checked
  refine (runsTo_iff_publicRun baseCfg typed (core.header i.base.finalPc) i.records i.base
    (baseChecks_of_admitBase i.checked) i.source
    (sourceAligned_of i.sourceProgram) (codeCovered_of i.sourceProgram bounds) n).trans ?_
  unfold Spec.Epoch1.HaltingSailRun
  rw [finalPc]

/-- A configuration in today's scope is a base configuration. Today's scope allows only M and
Zicclsm, so Zbc, Xgf128, Xkeccak and Xbigint are off. -/
theorem baseConfiguration_of_inScope {configuration : Configuration}
    (scope : configuration.InScope = true) : BaseConfiguration configuration := by
  simp only [Bytecode.Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  exact ⟨scope.1.1.1, scope.1.1.2, scope.1.2, scope.2⟩

/-- The supplement that types base instructions as today's census does and no other
instruction. The committed tables are `oracle`. A public program never reads them. -/
def baseSupplement (oracle : (configuration : Configuration) →
    CommittedOracle (fullSet configuration)) : Supplement where
  typing := baseTyping
  oracle := oracle

/-- The full relation at today's instance is today's `HaltingSailRun`.

This is `haltingRun_shapeOf_iff` with its first two premises discharged. Today's instance is in
scope, so the configuration is a base configuration. The supplement is `baseSupplement`, which
types base instructions as today's census does. The one remaining premise is `admitted`: the
full shape at `placement` and `plan` passed admission. Today's instance does not supply it.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem haltingRun_ofEpoch1_iff {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (oracle : (configuration : Configuration) → CommittedOracle (fullSet configuration))
    (i : Spec.Epoch1.Instance core) (admitted : (shapeOf core placement plan).Admitted) (n : ℕ) :
    HaltingRun (baseSupplement oracle) (s := shapeOf core placement plan)
        (Instance.ofEpoch1 (oracle core.configuration) i admitted) ((n, ()) : ℕ × Unit) ↔
      Spec.Epoch1.HaltingSailRun i n :=
  haltingRun_shapeOf_iff (baseSupplement oracle) (baseConfiguration_of_inScope i.scope)
    (baseTyping_baseTyped _) i admitted n

end BinaryJoltQed.Spec.Full.Epoch1
