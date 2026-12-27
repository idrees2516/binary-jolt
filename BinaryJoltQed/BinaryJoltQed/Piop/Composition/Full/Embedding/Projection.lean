import BinaryJoltQed.Piop.Composition.Full.Embedding.BaseWidths
import BinaryJoltQed.Piop.Composition.Full.Embedding.Relation
import BinaryJoltQed.Verifier.HashSuite

/-!
# Full statements at a plain shape as epoch-1 instances

`Instance.ofEpoch1` reads today's epoch-1 instance as a full statement at the shape
`shapeOf core placement plan`. This file goes back. The map is partial: the full frame records the
statement checks of `check_finish` and of `check_layout`, but it records neither today's placement
check nor the codec facts of the rows.

`Instance.Projects` collects what a full statement must satisfy for an epoch-1 instance to exist.
On it, `Instance.toEpoch1` rebuilds the configured statement, reruns today's `admitBase`, and
recomputes the program digest. The two maps are inverse: `ofEpoch1_toEpoch1` and
`toEpoch1_ofEpoch1`.

## What the full admission gives, and what it does not

The full statement and `Shape.IndexCompatible` give today's registration, dimension, capacity,
image, static-row and statement-cap checks (`Instance.publicDomain`), the frame checks of
`check_finish`, and the source program. `Instance.Projects` adds:

* the configuration is in today's scope (the plain flags give it, `inScope_of_baseConfiguration`);
* the chunk widths are those of `Layout::new_with_configuration`, with the layout facts and the
  trace bound that `admitLayout` checks (the frame's layout check and admission give them,
  `Embedding/AdmittedLayout.lean`);
* today's placement check and the native sheet and digit budgets at the projected placement;
* the codec facts of the rows (`RowsEncoded`) and the configured source rows.

The last two follow from the source program and Rust's codec, but this file does not derive them.

## Main definitions

* `Instance.Projects`: the full statements that have an epoch-1 instance.
* `Instance.toEpoch1`: that instance.

## Main results

* `Instance.admitBase_baseWith`: today's base admission accepts the rebuilt statement.
* `Instance.ofEpoch1_toEpoch1`, `Instance.toEpoch1_ofEpoch1`: the two maps are inverse.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier Rv64i
open Protocol (ExponentRange)
open Protocol.Layout (ChunkWidths)
open Protocol.Tables (PublicRows)
open BinaryJoltQed.Full (InstructionSet fullSet baseProgram BaseConfiguration)

/-! ### Base programs -/

/-- Under a base configuration every instruction of `fullSet` is a tagged base instruction, so a
program is the lift of its base part. -/
theorem liftProgram_baseProgram {configuration : Configuration}
    (base : BaseConfiguration configuration) (prog : (fullSet configuration).Program) :
    liftProgram configuration (baseProgram prog) = prog := by
  funext pc
  change ((prog pc).bind Full.baseInstr?).map _ = prog pc
  cases prog pc with
  | none => rfl
  | some i =>
    obtain ⟨⟨m, present⟩, j⟩ := i
    have same : m = .base := base.eq_base ⟨m, present⟩
    subst same
    rfl

/-- A lifted source program meets `SourceProgram` of the base set when it meets that of
`fullSet`. -/
theorem sourceProgram_of_liftProgram {configuration : Configuration} {a b : ℕ}
    {lowestAddress : UInt64} {pub : PublicRows a b} {image : ℕ → Option (BitVec 8)}
    {source : Rv64i.Program}
    (h : SourceProgram (fullSet configuration) configuration lowestAddress pub image
      (liftProgram configuration source)) :
    SourceProgram Full.rv64im configuration lowestAddress pub image source where
  lowers pc i listed := h.lowers pc ⟨⟨.base, rfl⟩, i⟩ (by
    change (source pc).map _ = _
    rw [listed]
    rfl)
  listed pc k hk hv := by
    have listed := h.listed pc k hk hv
    revert listed
    change ((source pc).map _).isSome = true → (source pc).isSome = true
    cases source pc <;> exact id
  decodes pc i listed := h.decodes pc ⟨⟨.base, rfl⟩, i⟩ (by
    change (source pc).map _ = _
    rw [listed]
    rfl)

/-- The extent is at most the number of rows. -/
theorem extent_le_size (rows : BytecodeRows) : rows.extent ≤ rows.flags.size := by
  have step : ∀ (l : List ℕ) (acc : ℕ), acc ≤ rows.flags.size →
      (∀ k ∈ l, k < rows.flags.size) →
      l.foldl (fun acc k => if (rows.flags.getD k 0).toBitVec.getLsbD 2 then k + 1 else acc)
        acc ≤ rows.flags.size := by
    intro l
    induction l with
    | nil => exact fun _ h _ => h
    | cons k l ih =>
      intro acc hacc hl
      refine ih _ ?_ fun j hj => hl j (List.mem_cons_of_mem k hj)
      have hk := hl k List.mem_cons_self
      show (if _ then k + 1 else acc) ≤ _
      by_cases c : (rows.flags.getD k 0).toBitVec.getLsbD 2 = true
      · simp only [c, ↓reduceIte]
        omega
      · simp only [c, Bool.false_eq_true, ↓reduceIte]
        exact hacc
  exact step _ 0 (Nat.zero_le _) fun k hk => List.mem_range.1 hk

/-! ### The admitted statements -/

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
  {oracle : CommittedOracle (fullSet core.configuration)}

/-- The public program of a full statement at a `shapeOf` shape. -/
abbrev Instance.publicProgram
    (x : Instance (fullSet core.configuration) oracle (shapeOf core placement plan)) :
    PublicSource (fullSet core.configuration) core.configuration x.frame :=
  x.program

/-- **The full statements at a plain shape that have an epoch-1 instance.** The full statement
already records the frame checks of `check_finish` and the source program. These are the checks
of today's admission that it does not record.

* `scope`: Zbc, Xgf128, Xkeccak and Xbigint are off. The plain flags give it.
* `widths`, `layout`, `trace`: the chunk widths are those of `Layout::new_with_configuration`,
  which `check_layout` builds from the two exponents, and they pass the layout checks of
  `admitLayout`. The frame's `nativeLayout` and admission give them.
* `nativeSheets`, `digits`, `placement`: today's placement check and the native budgets at the
  projected placement `basePlacement placement`. Rust places the capacities once on that layout.
* `encoded`, `sourceRows`: the codec facts of the public rows and the configured source rows,
  which `PublicProgram::new` establishes when it encodes the rows.
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-arith/src/layout.rs::Layout::new_with_configuration`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/program.rs::PublicProgram::new` -/
structure Instance.Projects
    (x : Instance (fullSet core.configuration) oracle (shapeOf core placement plan)) : Prop where
  /-- The configuration is in today's scope. -/
  scope : core.configuration.InScope = true
  /-- The widths are those that Rust's layout selects for the two exponents. -/
  widths : layoutOf core.logKBytecode core.logKRam.toNat = some x.frame.widths
  /-- The exponent range and the layout facts of `admitLayout`. -/
  layout : ExponentRange core.logT x.frame.widths ∧
    LayoutFacts core.logKBytecode core.logKRam.toNat x.frame.widths
  /-- The proof decoder's trace bound. -/
  trace : core.logT ≤ 31
  /-- The native layout fits its sheet budget. -/
  nativeSheets : 2 ^ (basePlacement placement).nativeLogSheets core.logKBytecode
      core.logKRam.toNat ≤ core.registration.nativePolicy.nativeSheetsMax
  /-- Both native address partitions fit the digit policy. -/
  digits : ∀ xs ∈ (basePlacement placement).digitLists core.logKBytecode core.logKRam.toNat,
    xs.length ≤ core.registration.nativePolicy.digitCountMax ∧
      ∀ w ∈ xs, w ≤ core.registration.nativePolicy.digitWidthMax
  /-- The committed table includes the additional record sheets. -/
  committed : _root_.BinaryJoltQed.Full.maskContains core.registration.sizes.committedRowBits
    (core.logT + (basePlacement placement).logSheets) = true
  /-- One tile per rectangle in the placement. -/
  tiles : (basePlacement placement).rects.length ≤ core.registration.caps.tiles
  /-- Native digits and the M pointer contribute expanded coefficients. -/
  coefficients : (basePlacement placement).expandedCoefficients core.logT core.logKBytecode
    core.logKRam.toNat ≤ core.registration.caps.expandedCoefficients
  /-- The pointer-read budget of the selected M layout. -/
  reads : (basePlacement placement).pointerReadEntries core.logT ≤
    core.registration.caps.pointerReadEntries
  /-- Today's placement check at the statement's final PC. -/
  placement : Spec.Epoch1.PlacementAdmitted core.registration
    ((shapeOf core placement plan).core.header x.frame.finalPc) core.logKBytecode
    (basePlacement placement)
  /-- The public rows satisfy the codec identities. -/
  encoded : Protocol.Configured.RowsEncoded core.configuration x.frame.lowestAddress.toBitVec
    (x.publicProgram.rows.toRows x.frame.metadata.pcBase x.frame.logKBytecode)
  /-- Every valid row is a configured source row. -/
  sourceRows : ConfiguredSourceRows core.configuration x.frame.lowestAddress.toBitVec
    (x.publicProgram.rows.toRows x.frame.metadata.pcBase x.frame.logKBytecode)

/-- The plain flags put the configuration in today's scope. -/
theorem inScope_of_baseConfiguration {configuration : Configuration}
    (base : configuration.zbc = false ∧ configuration.xgf128 = false ∧
      configuration.xkeccak = false ∧ configuration.xbigint = false) :
    configuration.InScope = true := by
  obtain ⟨zbc, xgf128, xkeccak, xbigint⟩ := base
  simp only [Configuration.InScope, zbc, xgf128, xkeccak, xbigint, Bool.not_false,
    Bool.and_self]

/-! ### Today's base admission -/

/-- `check_final_pc` accepts a final PC that passes its three checks. -/
theorem checkFinalPc_ok {pcBase : UInt64} {logKBytecode : ℕ} {finalPc : UInt64}
    (checked : FinalPcChecked pcBase logKBytecode finalPc) :
    checkFinalPc pcBase logKBytecode finalPc = .ok ⟨checked⟩ := by
  obtain ⟨aligned, above, below⟩ := checked
  unfold checkFinalPc
  simp only [aligned, ne_eq, not_true_eq_false, ↓reduceDIte, Nat.not_lt.2 above,
    Nat.not_le.2 below]

/-- `admitLayout` accepts the widths of `layoutOf` when they pass its checks.
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem admitLayout_eq_ok {logT logKBytecode logKRam lowestAddress : ℕ} {w : ChunkWidths}
    (widths : layoutOf logKBytecode logKRam = some w)
    (facts : ExponentRange logT w ∧ LayoutFacts logKBytecode logKRam w)
    (aligned : lowestAddress % 8 = 0) (fits : lowestAddress + 8 * 2 ^ logKRam ≤ 2 ^ 64) :
    ∃ p, admitLayout logT logKBytecode logKRam lowestAddress = .ok ⟨w, p⟩ := by
  have ram := facts.1.ram
  have bytecode := facts.1.bytecode
  rw [facts.2.2.2.1] at ram
  rw [facts.2.2.2.2] at bytecode
  unfold admitLayout
  simp only [show ¬logKRam < 5 by omega, show ¬(logKBytecode = 0 ∨ 28 < logKBytecode) by omega,
    show ¬32 < logKRam by omega, aligned, ne_eq, not_true_eq_false,
    show ¬2 ^ 64 < lowestAddress + 8 * 2 ^ logKRam by omega, widths, facts, ↓reduceIte,
    ↓reduceDIte, and_self, pure, Except.pure]
  exact ⟨⟨trivial, trivial, trivial, fits⟩, trivial⟩

namespace Instance

variable (x : Instance (fullSet core.configuration) oracle (shapeOf core placement plan))
  (h : x.Projects)

/-- The configured program of the statement, with the digest `digest`. -/
def programWith (digest : Vector UInt8 32) : ConfiguredProgram core.configuration :=
  { x.frame.metadata with
    rows := x.publicProgram.rows
    image := x.publicProgram.image
    digest := digest
    sized := x.publicProgram.sized
    imageOk := x.publicProgram.imageOk
    pcRange := x.publicProgram.pcRange
    encoded := h.encoded
    source := h.sourceRows
    first := x.publicProgram.first }

/-- The configured statement, with the program digest `digest`. -/
def statementWith (digest : Vector UInt8 32) : ConfiguredStatement core.configuration where
  program := x.programWith h digest
  memoryLayout := x.frame.memoryLayout
  inputs := x.frame.inputs
  outputs := x.frame.outputs
  panic := x.frame.panic

/-- The base admission result of the statement, read off the frame. -/
def baseWith (digest : Vector UInt8 32) : BaseAdmitted core.configuration where
  statement := x.statementWith h digest
  traceExponent := core.logT
  finalPc := x.frame.finalPc
  widths := x.frame.widths
  layout := by
    refine ⟨h.layout.1, ?_⟩
    have bytecode : x.frame.logKBytecode = core.logKBytecode := x.bytecodeExponent
    have ram : Protocol.Tables.logKRam x.frame.widths = core.logKRam.toNat := x.ramExponent
    show LayoutFacts x.frame.logKBytecode (Protocol.Tables.logKRam x.frame.widths) x.frame.widths
    rw [bytecode, ram]
    exact h.layout.2
  io := x.frame.io
  ioOf := x.frame.ioOf
  ramAligned := x.frame.ramAligned
  ramFits := x.frame.ramFits
  finalChecked := x.frame.finalChecked
  protectedWords := x.frame.protectedWords
  protectedOf := by
    show protectedWordsOf _ _ x.publicProgram.rows.extent _ = _
    rw [← x.publicProgram.extentOf]
    exact x.frame.protectedOf

/-- The epoch-1 digest of the statement: SHA3-256 of the public preimage of its program and
source listing. The preimage reads no digest, so any placeholder gives the same bytes.
`crates/binary-jolt-verifier/src/program.rs::PublicProgram::new` -/
def digestOf : Vector UInt8 32 :=
  HashSuite.digest .sha3 (ProgramCheck.epochOnePublic (x.programWith h (Vector.replicate 32 0))
    (Spec.Epoch1.sourceListing (x.baseWith h (Vector.replicate 32 0))
      (baseProgram x.publicProgram.source)))

/-- The SHA3-256 digest as a vector holds the bytes of `sha3Digest256`. -/
theorem _root_.BinaryJoltQed.Verifier.HashSuite.digest_sha3_toArray (bytes : ByteArray) :
    (HashSuite.digest .sha3 bytes).toArray = (VCVio.Algorithms.Keccak.sha3Digest256 bytes).data :=
  rfl

/-- The digest does not depend on the placeholder. -/
theorem digestOf_eq (digest : Vector UInt8 32) :
    x.digestOf h =
      HashSuite.digest .sha3 (ProgramCheck.epochOnePublic (x.programWith h digest)
        (Spec.Epoch1.sourceListing (x.baseWith h digest) (baseProgram x.publicProgram.source))) :=
  rfl


/-- **Today's base admission accepts the rebuilt statement**, at the shape's exponents and the
frame's final PC, and returns the frame's widths, I/O indices and protected words.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem admitBase_baseWith (digest : Vector UInt8 32) :
    admitBase (x.statementWith h digest) core.logT core.logKRam.toNat x.frame.finalPc =
      .ok (x.baseWith h digest) := by
  have ram : Protocol.Tables.logKRam x.frame.widths = core.logKRam.toNat := x.ramExponent
  have bytecode : x.frame.logKBytecode = core.logKBytecode := x.bytecodeExponent
  have widths : layoutOf x.frame.logKBytecode core.logKRam.toNat = some x.frame.widths := by
    rw [bytecode]
    exact h.widths
  have facts : ExponentRange core.logT x.frame.widths ∧
      LayoutFacts x.frame.logKBytecode core.logKRam.toNat x.frame.widths := by
    rw [bytecode]
    exact h.layout
  have fits := x.frame.ramFits
  rw [ram] at fits
  obtain ⟨p, layout⟩ : ∃ p, admitLayout core.logT
      (x.statementWith h digest).program.logKBytecode core.logKRam.toNat
      (x.statementWith h digest).program.lowestAddress.toNat =
        .ok ⟨x.frame.widths, p⟩ :=
    admitLayout_eq_ok widths facts x.frame.ramAligned fits
  have memory : Spec.checkMemoryBounds (x.statementWith h digest) core.logKRam.toNat = .ok () := by
    rw [← ram]
    exact x.frame.bounds
  obtain ⟨floor, hfloor, above⟩ := x.publicProgram.imageFloor
  have hfloor' : (x.statementWith h digest).memoryLayout.remapped ramStart = .ok floor := hfloor
  have above' : ¬(x.statementWith h digest).program.imageStart < floor := Nat.not_lt.2 above
  have imageEnd : ¬2 ^ core.logKRam.toNat < (x.statementWith h digest).program.imageStart +
      2 ^ (x.statementWith h digest).program.logImageWords := by
    have := x.publicProgram.imageEnd
    change _ ≤ 2 ^ Protocol.Tables.logKRam x.frame.widths at this
    rw [ram] at this
    exact Nat.not_lt.2 this
  have mask := x.frame.maskFits
  rw [ram] at mask
  have code := x.frame.codeEnd
  rw [ram, x.publicProgram.extentOf] at code
  have code' : ¬((x.statementWith h digest).program.pcBase.toNat <
      (x.statementWith h digest).memoryLayout.lowestAddress ∨
      2 ^ core.logKRam.toNat < ((x.statementWith h digest).program.pcBase.toNat -
        (x.statementWith h digest).memoryLayout.lowestAddress +
          4 * (x.statementWith h digest).program.extent + 7) / 8) := by
    by_cases below : x.frame.metadata.pcBase.toNat < x.frame.memoryLayout.lowestAddress
    · simp only [codeRamEnd, Nat.not_le.2 below, ↓reduceIte, Option.any_none,
        Bool.false_eq_true] at code
    · simp only [codeRamEnd, Nat.le_of_not_lt below, ↓reduceIte, Option.any_some,
        decide_eq_true_eq] at code
      exact fun h' => h'.elim below (Nat.not_lt.2 code)
  have advice : adviceRegionsCheck (x.statementWith h digest).memoryLayout
      (2 ^ core.logKRam.toNat) = none := by
    rw [← ram]
    exact x.frame.adviceRegions
  have final : checkFinalPc (x.statementWith h digest).program.pcBase
      (x.statementWith h digest).program.logKBytecode x.frame.finalPc =
        .ok ⟨x.frame.finalChecked⟩ :=
    checkFinalPc_ok x.frame.finalChecked
  have ioOf : PublicIo.of (x.statementWith h digest).memoryLayout (x.statementWith h digest).inputs
      (x.statementWith h digest).outputs = .ok x.frame.io := x.frame.ioOf
  have protectedOf : protectedWordsOf (x.statementWith h digest).memoryLayout
      (x.statementWith h digest).program.pcBase.toNat (x.statementWith h digest).program.extent
      (2 ^ core.logKRam.toNat) = .ok x.frame.protectedWords := by
    rw [← ram]
    exact (x.baseWith h digest).protectedOf
  have trace := h.layout.1.trace.1
  have trace' := h.trace
  unfold admitBase checkFinish
  simp only [show core.logT ≠ 0 by omega, show ¬31 < core.logT by omega, ↓reduceIte, layout,
    memory, Except.mapError, hfloor', above', imageEnd, code', bind, Except.bind, pure,
    Except.pure]
  split
  · rename_i e ioErr
    rw [ioOf] at ioErr
    cases ioErr
  · rename_i io ioOk
    rw [ioOf] at ioOk
    cases ioOk
    simp only [Nat.not_lt.2 mask, ↓reduceIte, final, advice]
    split
    · rename_i e pwErr
      rw [protectedOf] at pwErr
      cases pwErr
    · rename_i pw pwOk
      rw [protectedOf] at pwOk
      cases pwOk
      rfl

/-- **The source program of the rebuilt statement.** Under a base configuration every listed
instruction of the full source is a base instruction, so the base part meets today's
`SourceProgram`. -/
theorem sourceProgram_baseWith (digest : Vector UInt8 32) :
    Spec.SourceProgram core.configuration (x.baseWith h digest)
      (baseProgram x.publicProgram.source) := by
  have lifted := x.publicProgram.sourceProgram
  rw [← liftProgram_baseProgram (baseConfiguration_of_inScope h.scope)
    x.publicProgram.source] at lifted
  exact (sourceProgram_rv64im_iff _ _).1 (sourceProgram_of_liftProgram lifted)

/-- **The registration and statement checks of today's admission**, read off the full
statement. The full admission and the statement give every clause but the native budgets at the
projected placement, which `Projects` carries. -/
theorem publicDomain (digest : Vector UInt8 32) :
    Spec.Epoch1.PublicDomain (shapeOf core placement plan).core (x.statementWith h digest) where
  valid := x.admitted.registration
  mode := x.admitted.program.2
  capacities := x.admitted.capacities
  ram := x.admitted.dimensions.2.1
  bytecode := x.admitted.dimensions.2.2
  image := x.registered.1
  staticRows := x.registered.2
  fits := by
    have ram : Protocol.Tables.logKRam x.frame.widths = core.logKRam.toNat := x.ramExponent
    have bytecode : x.frame.logKBytecode = core.logKBytecode := x.bytecodeExponent
    have imageEnd := x.publicProgram.imageEnd
    have size : x.publicProgram.rows.flags.size = 2 ^ x.frame.logKBytecode :=
      x.publicProgram.sized.2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_⟩
    · show logImageWordsOf x.publicProgram.image ≤ core.logKRam.toNat
      rw [← ram]
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (le_trans (Nat.le_add_left _ _) imageEnd)
    · show x.publicProgram.rows.extent ≤ 2 ^ core.logKBytecode
      rw [← bytecode, ← size]
      exact extent_le_size _
  io := x.statementCaps.1
  advice := x.statementCaps.2
  nativeSheets := h.nativeSheets
  digits := h.digits
  committed := h.committed
  tiles := h.tiles
  coefficients := h.coefficients
  reads := h.reads

/-- **The epoch-1 instance of a full statement at a plain shape.** It holds the rebuilt
configured statement with its recomputed digest, today's base admission of it, and the base part
of the source program. -/
def toEpoch1 : Spec.Epoch1.Instance (shapeOf core placement plan).core where
  statement := x.statementWith h (x.digestOf h)
  finalPc := x.frame.finalPc
  base := x.baseWith h (x.digestOf h)
  source := baseProgram x.publicProgram.source
  scope := h.scope
  domain := x.publicDomain h _
  records := x.admitted.records.1
  placement := h.placement
  checked := x.admitBase_baseWith h _
  bytecode := x.bytecodeExponent
  sourceProgram := x.sourceProgram_baseWith h _
  digest := by
    have same := congrArg Vector.toArray (x.digestOf_eq h (x.digestOf h))
    rw [HashSuite.digest_sha3_toArray] at same
    exact same

/-! ### The two maps are inverse -/

private theorem instance_ext {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape}
    {x y : Instance I oracle s} (frame : x.frame = y.frame) (program : HEq x.program y.program) :
    x = y := by
  cases x
  cases y
  cases frame
  cases program
  rfl

private theorem frame_ext {f g : Frame} (metadata : f.metadata = g.metadata)
    (extent : f.extent = g.extent) (memoryLayout : f.memoryLayout = g.memoryLayout)
    (inputs : f.inputs = g.inputs) (outputs : f.outputs = g.outputs) (panic : f.panic = g.panic)
    (finalPc : f.finalPc = g.finalPc) (widths : f.widths = g.widths) (io : f.io = g.io)
    (protectedWords : f.protectedWords = g.protectedWords) : f = g := by
  cases f
  cases g
  cases metadata
  cases extent
  cases memoryLayout
  cases inputs
  cases outputs
  cases panic
  cases finalPc
  cases widths
  cases io
  cases protectedWords
  rfl

private theorem publicSource_heq {I : InstructionSet} {configuration : Configuration}
    {f g : Frame} (same : f = g) {p : PublicSource I configuration f}
    {q : PublicSource I configuration g} (rows : p.rows = q.rows) (image : p.image = q.image)
    (source : p.source = q.source) : HEq p q := by
  subst same
  cases p
  cases q
  cases rows
  cases image
  cases source
  rfl

private theorem epoch1Instance_ext {e : Spec.Epoch1.Shape} {i j : Spec.Epoch1.Instance e}
    (statement : i.statement = j.statement) (finalPc : i.finalPc = j.finalPc)
    (base : i.base = j.base) (source : i.source = j.source) : i = j := by
  cases i
  cases j
  cases statement
  cases finalPc
  cases base
  cases source
  rfl

/-- **The full statement of the projection is the statement.** On the statements that project,
`Instance.ofEpoch1` after `toEpoch1` is the identity, for every committed oracle. -/
theorem ofEpoch1_toEpoch1 :
    Instance.ofEpoch1 (core := (shapeOf core placement plan).core) (placement := placement)
      (plan := plan) oracle (x.toEpoch1 h) x.admitted = x := by
  have frame : (Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
      (placement := placement) (plan := plan) oracle (x.toEpoch1 h) x.admitted).frame =
        x.frame :=
    frame_ext rfl x.publicProgram.extentOf.symm rfl rfl rfl rfl rfl rfl rfl rfl
  exact instance_ext frame (publicSource_heq frame rfl rfl
    (liftProgram_baseProgram (baseConfiguration_of_inScope h.scope) _))

end Instance

/-- **Every full statement of an epoch-1 instance projects.** The statement checks of today's
admission give each field of `Instance.Projects`. -/
theorem Instance.projects_ofEpoch1 (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (admitted : (shapeOf core placement plan).Admitted) :
    (Instance.ofEpoch1 (core := (shapeOf core placement plan).core) (placement := placement)
      (plan := plan) oracle i admitted).Projects := by
  obtain ⟨⟨same, finalPc, ram, trace, -⟩, -⟩ := admitBase_checks i.checked
  obtain ⟨widths, traceExponent⟩ := admitBase_widths i.checked
  have bytecode : i.base.statement.program.logKBytecode = core.logKBytecode := by
    rw [same]
    exact i.bytecode
  have layout := i.base.layout
  have ram' : Protocol.Tables.logKRam i.base.widths = core.logKRam.toNat := ram
  rw [traceExponent, same, i.bytecode, ram'] at layout
  rw [i.bytecode] at widths
  refine ⟨i.scope, widths, layout, trace, i.domain.nativeSheets, i.domain.digits,
    i.domain.committed, i.domain.tiles, i.domain.coefficients, i.domain.reads, ?_,
    i.base.statement.program.encoded, i.base.statement.program.source⟩
  show Spec.Epoch1.PlacementAdmitted _ ((shapeOf core placement plan).core.header i.base.finalPc)
    _ _
  rw [finalPc]
  exact i.placement

/-- **The projection of the full statement of an instance is the instance.** The rebuilt
statement is today's statement with its digest recomputed, and the digest check of the instance
fixes that digest. Today's `admitBase` is deterministic, so the base admission is the instance's.
So `Instance.ofEpoch1` loses nothing that the epoch-1 relation or admission reads. -/
theorem Instance.toEpoch1_ofEpoch1 (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (admitted : (shapeOf core placement plan).Admitted)
    (h : (Instance.ofEpoch1 (core := (shapeOf core placement plan).core) (placement := placement)
      (plan := plan) oracle i admitted).Projects) :
    (Instance.ofEpoch1 (core := (shapeOf core placement plan).core) (placement := placement)
      (plan := plan) oracle i admitted).toEpoch1 h = i := by
  obtain ⟨⟨same, finalPc, -, -, -⟩, -⟩ := admitBase_checks i.checked
  have source : baseProgram (Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
      (placement := placement) (plan := plan) oracle i admitted).publicProgram.source =
        i.source :=
    baseProgram_liftProgram i.source
  have statement : (Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
      (placement := placement) (plan := plan) oracle i admitted).statementWith h
        i.base.statement.program.digest = i.base.statement :=
    rfl
  have base : (Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
      (placement := placement) (plan := plan) oracle i admitted).baseWith h
        i.base.statement.program.digest = i.base := by
    have accepted : admitBase i.statement core.logT core.logKRam.toNat i.finalPc =
        .ok ((Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
          (placement := placement) (plan := plan) oracle i admitted).baseWith h
            i.base.statement.program.digest) := by
      rw [← same, ← finalPc]
      exact (Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
        (placement := placement) (plan := plan) oracle i admitted).admitBase_baseWith h
          i.base.statement.program.digest
    exact Except.ok.inj (accepted.symm.trans i.checked)
  have digest : (Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
      (placement := placement) (plan := plan) oracle i admitted).digestOf h =
        i.base.statement.program.digest := by
    rw [Instance.digestOf_eq _ h i.base.statement.program.digest, base, source]
    apply Vector.toArray_inj.1
    rw [HashSuite.digest_sha3_toArray]
    have check := i.digest
    rw [← same] at check
    rw [check]
    rfl
  exact epoch1Instance_ext
    ((congrArg (Instance.statementWith _ h) digest).trans (statement.trans same)) finalPc
    ((congrArg (Instance.baseWith _ h) digest).trans base) source

end BinaryJoltQed.Spec.Full.Epoch1
