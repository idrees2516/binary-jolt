import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# Header admission of a full epoch-1 shape

Rust admits a statement in two steps. Release admission accepts the registration row once, when
the row is registered: `Spec/Full/Epoch1/Release.lean` states it. Header admission runs for each
proof: it checks the header's dimensions, records and placement against the registration, the
program and the advice. This module states header admission. The top statements of the full
configuration quantify over the shapes that pass header admission, the plan checks
(`Shape.PlanLayoutAdmitted`) and release admission (`Shape.ReleaseAdmitted`) together.

Header admission has two layers. `Shape.IndexCompatible` collects every check that reads only the
shape's own data: the registration, the dimension masks, the records and their budgets, the
layout exponents, the compiled geometry, the program, the key, the advice and the Node route.
`Shape.HeaderAdmitted` adds the placement and the plan, which Rust computes with geometry code
that the Lean model takes as `Full.Epoch1.Mirrors`.

## Main definitions

* `geometryAdmitted`: the compiled geometry fits the registration.
* `adviceInRam`: an optional advice region ends inside RAM.
* `Shape.IndexCompatible`, `Shape.Admitted`: the checks on the shape's own data.
* `committedBitsOf`, `rebindPlan`, `jointPlanOf`: the plan rebound to the selected placement.
* `Shape.HeaderAdmitted`: those checks, the placement and the plan.
* `Shape.ReplayBoundAdmitted`: header admission with the counts that host replay observed.

## Main results

* `Shape.IndexCompatible.route_ne_advisedChunks`: an admitted shape is not on the chunked route.
* `Shape.IndexCompatible.committed_of_advice`: advice comes only with a committed program.
* `Shape.IndexCompatible.keccakLocal_le`: Rust's bound on the Keccak local exponents holds.
* `shapeOf_admitted`, `shapeOf_headerAdmitted`: today's admitted shapes stay admitted.
* `exists_admitted`, `exists_admitted_of_mask`: every configuration has admitted shapes with a
  public program, a committed program, and a committed program with advice.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### The compiled geometry and the advice bound -/

/-- The compiled geometry fits the registration.

* The native sheets are at most the native policy's sheet cap.
* Each address has at most the policy's digit count, each digit at most its digit width.
* The committed row exponent is in the registration's mask.
* The resources of the placement exist and fit the global caps and the registration's caps.

Read `geometryAdmitted r logT logKRam logKBytecode entries placement`. It is the epoch-5 check
`Full.Registration.geometryAdmitted` over epoch-1 entries and the epoch-1 resources
`Full.Epoch1.boundOf`.

`descriptor/domain.rs::RegistrationDescriptor::check_compiled_geometry` -/
def geometryAdmitted (r : Full.Epoch1.Registration) (logT logKRam logKBytecode : ℕ)
    (entries : Full.Epoch1.RecordEntries) (placement : _root_.BinaryJoltQed.Full.Placement) :
    Bool :=
  let native := r.nativePolicy
  let widths := placement.widths logKBytecode logKRam
  2 ^ placement.native.logSheets logKBytecode logKRam ≤ native.nativeSheetsMax &&
    [widths.bytecode, widths.ram].all (fun digits =>
      digits.length ≤ native.digitCountMax && digits.all (· ≤ native.digitWidthMax)) &&
    Full.maskContains r.sizes.committedRowBits (placement.logRows logT) &&
    match Full.Epoch1.boundOf placement r.configuration logT logKRam logKBytecode entries with
    | some bound =>
      bound.staged && bound.tiles ≤ r.caps.tiles &&
        bound.coefficientEntries ≤ r.caps.expandedCoefficients &&
        bound.pointerReadEntries ≤ r.caps.pointerReadEntries
    | none => false

/-- An optional advice region ends inside the `2^logKRam` words of RAM. No advice passes. -/
def adviceInRam (logKRam : ℕ) : Option AdviceShape → Prop
  | some advice => advice.InRam logKRam
  | none => True

instance (logKRam : ℕ) : (advice : Option AdviceShape) → Decidable (adviceInRam logKRam advice)
  | some advice => inferInstanceAs (Decidable (advice.InRam logKRam))
  | none => inferInstanceAs (Decidable True)

/-! ### Header admission -/

/-- The shape passes every header check that reads only its own data.

* The registration passes `RegistrationDescriptor::new`.
* The trace exponent is at most 31 and in the trace mask. The RAM and program-table exponents
  are in their masks.
* The record entries are well formed and enabled by the configuration.
* The RAM exponent is at least 5, and both exponents are in the range of `Layout::check_domain`.
* The capacities fit their domains, the trace and the integer budgets.
* The compiled geometry fits the registration.
* The registration accepts the program, and a committed key fits the shape.
* The registration accepts the advice, or its absence, and the advice region ends inside RAM.
* On the Node route `AdvisedSingle`, no Xbigint class has live records.

Read `s.IndexCompatible`. The checks that read the statement, such as public I/O and the image
of a public program, are the instance's.

`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs::RegistrationDescriptor::new`,
`descriptor/domain.rs::RegistrationDescriptor::validate_dimensions`,
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-verifier/src/proof/execution_header.rs::admit_fields`,
`preprocessing.rs::VerifierPreprocessing::check_bigint_single` -/
structure Shape.IndexCompatible (s : Shape) : Prop where
  /-- The registration is valid. -/
  registration : s.registration.Valid
  /-- The trace, RAM and program-table exponents are in the masks. -/
  dimensions : s.registration.traceAdmitted s.logT = true ∧
    Full.maskContains s.registration.sizes.ramBits s.logKRam.toNat = true ∧
    Full.maskContains s.registration.sizes.bytecodeBits s.logKBytecode = true
  /-- The record entries are well formed and enabled by the configuration. -/
  records : s.records.valid = true ∧ s.records.enabled s.configuration = true
  /-- The RAM exponent is at least `minLogRam`, and both exponents are in range. -/
  layout : Full.minLogRam ≤ s.logKRam.toNat ∧
    Full.layoutExponentsAdmitted s.logKBytecode s.logKRam.toNat = true
  /-- The capacities fit their domains, the trace and the integer budgets. -/
  capacities : s.registration.capacitiesAdmitted s.logT s.records = true
  /-- The compiled geometry fits the registration. -/
  geometry : geometryAdmitted s.registration s.logT s.logKRam.toNat s.logKBytecode s.records
    s.placement = true
  /-- The registration accepts the program index. -/
  program : ProgramIndex.Admitted s.registration s.program
  /-- A committed key matches the shape. -/
  fits : ProgramIndex.Fits s.logKRam.toNat s.logKBytecode s.records s.program
  /-- The registration accepts the advice, or its absence. -/
  advice : AdviceAdmitted s.registration s.program.mode s.advice
  /-- The advice region ends inside RAM. -/
  adviceInRam : adviceInRam s.logKRam.toNat s.advice
  /-- The Node route admits no live Xbigint records. -/
  node : s.registration.isAdvisedSingle = true →
    ∀ flavour : Fin 10, s.records.liveCount (.bigint flavour) = 0

/-- `Shape.Admitted` is `Shape.IndexCompatible`. The name stays for the modules that use it. -/
abbrev Shape.Admitted (s : Shape) : Prop := s.IndexCompatible

instance (s : Shape) : Decidable s.IndexCompatible :=
  decidable_of_iff
    (s.registration.valid = true ∧
      (s.registration.traceAdmitted s.logT = true ∧
        Full.maskContains s.registration.sizes.ramBits s.logKRam.toNat = true ∧
        Full.maskContains s.registration.sizes.bytecodeBits s.logKBytecode = true) ∧
      (s.records.valid = true ∧ s.records.enabled s.configuration = true) ∧
      (Full.minLogRam ≤ s.logKRam.toNat ∧
        Full.layoutExponentsAdmitted s.logKBytecode s.logKRam.toNat = true) ∧
      s.registration.capacitiesAdmitted s.logT s.records = true ∧
      geometryAdmitted s.registration s.logT s.logKRam.toNat s.logKBytecode s.records
        s.placement = true ∧
      ProgramIndex.Admitted s.registration s.program ∧
      ProgramIndex.Fits s.logKRam.toNat s.logKBytecode s.records s.program ∧
      AdviceAdmitted s.registration s.program.mode s.advice ∧
      adviceInRam s.logKRam.toNat s.advice ∧
      (s.registration.isAdvisedSingle = true →
        ∀ flavour : Fin 10, s.records.liveCount (.bigint flavour) = 0))
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

/-! ### The joint plan -/

/-- The committed advice and pointer bits of the reserved M and Xbigint records. An M record
adds its advice bits and the indicator columns of the M pointer with digit widths `widths`. An
Xbigint record adds its advice bits and the indicator columns of the Xbigint call pointer.

It is `Full.committedBitsOf` over epoch-1 entries.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::BitzPlan::with_admitted_pointer`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::charge_records` -/
def committedBitsOf (mirrors : Full.Epoch1.Mirrors) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) (widths : List ℕ) : ℕ :=
  ((List.finRange 13).map fun opcode =>
      entries.capacityOf (.m opcode) *
        ((Full.mDescriptor opcode).adviceBits + Full.pointerCommittedBits widths)).sum +
    ((List.finRange 10).map fun flavour =>
      entries.capacityOf (.bigint flavour) *
        ((Full.bigintDescriptor flavour).adviceBits +
          Full.pointerCommittedBits (mirrors.bigintPointerWidths logT))).sum

/-- The plan rebound to the M pointer with digit widths `widths`. The pointer chunks become the
digit count, and the committed bits are recomputed over the reserved records.

It is `Full.JointPlan.rebind` over epoch-1 entries.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::BitzPlan::with_admitted_pointer` -/
def rebindPlan (mirrors : Full.Epoch1.Mirrors) (logT : ℕ) (entries : Full.Epoch1.RecordEntries)
    (widths : List ℕ) (plan : _root_.BinaryJoltQed.Full.JointPlan) :
    _root_.BinaryJoltQed.Full.JointPlan :=
  { plan with
    pointerChunks := some widths.length
    committedBits := committedBitsOf mirrors logT entries widths }

/-- The joint plan that the verifier uses, or `none` when Rust rejects the header.

* With no M or Xbigint capacity, there is no plan.
* Otherwise the planner must return a plan. A selected plan is rebound to the M pointer of
  `placement` when the placement has one.

Read `jointPlanOf mirrors cfg logT entries placement`. `entries` is the capacity header. The
outer `none` is a rejection, and `some none` is the absence of a plan. Rust's planner returns no
plan exactly when no class is present, and a plan or an error otherwise. The mirror is consulted
only when some class is present, and a mirror that then returns no plan is a rejection.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::bigint_shape` -/
def jointPlanOf (mirrors : Full.Epoch1.Mirrors) (cfg : Configuration) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) (placement : _root_.BinaryJoltQed.Full.Placement) :
    Option (Option _root_.BinaryJoltQed.Full.JointPlan) :=
  if Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries = 0 then some none
  else
    match mirrors.plan cfg logT entries with
    | some (some selected) =>
      some (some (match placement.integerPointer with
        | some widths => rebindPlan mirrors logT entries widths selected
        | none => selected))
    | _ => none

/-- The shape passes every header check, including the placement and the plan.

* The shape's own data passes `Shape.IndexCompatible`.
* The placement is a valid epoch-1 placement of the capacities.
* The placement is the one Rust selects for the capacity header.
* The plan is present exactly when some M or Xbigint class has a capacity. It is the one Rust
  selects for the capacity header, rebound to the M pointer of the selected placement.

Read `s.HeaderAdmitted mirrors`. The mirrors are the geometry code of Rust as Lean functions:
`mirrors.choosePlacement` selects the placement and `mirrors.plan` the BitZ plan. The capacity
header `s.records.reserved` raises each M and Xbigint count to its capacity, since the placement
and the plan read only capacities. Rust's joint dimensions are the shape's trace, RAM and
program-table exponents, which `Shape.IndexCompatible` checks.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`descriptor/joint.rs::RegistrationDescriptor::joint_shape`,
`descriptor/joint.rs::RegistrationDescriptor::joint_dimensions`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::bigint_shape` -/
structure Shape.HeaderAdmitted (mirrors : Full.Epoch1.Mirrors) (s : Shape) : Prop
    extends s.IndexCompatible where
  /-- The placement is a valid placement of the capacities. -/
  placementValid : Full.Epoch1.PlacementAdmitted mirrors s.logT s.logKRam.toNat s.logKBytecode
    s.records s.placement
  /-- The placement is the one that Rust selects for the capacity header. -/
  placementChosen : mirrors.choosePlacement s.configuration s.logT s.logKRam.toNat
    s.logKBytecode s.records.reserved = some s.placement
  /-- The plan is the one that Rust selects for the capacity header, rebound to the M pointer of
  the placement. -/
  planChosen : jointPlanOf mirrors s.configuration s.logT s.records.reserved s.placement =
    some s.plan

/-! ### Replay-bound Node preprocessing -/

/-- **Header admission of a Node proof under replay-bound preprocessing.** The shape passes header
admission. On the Node route `AdvisedSingle`, the live M counts are those that host replay
observed, and the trace exponent is in the replayed mask.

Read `s.ReplayBoundAdmitted mirrors required`. `required` holds the M counts in `MOpcode` order
and the mask of allowed trace exponents. Ordinary verification, including ordinary Node
verification, uses `Shape.HeaderAdmitted`. This predicate is for verification with
preprocessing bound by `with_required_scoped_node_counts`. The recursion guest binds it when it
verifies a scoped frame.
For example, at MUL capacity 4 and a replayed MUL count of 3, a live MUL count of 2 is rejected
here and admitted by `Shape.HeaderAdmitted`.

Rust makes the check for proofs with integer arithmetic, and every Node proof has it.

`crates/binary-jolt-verifier/src/preprocessing.rs::with_required_scoped_node_counts`,
`preprocessing.rs::VerifierPreprocessing::check_bigint_single`,
`crates/binary-jolt-verifier/src/proof/execution_header.rs::admit_fields`,
`crates/binary-jolt-recursion/src/guest/frame.rs::ScopedFrameInput::preprocessing` -/
structure Shape.ReplayBoundAdmitted (mirrors : Full.Epoch1.Mirrors)
    (required : Full.RequiredCounts) (s : Shape) : Prop extends s.HeaderAdmitted mirrors where
  /-- On the Node route, the live M counts are the replayed counts. -/
  replayCounts : s.registration.isAdvisedSingle = true →
    ∀ opcode : Fin 13, s.records.liveCount (.m opcode) = required.counts opcode
  /-- On the Node route, the trace exponent is in the replayed mask. -/
  replayTrace : s.registration.isAdvisedSingle = true →
    Full.maskContains required.exponents s.logT = true

/-! ### Consequences of admission -/

/-- A valid registration supports its WHIR parameter set. -/
private theorem supportedSet_of_valid {r : Full.Epoch1.Registration} (h : r.Valid) :
    r.supportedSet = true := by
  simp only [Full.Epoch1.Registration.Valid, Full.Epoch1.Registration.valid,
    Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2

/-- An admitted shape is not on the chunked continuation route, whatever its program mode. -/
theorem Shape.IndexCompatible.route_ne_advisedChunks {s : Shape} (h : s.IndexCompatible) :
    s.registration.route ≠ some .advisedChunks := by
  intro hroute
  have committed := programMode_of_route hroute (by decide)
  exact s.single ((ProgramIndex.Admitted.programMode_eq h.program).symm.trans committed) hroute

/-- An admitted shape with advice has a committed program. -/
theorem Shape.IndexCompatible.committed_of_advice {s : Shape} (h : s.IndexCompatible)
    (hadvice : s.advice.isSome = true) : s.program.mode = .committed := by
  obtain ⟨advice, hs⟩ := Option.isSome_iff_exists.mp hadvice
  have admitted := h.advice
  rw [hs] at admitted
  exact admitted.1

/-- An admitted shape on a route that requires advice carries advice. -/
theorem Shape.IndexCompatible.advice_isSome {s : Shape} (h : s.IndexCompatible)
    (hrequired : s.registration.requiresAdvice = true) : s.advice.isSome = true := by
  cases hs : s.advice with
  | some _ => rfl
  | none =>
    have admitted := h.advice
    rw [hs] at admitted
    exact absurd (hrequired.symm.trans admitted) (by decide)

/-- A capacity below `2^32` has a local exponent of at most 32. -/
private theorem clog2_le_of_lt {n : ℕ} (h : n < 2 ^ 32) : Full.clog2 n ≤ 32 := by
  unfold Full.clog2 Full.bitWidth
  split
  · omega
  · have := (Nat.log2_lt (by assumption)).2 (lt_of_le_of_lt (Nat.sub_le n 1) h)
    omega

/-- **Rust's bound on the Keccak local exponents holds on every admitted shape.** The local
exponent of a present Keccak partition is at most 32.

Read `h.keccakLocal_le hentry`: `hentry` says partition `sponge` is present with entry `entry`.
Rust rejects a larger exponent when it builds the Keccak geometry. Admission already bounds each
capacity below `2^32`, so the check never fails on an admitted shape. This is why the bound is a
theorem here and not a field of `Shape.IndexCompatible`.

`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs`,
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::new` -/
theorem Shape.IndexCompatible.keccakLocal_le {s : Shape} (h : s.IndexCompatible) {sponge : Bool}
    {entry : Full.Epoch1.RecordEntry} (hentry : s.records.get (.keccak sponge) = some entry) :
    Full.clog2 entry.capacity ≤ 32 := by
  have mem : entry ∈ s.records := List.mem_of_find?_eq_some hentry
  have valid := h.records.1
  simp only [Full.Epoch1.RecordEntries.valid, Bool.and_eq_true, List.all_eq_true] at valid
  have entryValid := valid.1 entry mem
  simp only [Full.Epoch1.RecordEntry.valid, Bool.and_eq_true, decide_eq_true_eq] at entryValid
  obtain ⟨⟨⟨-, -⟩, capacity⟩, -⟩ := entryValid
  exact clog2_le_of_lt capacity

/-! ### Today's shapes -/

/-- Today's admitted shapes are admitted as full shapes.

Today's instance supplies six premises. `PublicDomain` gives `valid`, `mode`, `capacities`,
`ram` and `bytecode`, and `Instance.records` gives `records`. The other three are not fields of
today's instance: `enabled`, `layout`, and `geometry` over the full placement. A public
registration never requires advice and is never on the Node route, so the advice and Node checks
pass. -/
theorem shapeOf_admitted {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (valid : core.registration.Valid)
    (mode : core.registration.programMode = .publicProgram)
    (capacities : core.registration.capacitiesAdmitted core.logT core.records = true)
    (ram : Full.maskContains core.registration.sizes.ramBits core.logKRam.toNat = true)
    (bytecode : Full.maskContains core.registration.sizes.bytecodeBits core.logKBytecode = true)
    (records : core.records.valid = true)
    (enabled : core.records.enabled core.configuration = true)
    (layout : Full.minLogRam ≤ core.logKRam.toNat ∧
      Full.layoutExponentsAdmitted core.logKBytecode core.logKRam.toNat = true)
    (geometry : geometryAdmitted core.registration core.logT core.logKRam.toNat
      core.logKBytecode core.records placement = true) :
    (shapeOf core placement plan).Admitted where
  registration := valid
  dimensions := by
    unfold Full.Epoch1.Registration.capacitiesAdmitted at capacities
    simp only [Bool.and_eq_true] at capacities
    exact ⟨capacities.1.1.1, ram, bytecode⟩
  records := ⟨records, enabled⟩
  layout := layout
  capacities := capacities
  geometry := geometry
  program := ⟨supportedSet_of_valid valid, mode⟩
  fits := trivial
  advice := Bool.eq_false_iff.mpr fun h => by
    have committed : core.registration.programMode = .committed := programMode_of_requiresAdvice h
    rw [mode] at committed
    cases committed
  adviceInRam := trivial
  node h := by
    have committed : core.registration.programMode = .committed := programMode_of_isAdvisedSingle h
    rw [mode] at committed
    cases committed

/-- An admitted full shape of today's data passes header admission when the full placement and
plan are Rust's. The three premises are the placement clauses of `Shape.HeaderAdmitted`. -/
theorem shapeOf_headerAdmitted {mirrors : Full.Epoch1.Mirrors} {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (admitted : (shapeOf core placement plan).Admitted)
    (placementValid : Full.Epoch1.PlacementAdmitted mirrors core.logT core.logKRam.toNat
      core.logKBytecode core.records placement)
    (placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
      core.logKBytecode core.records.reserved = some placement)
    (planChosen : jointPlanOf mirrors core.configuration core.logT core.records.reserved
      placement = some plan) :
    (shapeOf core placement plan).HeaderAdmitted mirrors :=
  { toIndexCompatible := admitted
    placementValid := placementValid
    placementChosen := placementChosen
    planChosen := planChosen }

/-! ### Every configuration has admitted shapes -/

/-- A registration for configuration `cfg`. It copies the Node row and replaces the configuration,
the program mode and the continuation scope. -/
private def sampleRow (cfg : Configuration) (mode : Full.ProgramMode)
    (scope : Full.ContinuationScope) : Full.Epoch1.Registration :=
  { Full.Epoch1.nodeFields with
    configuration := cfg, programMode := mode, continuationScope := scope }

/-- An empty placement on two program-table bits in one digit and eight RAM bits in two digits.
It has one sheet and no rectangles. -/
private def samplePlacement : _root_.BinaryJoltQed.Full.Placement where
  native := { bytecodeChunks := 1, ramChunks := 2 }
  searched := { bytecodeChunks := 1, ramChunks := 2 }
  pointerDigits := none
  logSheets := 0
  integer := none
  integerPointer := none
  integerSegments := []
  rects := []
  integerRects := []
  classRects := []

/-- An empty committed program for `cfg` with a minimal image at RAM word zero. -/
private def sampleKey (cfg : Configuration) : ValidMetadata cfg where
  logKBytecode := 2
  pcBase := 0
  entryPc := 0
  lowestAddress := 0
  dimension := by decide
  entryAligned := rfl
  extent := 0
  imageStart := 0
  logImageWords := Full.minLogImageWords
  families := (Full.familyCodes cfg).map fun kind => ⟨kind, 0⟩
  familiesExact := by simp [Function.comp_def]
  familiesBounded := by simp
  pcAligned := rfl
  extentFits := by decide
  noWrap := by decide
  staticFits := by decide
  imageRange := by decide

/-- A one-word region at RAM word zero holding one byte of advice. -/
private def sampleAdvice : AdviceShape where
  startWord := 0
  capacityBytes := 8
  byteLength := 1
  nonempty := by decide
  within := by decide
  capacityPow2 := by decide
  startAligned := rfl
  logWordsBounded := by decide

/-- A shape over `sampleRow` with no records, `logT = 10`, `logKRam = 8` and `logKBytecode = 2`. -/
private def sampleShape (cfg : Configuration) (mode : Full.ProgramMode)
    (scope : Full.ContinuationScope) (program : ProgramIndex cfg) (advice : Option AdviceShape)
    (hscope : scope ≠ .advised) : Shape where
  registration := sampleRow cfg mode scope
  logT := 10
  logKRam := 8
  logKBytecode := 2
  records := []
  placement := samplePlacement
  plan := none
  program := program
  advice := advice
  single := fun _ => route_ne_advisedChunks hscope

/-- A public program without advice on a single-execution row. -/
private def publicWitness (cfg : Configuration) : Shape :=
  sampleShape cfg .publicProgram .singleOnly .publicProgram none (by decide)

/-- A committed program without advice on a single-execution row. -/
private def committedWitness (cfg : Configuration) : Shape :=
  sampleShape cfg .committed .singleOnly (.committed (sampleKey cfg)) none (by decide)

/-- A committed program with advice on a row of single advised executions. -/
private def advisedWitness (cfg : Configuration) : Shape :=
  sampleShape cfg .committed .singleAdvised (.committed (sampleKey cfg)) (some sampleAdvice)
    (by decide)

/-- Every configuration is one of the 64 of `Configuration.all`. -/
private theorem mem_all (cfg : Configuration) : cfg ∈ Configuration.all := by
  obtain ⟨m, zicclsm, zbc, xgf128, xkeccak, xbigint⟩ := cfg
  cases m <;> cases zicclsm <;> cases zbc <;> cases xgf128 <;> cases xkeccak <;> cases xbigint <;>
    decide

/-- The three witnesses are admitted at every configuration. -/
private theorem witnesses_admitted : ∀ cfg ∈ Configuration.all,
    (publicWitness cfg).Admitted ∧ (committedWitness cfg).Admitted ∧
      (advisedWitness cfg).Admitted := by
  decide +kernel

/-- Every configuration has an admitted shape for each program mode, with or without advice.

Advice needs a committed program, so the premise `h` excludes only a public program with advice.
The witnesses have no records, so this says nothing about large capacities. It shows that the
header rules reject no configuration. The placement and the plan of `Shape.HeaderAdmitted` come
from the mirrors, which are parameters, so the witnesses do not cover them.

`descriptor/mod.rs::RegistrationDescriptor::check_parameters` -/
theorem exists_admitted (cfg : Configuration) (mode : Full.ProgramMode) (advised : Bool)
    (h : advised = true → mode = .committed) :
    ∃ s : Shape, s.configuration = cfg ∧ s.program.mode = mode ∧ s.advice.isSome = advised ∧
      s.Admitted := by
  have admitted := witnesses_admitted cfg (mem_all cfg)
  cases mode with
  | publicProgram =>
    cases advised with
    | false => exact ⟨publicWitness cfg, rfl, rfl, rfl, admitted.1⟩
    | true => exact absurd (h rfl) (by decide)
  | committed =>
    cases advised with
    | false => exact ⟨committedWitness cfg, rfl, rfl, rfl, admitted.2.1⟩
    | true => exact ⟨advisedWitness cfg, rfl, rfl, rfl, admitted.2.2⟩

/-- The configuration whose add-on bits are the low six bits of `n`. -/
private def configurationOfMask (n : ℕ) : Configuration where
  m := n.testBit 0
  zicclsm := n.testBit 1
  zbc := n.testBit 2
  xgf128 := n.testBit 3
  xkeccak := n.testBit 4
  xbigint := n.testBit 5

/-- Below 64, `configurationOfMask` inverts `Configuration.mask`. -/
private theorem mask_configurationOfMask : ∀ n < 64, (configurationOfMask n).mask = n := by
  decide

/-- Every add-on mask below 64 is the configuration of admitted shapes, as in `exists_admitted`.
`crates/binary-jolt-arith/src/configuration.rs::Configuration::from_mask` -/
theorem exists_admitted_of_mask {n : ℕ} (hn : n < 64) (mode : Full.ProgramMode) (advised : Bool)
    (h : advised = true → mode = .committed) :
    ∃ s : Shape, s.configuration.mask = n ∧ s.program.mode = mode ∧ s.advice.isSome = advised ∧
      s.Admitted := by
  obtain ⟨s, hcfg, hrest⟩ := exists_admitted (configurationOfMask n) mode advised h
  exact ⟨s, hcfg ▸ mask_configurationOfMask n hn, hrest⟩

end BinaryJoltQed.Spec.Full.Epoch1
