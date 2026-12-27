import BinaryJoltQed.Piop.Composition.Full.Instances.Plain.Projected

/-!
# Plan admission does not give the size law of the release rows

The top statements quantify over shapes that pass the plan checks (`Shape.PlanLayoutAdmitted`)
and release admission (`Shape.ReleaseAdmitted`). This file shows that the second premise is
needed for today's protocol: some plain shape passes the plan checks at the placement mirror but
breaks the size law of the release rows, which the epoch-1 projection needs. Header admission
checks only that the registration is valid, and validity bounds the trace and RAM masks by the
implementation ranges; Rust's production policy admits only the rows that the soundness
certificate covers, all of which follow the size law.

## Main results

* `exists_planLayoutAdmitted_not_releaseSizes`: an RV64I shape with traces up to 2^29 passes the
  plan checks at the placement mirror and is not release-admitted.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape slotSpanLogBits OutsidePlacement TabledParts placementMirrors
  ReleaseSizes)

open Spec.Full.Epoch1 (allocate_nil)

/-- RV64I with no add-on. -/
private def plainConfiguration : Bytecode.Configuration :=
  ⟨false, false, false, false, false, false⟩

/-- The Node row at RV64I with a public program, single executions and traces from 1 to 29. -/
private def wideTraceRow : _root_.BinaryJoltQed.Full.Epoch1.Registration :=
  { _root_.BinaryJoltQed.Full.Epoch1.nodeFields with
    configuration := plainConfiguration
    programMode := _root_.BinaryJoltQed.Full.ProgramMode.publicProgram
    continuationScope := _root_.BinaryJoltQed.Full.ContinuationScope.singleOnly
    sizes := { _root_.BinaryJoltQed.Full.Epoch1.nodeFields.sizes with
      traceBits := _root_.BinaryJoltQed.Full.exponentMask 1 29 } }

/-- One program-table chunk and two RAM chunks. -/
private def wideTraceNative : _root_.BinaryJoltQed.Full.NativeLayout := ⟨1, 2⟩

/-- The default layout of two program-table bits and eight RAM bits, with no rectangles. -/
private def wideTracePlacement : _root_.BinaryJoltQed.Full.Placement where
  native := wideTraceNative
  searched := wideTraceNative
  pointerDigits := none
  logSheets := 0
  integer := none
  integerPointer := none
  integerSegments := []
  rects := []
  integerRects := []
  classRects := []

/-- A shape over `wideTraceRow` with no records, `logT = 10`, `logKRam = 8`, `logKBytecode = 2`
and no plan. -/
private def wideTraceShape : Shape where
  registration := wideTraceRow
  logT := 10
  logKRam := 8
  logKBytecode := 2
  records := []
  placement := wideTracePlacement
  plan := none
  program := .publicProgram
  advice := none
  single := fun _ => Spec.Full.Epoch1.route_ne_advisedChunks (by decide)

/-- The placement mirror selects the default layout for the shape: no retained family, no M. -/
private theorem wideTrace_choosePlacement {outside : OutsidePlacement} {parts : TabledParts} :
    (placementMirrors outside parts).choosePlacement plainConfiguration 10 8 2 [] =
      some wideTracePlacement := by
  have default : _root_.BinaryJoltQed.Full.NativeLayout.default 2 8 = some wideTraceNative := by
    decide
  have alloc := allocate_nil (logT := 10)
    (used := Protocol.Layout.fixedColumns + wideTraceNative.indicators 2 8)
    (leading := fun _ => false) (by decide) (by decide)
  have notRetained : _root_.BinaryJoltQed.Full.Epoch1.retained [] = false := rfl
  have sheets : wideTraceNative.logSheets 2 8 = 0 := by decide
  have rows : 10 + 0 ≤ _root_.BinaryJoltQed.Full.maxLogRows := by decide
  simp only [_root_.BinaryJoltQed.Full.Epoch1.Mirrors.choosePlacement, guard, default,
    Option.isSome_some, ↓reduceIte, Option.pure_def,
    _root_.BinaryJoltQed.Full.Epoch1.Mirrors.placeRetained, notRetained, Bool.false_eq_true,
    _root_.BinaryJoltQed.Full.Epoch1.Mirrors.placeEmpty, Option.failure_eq_none,
    placementMirrors, plainConfiguration, Spec.Full.Epoch1.todayAllocate, Option.bind_eq_bind,
    Option.bind_some, sheets, add_zero, rows, alloc, Option.map_some, List.map_nil, Bool.or_self,
    Option.bind_fun_some, Option.some.injEq]
  rfl

/-- The shape passes header admission, the plan's checks and the layout comparison at the
placement mirror. -/
private theorem wideTrace_planLayoutAdmitted {outside : OutsidePlacement} {parts : TabledParts} :
    wideTraceShape.PlanLayoutAdmitted (placementMirrors outside parts) slotSpanLogBits where
  toIndexCompatible := by decide +kernel
  placementValid := by
    constructor
    all_goals first
      | exact ⟨false, false, rfl⟩
      | decide
      | (intro _ mem; simp [wideTraceShape, wideTracePlacement] at mem)
      | rfl
  placementChosen := wideTrace_choosePlacement
  planChosen := rfl
  levels _ mem := by cases mem
  shared _ mem := by cases mem
  planLayout _ mem := by cases mem

/-- **Plan admission does not give the size law at the placement mirror.** The shape
`wideTraceShape` is RV64I with a public program and no advice, at the trace exponent 10, the RAM
exponent 8 and no records. Its registration is the Node row with traces from 1 to 29.
Registration validity bounds the trace mask only by the implementation range up to 31, so the
shape passes header admission, the plan checks and the layout comparison at
`placementMirrors outside parts`, for every `outside` and `parts`: with no records it has no plan,
and the mirror selects the default layout. Its trace mask contains 29, so it breaks
`ReleaseSizes`, and the release policy rejects the row: no domain of the soundness certificate has
traces above 28.

So a top statement over the plan-admitted shapes alone would read today's protocol at shapes
where the epoch-1 projection is undefined; the top statements also quantify over release
admission, which gives the size law (`releaseSizes_of_releaseAdmitted`).
`admission/descriptor/mod.rs::RegistrationDescriptor::check_parameters`,
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::TRACE_MAX`,
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::general_sizes`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers` -/
theorem exists_planLayoutAdmitted_not_releaseSizes (outside : OutsidePlacement)
    (parts : TabledParts) :
    ∃ s : Shape, SupportedShape SupportFlags.plain s ∧
      s.PlanLayoutAdmitted (placementMirrors outside parts) slotSpanLogBits ∧
      ¬ ReleaseSizes s.core.registration ∧ ¬ s.ReleaseAdmitted (placementMirrors outside parts) :=
  have sizes : ¬ ReleaseSizes wideTraceShape.core.registration := by
    unfold Spec.Full.Epoch1.ReleaseSizes
    decide
  ⟨wideTraceShape, by unfold SupportedShape; decide, wideTrace_planLayoutAdmitted, sizes,
    fun released => sizes (Spec.Full.Epoch1.releaseSizes_of_releaseAdmitted released.release)⟩

end BinaryJoltQed.Piop.Composition.Full
