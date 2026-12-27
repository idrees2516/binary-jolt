import BinaryJoltQed.Piop.Composition.Full.InScopeShape
import BinaryJoltQed.Piop.Composition.Full.Interface.Support
import BinaryJoltQed.Spec.Full.Epoch1.PlanLayout

/-!
# Supported shapes with no add-on beyond M and Zicclsm are today's shapes

`todayFullShape_spec` goes from today's epoch-1 shapes to full shapes. This file goes back. A
full shape that the proof supports with every flag off, and that passes header admission and the
plan checks, is plain: no add-on beyond M and Zicclsm, a public program, no advice, and records
only of enabled families. A plain shape is `shapeOf` of its own projection, placement and plan.

Header admission fixes the placement to the one the placement mirror selects. That is the full
placement of today's shape `fullPlacement s.core` exactly when the mirror selects it, which the
mirror laws `RetainedPlacementLaw` and `IntegerPlacementLaw` give for a shape with an admitted
epoch-1 instance. Rust computes one placement for the capacity header; the laws say that the
mirror and the epoch-1 model of that computation agree. Then the shape is `todayFullShape`.

## Main definitions

* `SupportFlags.plain`: no feature beyond today's epoch-1 proofs is covered.

## Main results

* `plainShape_of_supported`, `plainShape_of_planLayoutAdmitted`: a supported shape at the plain
  flags is plain.
* `PlainShape.eq_shapeOf`: a plain shape is `shapeOf` of its projection, placement and plan.
* `PlainShape.eq_todayFullShape`, `PlainShape.eq_todayFullShape_of_laws`: with header admission,
  a plain shape is the full shape of its projection.
-/

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape shapeOf fullPlacement fullPlan slotSpanLogBits)
open Schedule (PlainShape)

/-- **No feature beyond today's epoch-1 proofs.** Public programs only, no advice and no add-on
beyond M and Zicclsm, which the flags do not restrict. The shapes these flags support are the shapes
today's verifier covers.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
def SupportFlags.plain : SupportFlags :=
  ⟨false, false, false, false, false, false⟩

/-- **A supported shape with no add-on beyond M and Zicclsm is plain.** At the plain flags the shape
has a public program, no advice and no add-on beyond M and Zicclsm. Admission adds that every record
entry belongs to an enabled family, as Rust's header reader requires.
`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::read_header` -/
theorem plainShape_of_supported {s : Shape} (supported : SupportedShape SupportFlags.plain s)
    (admitted : s.Admitted) : PlainShape s := by
  obtain ⟨committed, advice, zbc, xgf128, xkeccak, xbigint⟩ := supported
  refine ⟨?_, ?_, ?_, ?_, admitted.records.2, ?_, ?_⟩
  · exact Bool.eq_false_iff.2 fun h => Bool.false_ne_true (zbc h)
  · exact Bool.eq_false_iff.2 fun h => Bool.false_ne_true (xgf128 h)
  · exact Bool.eq_false_iff.2 fun h => Bool.false_ne_true (xkeccak h)
  · exact Bool.eq_false_iff.2 fun h => Bool.false_ne_true (xbigint h)
  · cases h : s.program.mode with
    | publicProgram => rfl
    | committed => exact absurd (committed h) Bool.false_ne_true
  · exact Option.not_isSome_iff_eq_none.1 fun h => Bool.false_ne_true (advice h)

/-- **A supported shape with no add-on beyond M and Zicclsm that passes the plan checks is
plain.** These are the
premises of the top statements (`FullComplete` and its siblings) at the plain flags. The plan
checks contain header admission, which contains admission. -/
theorem plainShape_of_planLayoutAdmitted {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    {s : Shape} (supported : SupportedShape SupportFlags.plain s)
    (checked : s.PlanLayoutAdmitted mirrors slotSpanLogBits) : PlainShape s :=
  plainShape_of_supported supported
    checked.toPlanHeaderAdmitted.toHeaderAdmitted.toIndexCompatible

namespace Schedule.PlainShape

variable {s : Shape}

/-- **A plain shape is `shapeOf` of its projection, placement and plan.** `shapeOf` fixes a
public program and no advice, and copies everything else from the epoch-1 projection, which
keeps the registration, the exponents and the records. -/
theorem eq_shapeOf (plain : PlainShape s) : s = shapeOf s.core s.placement s.plan := by
  obtain ⟨registration, logT, logKRam, logKBytecode, records, placement, plan, program, advice,
    single⟩ := s
  have noAdvice : advice = none := plain.noAdvice
  subst noAdvice
  cases program with
  | publicProgram => rfl
  | committed key => exact absurd plain.publicProgram nofun

/-- **Header admission fixes the placement to the mirror's choice.** When the mirror selects the
full placement of the projection, the shape's placement is that placement.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem placement_eq_fullPlacement {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    (header : s.HeaderAdmitted mirrors)
    (chosen : mirrors.choosePlacement s.configuration s.logT s.logKRam.toNat s.logKBytecode
      s.records.reserved = some (fullPlacement s.core)) :
    s.placement = fullPlacement s.core :=
  Option.some.inj (header.placementChosen.symm.trans chosen)

/-- **With header admission a plain shape is the full shape of its projection**, when the
placement mirror selects the full placement of the projection. The plan is then the planner's
plan at that placement, `fullPlan`.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem eq_todayFullShape {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    (plain : PlainShape s) (header : s.HeaderAdmitted mirrors)
    (chosen : mirrors.choosePlacement s.configuration s.logT s.logKRam.toNat s.logKBytecode
      s.records.reserved = some (fullPlacement s.core)) :
    s = todayFullShape mirrors s.core := by
  have placed := placement_eq_fullPlacement header chosen
  have planned : fullPlan mirrors s.core = s.plan := by
    have h := header.planChosen
    rw [placed] at h
    exact congrArg (Option.getD · none) h
  refine plain.eq_shapeOf.trans ?_
  rw [placed, ← planned]

/-- **Under the placement laws a plain admitted shape is the full shape of its projection.** The
laws choose the full placement for a shape with an admitted epoch-1 instance
(`Spec.Full.Epoch1.placementChosen_of_laws`).
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem eq_todayFullShape_of_laws {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    (plain : PlainShape s) (header : s.HeaderAdmitted mirrors)
    (retained : Spec.Full.Epoch1.RetainedPlacementLaw mirrors)
    (integer : Spec.Full.Epoch1.IntegerPlacementLaw mirrors) (i : Spec.Epoch1.Instance s.core) :
    s = todayFullShape mirrors s.core :=
  eq_todayFullShape plain header (Spec.Full.Epoch1.placementChosen_of_laws retained integer i)

end Schedule.PlainShape

end BinaryJoltQed.Piop.Composition.Full
