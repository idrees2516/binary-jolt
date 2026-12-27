import BinaryJoltQed.Piop.Composition.Full.Program.BaseReplay
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# A placed header at a frame

The committed replay reads the message's sheets through an epoch-1 placed header
`f : PlacedHeader`. This module says when such a header belongs to a full shape and a frame
(`HeaderAtFrame`). It derives the layout facts of the replay from that tie, the header's own
admission and the instance, with no placement check of the shape.

## What the replay reads of the header

The replay is `Constraints.Run.Epoch1.replayOfRows`. It reads more of the header than the sums
of its widths.

* The record entries are valid (`PlacedHeader.records`). The census bounds read it.
* The M layout is the one the epoch-1 search selects (`PlacedHeader.admitted`, first clause).
  The rank binding and the capacity replay read it.
* The rectangles have the segment sizes and lie inside the table (`PlacedHeader.admitted`). The
  cell decoding reads it.
* The widths pass the layout facts at the header's exponents.

So the replay needs a whole `PlacedHeader`. It does not need that header to come from the
shape's projection `s.core`. `HeaderAtFrame` ties only the registration, the exponents and the
final PC to the shape and the frame. The header itself is what acceptance supplies.

## Why not the projection's placement check

`s.core.Placed` runs the epoch-1 placement selection on the projection `s.core`. Rust never
runs it: it admits the full placement (`with_retained_layout`). The two disagree once the
configuration has Zbc, Xgf128 or Keccak. Take Zbc with one carryless-multiply entry of
capacity 1 and no crossing entries. The full placement keeps the record's retained rectangles:
one per group width of the record shape, so separate rectangles for the record words and for
each pointer group. `basePlacement` keeps them in its rectangles. The epoch-1 selection sees an
empty crossing prefix and selects none of them. So the rectangle clause of `s.core.Placed`
fails, although the shape is admitted. This was argued from the definitions, not computed.
Rust builds the retained segments in `RetainedShape::new`
(`stages/link/binary/descriptor.rs::RetainedShape::with_precomputed`), one per group
width and capacity span (`BinaryRecordShape::segment_exponents`,
`descriptor.rs::BinaryRecordShape::segment_exponents`). Its test
`retained_entries_place_only_present_record_pieces`
(`descriptor/tests.rs::retained_entries_place_only_present_record_pieces`) counts three rectangles
per group width for a Zbc entry of capacity 20. `FamilyDescriptor::with_binary`
(`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_binary`) admits that
placement. `Shape.Admitted` never compares the placement with any selection, so other admitted
shapes fail it too.

`HeaderAtFrame.of_placed` shows that the projection's header is one case, when it is placed.

## Main definitions

* `HeaderAtFrame`: the header has the shape's registration and exponents and the frame's final
  PC.
* `HeaderGeometryChecked`: the placement and plan clauses of header admission. The full
  verifier does not check them.

## Main statements

* `HeaderAtFrame.layoutFacts`: the header's widths pass the layout facts at the shape's
  exponents.
* `HeaderAtFrame.frame_logKRam`, `HeaderAtFrame.frame_logKBytecode`: at an instance, the frame's
  exponents are the sums of the header's widths.
* `admitted_trace`: an admitted shape has a trace exponent from 1 to 31.
* `HeaderAtFrame.exponentRange`: the header's widths are in the exponent range.
* `headerAdmitted_iff`: header admission is shape admission plus `HeaderGeometryChecked`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Protocol.Tables (logKRam logKBytecode)
open BinaryJoltQed.Spec.Epoch1 (PlacedHeader)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame Shape Instance CommittedOracle)

variable {s : Shape}

/-- **A placed header at shape `s` and frame `frame`.** The header has the shape's registration,
trace exponent and program-table exponent. Its RAM exponent is the shape's, and its final PC is
the frame's. Its record entries and placement are free.

Read `HeaderAtFrame s frame f`. Each field ties one value the replay reads to the statement.
The header's own admission (`PlacedHeader.records`, `PlacedHeader.admitted`) gives the rest.
Rust admits the placement of the full header (`with_retained_layout`). The epoch-1 header the
replay reads is the one acceptance supplies.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_header_geometry` -/
structure HeaderAtFrame (s : Shape) (frame : Frame) (f : PlacedHeader) : Prop where
  /-- The header's registration is the shape's. -/
  registration : f.registration = s.registration
  /-- The header's trace exponent is the shape's. -/
  logT : f.logT = s.logT
  /-- The header's RAM exponent is the shape's. -/
  logKRam : f.header.logKRam = s.logKRam
  /-- The header's program-table exponent is the shape's. -/
  logKBytecode : f.logKBytecode = s.logKBytecode
  /-- The header's final PC is the frame's. -/
  finalPc : f.header.finalPc = frame.finalPc

/-- **The projection's header, when it is placed.** If the projection `s.core` passes the
epoch-1 placement check, its header at the frame's final PC is a header at the frame.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem HeaderAtFrame.of_placed (placed : s.core.Placed) (frame : Frame) :
    HeaderAtFrame s frame (s.core.frame placed frame.finalPc) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

namespace HeaderAtFrame

variable {frame : Frame} {f : PlacedHeader}

/-- **The header's widths pass the layout facts.** They pass Rust's per-width checks and the
layout check, and they sum to the shape's RAM and program-table exponents.

The header's admission gives the facts at its own exponents. The tie moves them to the shape's.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_header_geometry` -/
theorem layoutFacts (atFrame : HeaderAtFrame s frame f) :
    Verifier.LayoutFacts s.logKBytecode s.logKRam.toNat f.widths := by
  obtain ⟨checked, admissible, ram, bytecode⟩ :
      Verifier.LayoutFacts f.logKBytecode f.header.logKRam.toNat f.widths := f.admitted.2.1
  exact ⟨checked, admissible, ram.trans (congrArg UInt8.toNat atFrame.logKRam),
    bytecode.trans atFrame.logKBytecode⟩

/-- **The frame's RAM exponent is the sum of the header's widths.** The instance fixes the
frame's RAM exponent to the shape's, and the header's widths sum to the shape's.
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem frame_logKRam {I : InstructionSet} {oracle : CommittedOracle I}
    (inst : Instance I oracle s) (atFrame : HeaderAtFrame s inst.frame f) :
    inst.frame.logKRam = Protocol.Tables.logKRam f.widths :=
  inst.ramExponent.trans atFrame.layoutFacts.2.2.1.symm

/-- **The frame's program-table exponent is the sum of the header's widths.** The instance
fixes it to the shape's, and the header's widths sum to the shape's.
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem frame_logKBytecode {I : InstructionSet} {oracle : CommittedOracle I}
    (inst : Instance I oracle s) (atFrame : HeaderAtFrame s inst.frame f) :
    inst.frame.logKBytecode = Protocol.Tables.logKBytecode f.widths :=
  inst.bytecodeExponent.trans atFrame.layoutFacts.2.2.2.symm

end HeaderAtFrame

/-- **An admitted shape has a trace exponent from 1 to 31.** The registration admits the trace
exponent. A valid registration's trace mask lies within the exponents from 1 to 31.
`admission/descriptor/domain.rs::RegistrationDescriptor::validate_dimensions` -/
theorem admitted_trace (admitted : s.Admitted) :
    1 ≤ s.logT ∧ s.logT ≤ _root_.BinaryJoltQed.Full.logTMax := by
  have trace := admitted.dimensions.1
  simp only [_root_.BinaryJoltQed.Full.Epoch1.Registration.traceAdmitted, Bool.and_eq_true,
    decide_eq_true_eq] at trace
  obtain ⟨high, contains⟩ := trace
  have valid := admitted.registration
  simp only [_root_.BinaryJoltQed.Full.Epoch1.Registration.Valid,
    _root_.BinaryJoltQed.Full.Epoch1.Registration.valid, Bool.and_eq_true] at valid
  have sizes := valid.1.1.1.1.2
  simp only [_root_.BinaryJoltQed.Full.SizeMasks.valid, _root_.BinaryJoltQed.Full.maskWithin,
    Bool.and_eq_true, beq_iff_eq] at sizes
  rw [← sizes.1.1.1.1.1.2] at contains
  simp only [_root_.BinaryJoltQed.Full.maskContains, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_land] at contains
  have allowed : _root_.BinaryJoltQed.Full.maskContains
      (_root_.BinaryJoltQed.Full.exponentMask 1 _root_.BinaryJoltQed.Full.logTMax) s.logT =
        true := by
    simp only [_root_.BinaryJoltQed.Full.maskContains, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨contains.1, contains.2.2⟩
  rw [_root_.BinaryJoltQed.Full.maskContains_exponentMask
    (by simp [_root_.BinaryJoltQed.Full.logTMax])] at allowed
  exact ⟨allowed.1, high⟩

/-- **The header's widths are in the exponent range.** The trace exponent is from 1 to 32, the
RAM exponent from 5 to 32, and the program-table exponent from 1 to 28.

The trace bound is `admitted_trace`. The other two read the shape's exponents, which the
header's widths sum to (`HeaderAtFrame.layoutFacts`).
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem HeaderAtFrame.exponentRange {frame : Frame} {f : PlacedHeader} (admitted : s.Admitted)
    (atFrame : HeaderAtFrame s frame f) : Protocol.ExponentRange f.logT f.widths := by
  obtain ⟨-, -, ram, bytecode⟩ := atFrame.layoutFacts
  have trace := admitted_trace admitted
  rw [← atFrame.logT] at trace
  obtain ⟨low, exponents⟩ := admitted.layout
  simp only [_root_.BinaryJoltQed.Full.layoutExponentsAdmitted, Bool.and_eq_true,
    decide_eq_true_eq] at exponents
  simp only [_root_.BinaryJoltQed.Full.minLogRam, _root_.BinaryJoltQed.Full.maxLogBytecode,
    _root_.BinaryJoltQed.Full.maxLogKRam, _root_.BinaryJoltQed.Full.logTMax] at low exponents trace
  refine ⟨⟨trace.1, by omega⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-! ### The header check that the full verifier does not perform -/

/-- **The header geometry check.** Three facts about the shape's placement and plan.

* The placement is a valid epoch-1 placement of the shape's capacities.
* It is the placement that Rust selects for the capacity header.
* The plan is the one that Rust selects, rebound to the placement's M pointer.

Read `HeaderGeometryChecked mirrors s`. The mirrors are Rust's geometry code as Lean functions.
These are the three clauses of `Shape.HeaderAdmitted` beyond `Shape.Admitted`.

Where Rust gets it: Rust reads no placement from the proof. `CheckedInputs::check_header_geometry`
builds the family descriptor with `FamilyDescriptor::with_retained_layout`, which derives the
placement from the capacities. So in Rust the placement is the selected one by construction.

Whether the full verifier performs it: no. The full verifier is indexed by the shape. Its
instance carries only `Shape.Admitted` (`Instance.admitted`), and no stage compares the
placement with `mirrors.choosePlacement`. So acceptance does not give this fact. Only release
admission gives it (`Shape.ReleaseAdmitted.header`), before the protocol runs.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_header_geometry`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
def HeaderGeometryChecked (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (s : Shape) :
    Prop :=
  _root_.BinaryJoltQed.Full.Epoch1.PlacementAdmitted mirrors s.logT s.logKRam.toNat
      s.logKBytecode s.records s.placement ∧
    mirrors.choosePlacement s.configuration s.logT s.logKRam.toNat s.logKBytecode
      s.records.reserved = some s.placement ∧
    Spec.Full.Epoch1.jointPlanOf mirrors s.configuration s.logT s.records.reserved s.placement =
      some s.plan

/-- **Header admission is shape admission plus the header geometry check.** So a verifier that
checks `Shape.Admitted` and `HeaderGeometryChecked` gives `Shape.HeaderAdmitted`.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_header_geometry` -/
theorem headerAdmitted_iff {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} :
    s.HeaderAdmitted mirrors ↔ s.Admitted ∧ HeaderGeometryChecked mirrors s :=
  ⟨fun h => ⟨h.toIndexCompatible, h.placementValid, h.placementChosen, h.planChosen⟩,
    fun ⟨admitted, valid, chosen, plan⟩ => ⟨admitted, valid, chosen, plan⟩⟩

end BinaryJoltQed.Piop.Composition.Full.Program
