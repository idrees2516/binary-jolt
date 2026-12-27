import BinaryJoltQed.Spec.Full.Epoch1.ProgramIndex
import BinaryJoltQed.Spec.Full.Epoch1.AdviceShape

/-!
# The shape of a full epoch-1 statement

A shape fixes everything public about a protocol run before the statement's own values. It has
the registration, the trace and memory exponents and the declared record capacities. It also has
the committed placement and the BitZ plan that Rust derives from them, the program index and the
advice region. The top theorems quantify over every shape, for all 64 configurations.

The placement is the full-statement placement `Full.Placement`. It can describe the Xbigint
rectangles and the M pointer, which today's epoch-1 placement `Spec.Placement` cannot. The plan
is the joint BitZ plan `Full.JointPlan`. `Shape.core` projects a shape to today's shape.

Continuations are out of scope. A shape therefore excludes the one route that splits a committed
program into chunks.

## Main definitions

* `Shape`: the public data of one execution.
* `baseRect`, `basePlacement`: the projection of a full placement to today's placement.
* `Shape.core`: the projection of a shape to today's shape.
* `shapeOf`: today's shape, with a full placement and plan, as a public program without advice.

## Main results

* `shapeOf_core`: projecting `shapeOf core placement plan` gives back `core` when the full
  placement projects to today's placement.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### The shape -/

/-- The public data that fixes the protocol of one execution.

* `registration` is the registration row. Its configuration may be any of the 64 masks.
* `logT`, `logKRam` and `logKBytecode` are the trace, RAM and program-table exponents.
* `records` are the declared record entries in wire order.
* `placement` is the committed placement and `plan` the joint BitZ plan, `none` without M and
  Xbigint capacities.
* `program` says whether the verifier holds the program rows or a committed key.
* `advice` is the untrusted advice region, `none` without advice.
* `single` excludes the chunked route for a committed program.

The route `advisedChunks` proves one chunk of a continuation, which this model does not cover.
Every other route proves one whole execution. The premise names the committed mode because only
a committed registration reaches that route. A public program on such a registration is never
admitted.

`descriptor/route.rs::DescriptorFields::classify_route` -/
structure Shape where
  /-- The registration row, including the configuration and the domain bounds. -/
  registration : Full.Epoch1.Registration
  /-- The trace exponent. -/
  logT : ℕ
  /-- The RAM word-address exponent, as the header stores it. -/
  logKRam : UInt8
  /-- The padded program-table exponent. -/
  logKBytecode : ℕ
  /-- The declared record entries in wire order, with capacities and optional live counts. -/
  records : Full.Epoch1.RecordEntries
  /-- The committed placement of the capacities. -/
  placement : _root_.BinaryJoltQed.Full.Placement
  /-- The joint BitZ plan, `none` when no M or Xbigint class has a capacity. -/
  plan : Option _root_.BinaryJoltQed.Full.JointPlan
  /-- The program: public rows or a committed key for the configuration. -/
  program : ProgramIndex registration.configuration
  /-- The untrusted advice region, `none` without advice. -/
  advice : Option AdviceShape
  /-- A committed program is not on the chunked continuation route. -/
  single : program.mode = .committed → registration.route ≠ some .advisedChunks

/-- The configuration of a shape: RV64I and the enabled add-ons. -/
abbrev Shape.configuration (s : Shape) : Configuration :=
  s.registration.configuration

/-! ### The projection to today's shape -/

/-- A rectangle of the full placement as a rectangle of today's placement. The two structures
have the same four fields. -/
def baseRect (rect : _root_.BinaryJoltQed.Full.Rect) : Spec.Rect :=
  { column := rect.column
    row := rect.row
    logColumns := rect.logColumns
    logRows := rect.logRows }

/-- The part of a full placement that today's placement records.

* The chunk counts are those of the selected native layout.
* The M part is today's advice layout of the M capacities, with the advice choice of the full
  placement and one pointer chunk per digit of the M pointer. Its ranks are the physical ranks
  of the reservation, padded or not. Rust's `AdviceLayout::padded` changes only the ranks.
* The rectangles are the retained ones, then the M ones. Today's placement has no Xbigint
  rectangles, so the projection drops them.

The projection forgets the searched layout, the binary pointer and the Xbigint rectangles. Read
`basePlacement placement`.

`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::padded` -/
def basePlacement (placement : _root_.BinaryJoltQed.Full.Placement) : Spec.Placement :=
  { bytecodeChunks := placement.native.bytecodeChunks
    ramChunks := placement.native.ramChunks
    logSheets := placement.logSheets
    integer := placement.integer.map fun reservation =>
      { Spec.adviceLayout reservation.capacities reservation.inWord
          (placement.integerPointer.getD []).length with
        ranks := reservation.ranks }
    rects := (placement.rects ++ placement.integerRects).map baseRect }

/-- The projection of a shape to today's epoch-1 shape. It keeps the registration, the
exponents and the records, and it projects the placement with `basePlacement`. It drops the
plan, the program index and the advice. -/
def Shape.core (s : Shape) : Spec.Epoch1.Shape where
  registration := s.registration
  logT := s.logT
  logKRam := s.logKRam
  logKBytecode := s.logKBytecode
  records := s.records
  placement := basePlacement s.placement

@[simp] theorem Shape.core_registration (s : Shape) : s.core.registration = s.registration := rfl

@[simp] theorem Shape.core_configuration (s : Shape) : s.core.configuration = s.configuration :=
  rfl

@[simp] theorem Shape.core_logT (s : Shape) : s.core.logT = s.logT := rfl

@[simp] theorem Shape.core_logKRam (s : Shape) : s.core.logKRam = s.logKRam := rfl

@[simp] theorem Shape.core_logKBytecode (s : Shape) : s.core.logKBytecode = s.logKBytecode := rfl

@[simp] theorem Shape.core_records (s : Shape) : s.core.records = s.records := rfl

@[simp] theorem Shape.core_placement (s : Shape) : s.core.placement = basePlacement s.placement :=
  rfl

/-! ### Today's shapes -/

/-- Today's epoch-1 shape as a full shape: a public program and no advice. The full placement
and the plan are extra data, since today's placement cannot describe them. `shapeOf_core` shows
that the result projects back to `core` when `placement` projects to today's placement.

Read `shapeOf core placement plan`. The top theorems of today are the full theorems at these
shapes. -/
def shapeOf (core : Spec.Epoch1.Shape) (placement : _root_.BinaryJoltQed.Full.Placement)
    (plan : Option _root_.BinaryJoltQed.Full.JointPlan) : Shape where
  registration := core.registration
  logT := core.logT
  logKRam := core.logKRam
  logKBytecode := core.logKBytecode
  records := core.records
  placement := placement
  plan := plan
  program := .publicProgram
  advice := none
  single := by intro h; cases h

section shapeOf

variable (core : Spec.Epoch1.Shape) (placement : _root_.BinaryJoltQed.Full.Placement)
  (plan : Option _root_.BinaryJoltQed.Full.JointPlan)

@[simp] theorem shapeOf_registration :
    (shapeOf core placement plan).registration = core.registration := rfl

@[simp] theorem shapeOf_configuration :
    (shapeOf core placement plan).configuration = core.configuration := rfl

@[simp] theorem shapeOf_placement : (shapeOf core placement plan).placement = placement := rfl

@[simp] theorem shapeOf_plan : (shapeOf core placement plan).plan = plan := rfl

@[simp] theorem shapeOf_program : (shapeOf core placement plan).program = .publicProgram := rfl

@[simp] theorem shapeOf_advice : (shapeOf core placement plan).advice = none := rfl

end shapeOf

/-- Today's shape is the projection of its full shape, once the full placement projects to
today's placement. -/
theorem shapeOf_core {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (h : basePlacement placement = core.placement) : (shapeOf core placement plan).core = core := by
  cases core
  exact congrArg (Spec.Epoch1.Shape.mk _ _ _ _ _) h

end BinaryJoltQed.Spec.Full.Epoch1
