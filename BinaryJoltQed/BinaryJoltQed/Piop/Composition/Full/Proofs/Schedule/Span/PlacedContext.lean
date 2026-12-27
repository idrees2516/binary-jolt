import BinaryJoltQed.Piop.Composition.Full.Embedding.AdmittedLayout

/-!
# The admitted context of a full statement at its placement's widths

Rust's verifier keeps one layout in `CheckedInputs`. `check_layout` builds the native layout from
the two exponents, and the record placement may replace it: `with_retained_layout` clones it or
runs the retained search, and the M and Xbigint placements replace it again. Each step stores the
selected layout back (`CheckedInputs::layout` is `families.layout()`), and the cycle reduction
reads that layout. So the reduction runs at the placement's widths, the widths that the full
ledger prices (`Shape.ledgerBase`), not at the native widths that the full frame records.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::pack_io`,
`statement/integer.rs::CheckedInputs::attach_admitted_integer_counts`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::CheckedInputs::prepare_bigint_shape`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`

`Instance.placedContext` is that context for a full statement. The frame and the shape do not
determine a `Verifier.Admitted` alone: its statement holds a trusted program with encoded rows,
and its header holds the commitment bytes. A committed key has no rows at all. So the context
takes the program and the commitment as arguments, with the facts that tie the program to the
frame (`ProgramAtFrame`).

## Main definitions

* `PlacementLayoutFacts`: the placement's widths pass the layout facts at the shape's exponents.
* `ProgramAtFrame`: a trusted program has the frame's metadata, extent and RAM bound.
* `Instance.placedContext`: the admitted context of a full statement at the placement's widths.

## Main results

* `Instance.placedContext_widths`, `Instance.placedContext_logT`: its widths are the shape's
  placement widths and its trace exponent is the shape's.
* `Instance.placementLayoutFacts_of_keeps`: the layout facts hold when the placement keeps the
  native layout.

`PublicSource.metadataProgram` (`MetadataProgram.lean`) is a program at the frame for a public
source of any configuration.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Verifier
open Protocol (ExponentRange)
open BinaryJoltQed.Full (InstructionSet)

/-- **The placement's widths pass the layout facts**: Rust's per-width checks, one sheet, and the
sums are the shape's two exponents.

Rust builds every placement layout through the checked layout constructors. It holds for every
admitted header whose M and Xbigint placement keeps its base layout or takes a chunk-count
candidate (`Shape.HeaderAdmitted.placementLayoutFacts`), and when the placement keeps the native
layout (`Instance.placementLayoutFacts_of_keeps`).
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`
(the call of `RecordPlacement::with_native_entries`) -/
def PlacementLayoutFacts (s : Shape) : Prop :=
  LayoutFacts s.logKBytecode s.logKRam.toNat s.core.widths

/-- **A trusted program at the frame**: it has the frame's program-table exponent, PC base,
lowest address and extent, and its image region ends inside RAM. These are the program fields
that admission reads besides the rows.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
structure ProgramAtFrame (frame : Frame) (program : TrustedProgram) : Prop where
  /-- The program-table exponent is the frame's. -/
  logKBytecode : program.logKBytecode = frame.metadata.logKBytecode
  /-- The PC base is the frame's. -/
  pcBase : program.pcBase = frame.metadata.pcBase
  /-- The lowest address is the frame's. -/
  lowestAddress : program.lowestAddress = frame.metadata.lowestAddress
  /-- The rows end at the frame's extent. -/
  extent : program.rows.extent = frame.extent
  /-- `ImageOutsideRam` passed: the image region ends inside the frame's RAM. -/
  imageInRam : program.imageStart + 2 ^ program.logImageWords ≤ 2 ^ Protocol.Tables.logKRam
    frame.widths

namespace Instance

variable {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape} (x : Instance I oracle s)

include x in
/-- The shape's trace exponent fits the header's trace byte. -/
theorem logT_toUInt8 : s.logT.toUInt8.toNat = s.logT := by
  have small := x.logT_le
  rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The placement's RAM exponent is the frame's. -/
theorem placed_logKRam (placed : PlacementLayoutFacts s) :
    Protocol.Tables.logKRam s.core.widths = Protocol.Tables.logKRam x.frame.widths :=
  placed.2.2.1.trans x.ramExponent.symm

/-- **The admitted context of a full statement at its placement's widths.** It is the context
that Rust's cycle reduction reads: the frame's statement and checks, the header at the shape's
exponents and the frame's final PC, and the shape's placement widths. `program` is the trusted
program and `commitment` the header's commitment bytes, which the frame does not hold.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::pack_io` -/
def placedContext (program : TrustedProgram) (at_ : ProgramAtFrame x.frame program)
    (placed : PlacementLayoutFacts s) (commitment : ByteArray) : Verifier.Admitted where
  statement := ⟨program, x.frame.memoryLayout, x.frame.inputs, x.frame.outputs, x.frame.panic⟩
  header := ⟨s.logT.toUInt8, s.logKRam, x.frame.finalPc, commitment⟩
  widths := s.core.widths
  ram := placed.2.2.1
  io := x.frame.io
  ioOf := x.frame.ioOf
  maskEnd_le := by rw [x.placed_logKRam placed]; exact x.frame.maskFits
  dims := by
    obtain ⟨trace, -, -⟩ := x.exponentRange
    refine ⟨?_, ?_, ?_⟩
    · change 1 ≤ s.logT.toUInt8.toNat ∧ s.logT.toUInt8.toNat ≤ 32
      rw [x.logT_toUInt8]
      exact trace
    · rw [x.placed_logKRam placed]
      exact x.exponentRange.ram
    · rw [placed.2.2.2, ← x.layoutFacts.2.2.2]
      exact x.exponentRange.bytecode
  widthsChecked := placed.1
  admissible := placed.2.1
  bytecode := placed.2.2.2.trans (x.bytecodeExponent.symm.trans at_.logKBytecode.symm)
  ramAligned := by rw [at_.lowestAddress]; exact x.frame.ramAligned
  ramFits := by rw [at_.lowestAddress, x.placed_logKRam placed]; exact x.frame.ramFits
  imageInRam := by rw [x.placed_logKRam placed]; exact at_.imageInRam
  finalChecked := by rw [at_.pcBase, at_.logKBytecode]; exact x.frame.finalChecked
  protectedWords := x.frame.protectedWords
  protectedOf := by
    rw [at_.pcBase, at_.extent, x.placed_logKRam placed]
    exact x.frame.protectedOf

variable (program : TrustedProgram) (at_ : ProgramAtFrame x.frame program)
  (placed : PlacementLayoutFacts s) (commitment : ByteArray)

/-- **The placed context has the shape's placement widths.** -/
theorem placedContext_widths :
    (x.placedContext program at_ placed commitment).widths = s.core.widths :=
  rfl

/-- **The placed context has the shape's trace exponent.** -/
theorem placedContext_logT :
    (x.placedContext program at_ placed commitment).logT = s.logT :=
  x.logT_toUInt8

include x in
/-- **The placement's widths pass the layout facts when the placement keeps the native layout.**
Then they are the frame's widths, which `check_layout` checked.
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem placementLayoutFacts_of_keeps
    (keeps : layoutOf s.logKBytecode s.logKRam.toNat = some s.core.widths) :
    PlacementLayoutFacts s := by
  unfold PlacementLayoutFacts
  rw [show s.core.widths = x.frame.widths from Option.some.inj (keeps.symm.trans x.layoutOf_eq)]
  exact x.layoutFacts

end Instance

end BinaryJoltQed.Spec.Full.Epoch1
