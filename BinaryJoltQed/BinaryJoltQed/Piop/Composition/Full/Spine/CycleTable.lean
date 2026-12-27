import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle
import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Table

/-!
# The committed table that the final cycle reduction reads, for a full shape

The final cycle reduction reads the committed table through `Reduce.Cycles.SizedTable`. For a
full shape the shape alone fixes that table. The committed sheets are the trace sheets of the
witness message. Committed column $z$ is column $z \bmod 256$ of sheet $\lfloor z / 256 \rfloor$.
The trace sheets are the native sheets, the sheets that the native read addresses fill.

The table reads no public program and no admitted descriptor. So a committed program and a
shape with several native sheets have one too.

## Main definitions

* `fullTable`: the committed table of a full shape.

## Main statements

* `fullTable_logTraceSheets`: when the native sheets fit, the trace sheets are the native sheets.
* `fullTable_grows`: the table grows exactly when the shape's derived growth flag says so.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Protocol.Tables (ofBool)

/-- **The committed table of a full shape.** It reads the trace sheets of the witness message.
Committed column $z$ is column $z \bmod 256$ of sheet $\lfloor z / 256 \rfloor$. A cell reads its
bit as the field element 0 or 1.

The committed sheet exponent is the placement's. The trace sheet exponent is the native one,
capped at the committed one. Rust passes the native sheets as the trace sheets. The cap keeps
the table well formed for every shape. Rust rejects a table whose trace sheets exceed its
committed sheets. So whenever Rust accepts, the cap does nothing (`fullTable_logTraceSheets`).

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:313-314`,
`stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorRead::lifted` -/
def fullTable (s : Shape) : Reduce.Cycles.SizedTable s.core.logT (committedBundle s) where
  logTraceSheets :=
    min (s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat)
      s.core.placement.logSheets
  logCommittedSheets := s.core.placement.logSheets
  trace_le := min_le_right _ _
  cells d cycle column :=
    ofBool (d.2.1 ⟨column / 256, Nat.div_lt_of_lt_mul column.isLt⟩ cycle
      ⟨column % 256, Nat.mod_lt _ (by norm_num)⟩)

/-- **When the native sheets fit, the trace sheets are the native sheets.** Suppose the native
sheets fit in the committed sheets, which Rust checks. Then the cap of `fullTable` does nothing.
The trace sheet exponent is the native layout's, which Rust passes to the family member.
`stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted` -/
theorem fullTable_logTraceSheets (s : Shape)
    (fits : s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat ≤
      s.placement.logSheets) :
    (fullTable s).logTraceSheets =
      s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat :=
  min_eq_left fits

/-- **The table grows exactly when the native sheets are fewer than the committed sheets.** This
is the growth test of the shape's derived facts, with no admission premise.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::grows` -/
theorem fullTable_grows (s : Shape) :
    (fullTable s).grows =
      decide (s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat <
        s.placement.logSheets) := by
  simp only [Reduce.Cycles.SizedTable.grows, fullTable, min_lt_iff, lt_irrefl, or_false]
  rfl

end BinaryJoltQed.Piop.Composition.Full.Spine
