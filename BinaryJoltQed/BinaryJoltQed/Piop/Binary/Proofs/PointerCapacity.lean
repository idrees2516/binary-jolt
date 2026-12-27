import BinaryJoltQed.Piop.Binary.Defs.CommittedPointer

/-!
# A placed binary family has a positive capacity

The tensor claims of the stored pointer need a positive capacity (`readClaimHolds_iff`). Rust's
`RecordPieces::new` rejects a capacity of zero. Admission never reaches it: a binary family is
present only when its capacity sum is positive, and the placement places only present families.

## Main statements

* `Full.Epoch1.capacity_pos_of_mem_binaryFamilies`: a present binary family has a positive
  capacity.
* `Full.Epoch1.capacity_pos_of_binaryRectsOf`: so does a family that the placement places.
* `CommittedPointer.capacity_pos_of_binaryRectsOf`: the same for a stored pointer read from the
  placement.
-/

namespace BinaryJoltQed

namespace Full.Epoch1

/-- **A present binary family has a positive capacity**: `binaryFamilies` drops a family whose
capacity sum is zero.
`stages/link/binary/descriptor/retained.rs::RecordEntries::capacity` -/
theorem capacity_pos_of_mem_binaryFamilies {entries : RecordEntries} {family : BinaryFamily}
    (h : family ∈ binaryFamilies entries) : 0 < family.capacity := by
  obtain ⟨gf, -, hgf⟩ := List.mem_filterMap.mp h
  cases gf <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgf
    split_ifs at hgf with hzero
    obtain rfl := Option.some.inj hgf
    exact Nat.pos_of_ne_zero hzero

/-- A placed binary family is a present one. -/
theorem mem_binaryFamilies_of_binaryRectsOf {placement : Placement}
    {logT logKRam logKBytecode : ℕ} {entries : RecordEntries} {gf : Bool}
    {family : BinaryFamily} {rects : List Rect}
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    family ∈ binaryFamilies entries := by
  cases hfind : (binaryFamilies entries).find? (·.gf == gf) with
  | none => simp [binaryRectsOf, hfind] at h
  | some found =>
    have hfound : found = family := by
      simp only [binaryRectsOf, hfind] at h
      revert h
      cases keccakSegmentsOn logT (placement.widths logKBytecode logKRam) entries <;> simp_all
      intro h
      obtain ⟨_, -, hsome⟩ := Option.bind_eq_some_iff.mp h
      exact (Prod.mk.inj (Option.some.inj hsome)).1
    exact hfound ▸ List.mem_of_find?_eq_some hfind

/-- **A placed binary family has a positive capacity.**

How to read it: `binaryRectsOf` returns a family only when it finds a present one, and a present
family has a positive capacity sum.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::place` -/
theorem capacity_pos_of_binaryRectsOf {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool} {family : BinaryFamily} {rects : List Rect}
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    0 < family.capacity :=
  capacity_pos_of_mem_binaryFamilies (mem_binaryFamilies_of_binaryRectsOf h)

end Full.Epoch1

namespace Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **A stored pointer read from the placement has a positive capacity**: the premise
`0 < pointer.family.capacity` of `readClaimHolds_iff` holds when the pointer's family and
rectangles are those that the placement gives for the family `gf`.

Why the premise: it says the pointer sits on a placed binary family, which admission requires
for every occupied binary family.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem capacity_pos_of_binaryRectsOf {placement : Full.Placement}
    {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries} {gf : Bool}
    (h : Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects)) :
    0 < pointer.family.capacity :=
  Full.Epoch1.capacity_pos_of_binaryRectsOf h

end Piop.Binary.CommittedPointer

end BinaryJoltQed
