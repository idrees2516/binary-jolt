import BinaryJoltQed.Piop.Binary.Defs.PlacedPointer
import BinaryJoltQed.Piop.Binary.Proofs.PointerCapacity

/-!
# The committed pointer of a placed family sits on its placement

`CommittedPointer.ofPlacement` reads its family and rectangles from `binaryRectsOf`. So the
premise `hPlaced` of the stored segments holds for it, and its family carries the requested GF
flag.

## Main statements

* `Full.Epoch1.find?_eq_some_of_binaryRectsOf`: a placed family is the family that
  `binaryRectsOf` looks up.
* `Full.Epoch1.gf_of_binaryRectsOf`: a placed family carries the requested GF flag.
* `CommittedPointer.binaryRectsOf_ofPlacement`: the placed pointer's family and rectangles are
  the placement's.
* `CommittedPointer.ofPlacement_gf`: the placed pointer's family carries the requested GF flag.
* `Full.Epoch1.retained_of_binaryRectsOf_isSome`: a placed binary family needs retained
  rectangles.
* `Full.Epoch1.pointerDigits_of_admitted`: an admitted placement that holds a binary family has a
  binary pointer of a searched digit count.
* `DigitLayout.ofFn_balanced_width`: the balanced layout has the widths of
  `Protocol.Layout.balancedWidths`.
-/

noncomputable section

namespace BinaryJoltQed.Full.Epoch1

/-- **A placed family is the family that `binaryRectsOf` looks up**: the first present family
with the requested GF flag.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::place` -/
theorem find?_eq_some_of_binaryRectsOf {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool} {family : BinaryFamily} {rects : List Rect}
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    (binaryFamilies entries).find? (·.gf == gf) = some family := by
  cases hfind : (binaryFamilies entries).find? (·.gf == gf) with
  | none => simp [binaryRectsOf, hfind] at h
  | some found =>
    simp only [binaryRectsOf, hfind] at h
    revert h
    cases keccakSegmentsOn logT (placement.widths logKBytecode logKRam) entries <;> simp_all
    intro h
    obtain ⟨_, -, hsome⟩ := Option.bind_eq_some_iff.mp h
    exact (Prod.mk.inj (Option.some.inj hsome)).1

/-- **A placed family carries the requested GF flag.** -/
theorem gf_of_binaryRectsOf {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool} {family : BinaryFamily} {rects : List Rect}
    (h : binaryRectsOf placement logT logKRam logKBytecode entries gf = some (family, rects)) :
    family.gf = gf := by
  simpa using List.find?_some (find?_eq_some_of_binaryRectsOf h)

/-- A positive capacity sum of a family kind comes from some entry of that kind. -/
private theorem exists_entry_of_familyCapacity_ne_zero {entries : RecordEntries}
    {kind : FamilyKind} (h : familyCapacity entries kind ≠ 0) :
    ∃ entry ∈ entries, entry.type.family = kind := by
  by_contra hnone
  apply h
  have hnil : entries.filter (·.type.family == kind) = [] :=
    List.filter_eq_nil_iff.mpr fun entry hentry hkind =>
      hnone ⟨entry, hentry, by simpa using hkind⟩
  simp [familyCapacity, hnil]

/-- **A present binary family needs retained rectangles**: its capacity sum is positive, so some
entry is an Xgf128 or Zbc entry.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem retained_of_mem_binaryFamilies {entries : RecordEntries} {family : BinaryFamily}
    (h : family ∈ binaryFamilies entries) : retained entries = true := by
  obtain ⟨gf, -, hgf⟩ := List.mem_filterMap.mp h
  unfold retained
  cases gf <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgf
    split_ifs at hgf with hzero
    obtain ⟨entry, hentry, hkind⟩ := exists_entry_of_familyCapacity_ne_zero hzero
    exact List.any_eq_true.mpr ⟨entry, hentry, by simp only [hkind]; decide⟩

/-- **A placed binary family needs retained rectangles.** -/
theorem retained_of_binaryRectsOf_isSome {placement : Placement} {logT logKRam logKBytecode : ℕ}
    {entries : RecordEntries} {gf : Bool}
    (h : (binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome) :
    retained entries = true := by
  obtain ⟨⟨_, _⟩, hsome⟩ := Option.isSome_iff_exists.mp h
  exact retained_of_mem_binaryFamilies (mem_binaryFamilies_of_binaryRectsOf hsome)

/-- **An admitted placement that holds a binary family has a binary pointer**, of a digit count
that the retained search tries.

Why the premises: `hAdmitted` is admission of the placement, whose `pointer` clause gives the
pointer for retained entries. `hPresent` says the placement holds the family, so the entries are
retained.
`binary/descriptor.rs::PointerLayout::balanced_for_trace` -/
theorem pointerDigits_of_admitted {mirrors : Mirrors} {placement : Placement}
    {logT logKRam logKBytecode : ℕ} {entries : RecordEntries} {gf : Bool}
    (hAdmitted : PlacementAdmitted mirrors logT logKRam logKBytecode entries placement)
    (hPresent : (binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome) :
    ∃ digits ∈ pointerDigitCounts logT, placement.pointerDigits = some digits :=
  hAdmitted.pointer.1 (retained_of_binaryRectsOf_isSome hPresent)

end BinaryJoltQed.Full.Epoch1

namespace BinaryJoltQed.Piop.Binary.DigitLayout

/-- **The balanced layout has the widths of `Protocol.Layout.balancedWidths`**, low digit
first. So its digit columns are those that `Full.Epoch1.binaryPointerColumns` counts.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::PointerLayout::balanced` -/
theorem ofFn_balanced_width (logT count : ℕ) (hCount : 0 < count) (hLe : count ≤ logT) :
    List.ofFn (balanced logT count hCount hLe).width =
      Protocol.Layout.balancedWidths logT count := by
  apply List.ext_getElem
  · simp [balanced, Protocol.Layout.balancedWidths]
  · intro i _ _
    simp [balanced, Protocol.Layout.balancedWidths]

end BinaryJoltQed.Piop.Binary.DigitLayout

namespace BinaryJoltQed.Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript

variable {O : OracleBundle} {logT : ℕ} (layout : DigitLayout logT) (placement : Full.Placement)
  (logKRam logKBytecode : ℕ) (entries : Full.Epoch1.RecordEntries) (gf : Bool)
  (hPresent : (Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome)
  (cell : O.Data → ℕ × ℕ → Bool)

/-- **The placed pointer sits on its placement**: its family and rectangles are those that the
placement gives for `gf`. This is the premise `hPlaced` of the stored segments. -/
theorem binaryRectsOf_ofPlacement :
    Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf =
      some ((ofPlacement layout placement logKRam logKBytecode entries gf hPresent cell).family,
        (ofPlacement layout placement logKRam logKBytecode entries gf hPresent cell).rects) :=
  (Option.some_get hPresent).symm

/-- **The placed pointer's family carries the requested GF flag.** -/
theorem ofPlacement_gf :
    (ofPlacement layout placement logKRam logKBytecode entries gf hPresent cell).family.gf = gf :=
  Full.Epoch1.gf_of_binaryRectsOf
    (binaryRectsOf_ofPlacement layout placement logKRam logKBytecode entries gf hPresent cell)

/-- **The placed pointer has a positive capacity.** -/
theorem ofPlacement_capacity_pos :
    0 < (ofPlacement layout placement logKRam logKBytecode entries gf hPresent
      cell).family.capacity :=
  Full.Epoch1.capacity_pos_of_binaryRectsOf
    (binaryRectsOf_ofPlacement layout placement logKRam logKBytecode entries gf hPresent cell)

end BinaryJoltQed.Piop.Binary.CommittedPointer
