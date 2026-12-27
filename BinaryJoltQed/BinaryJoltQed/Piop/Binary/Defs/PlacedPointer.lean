import BinaryJoltQed.Piop.Binary.Defs.CommittedPointer

/-!
# The committed pointer of a placed binary family

A `CommittedPointer` takes its family, auxiliary width and rectangles as free fields. Other
modules build it by hand, so its fields stay as they are. This file builds it from a
placement instead. The family and its rectangles are those that `Full.Epoch1.binaryRectsOf`
returns, and the auxiliary width is the placement's (`Full.Epoch1.binaryAux`).

The constructor only looks the family up. It does not check that the placement is admitted
(`Full.Epoch1.PlacementAdmitted`). So it does not show that the rectangles have the segment
sizes. It also takes the digit layout as an argument, so it does not show that the digit
columns fit the auxiliary width.

This file also builds the digit layout from a digit count: the balanced layout that Rust builds
for the binary pointer. `PlacedBinaryFamily` takes its layout from the placement's digit count
in this way, and its digit columns then fit the auxiliary width.

## Main definitions

* `DigitLayout.balanced`: the balanced digit layout of a digit count.
* `DigitLayout.ofCount`: the balanced layout of a digit count that the retained search tries.
* `CommittedPointer.ofPlacement`: the committed pointer of the family `gf` of a placement.

## Main statements

* `DigitLayout.pos_le_of_mem_pointerDigitCounts`: a searched digit count is positive and at
  most the number of cycle bits.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

namespace DigitLayout

/-- **The balanced digit layout of `count` digits over `logT` cycle bits.** The first
$\log T \bmod d$ digits have $\lfloor \log T / d \rfloor + 1$ bits. The others have
$\lfloor \log T / d \rfloor$ bits.

How to read it: digit `digit` has width `logT / count`, plus one when its index is below
`logT % count`. `Protocol.Layout.balancedWidths` lists the same widths
(`DigitLayout.ofFn_balanced_width`).

Why the premises: `hCount` and `hLe` make every digit at least one bit wide.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::PointerLayout::balanced` -/
def balanced (logT count : ℕ) (hCount : 0 < count) (hLe : count ≤ logT) : DigitLayout logT where
  digitCount := count
  width digit := logT / count + if digit.val < logT % count then 1 else 0
  width_pos _ := Nat.lt_of_lt_of_le (Nat.div_pos hLe hCount) (Nat.le_add_right _ _)
  covers := by
    have hExtra :
        (Finset.range count).filter (· < logT % count) = Finset.range (logT % count) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      exact and_iff_right_of_imp fun hi => hi.trans (Nat.mod_lt logT hCount)
    refine (Fin.sum_univ_eq_sum_range
      (fun i => logT / count + if i < logT % count then 1 else 0) count).trans ?_
    show ∑ i ∈ Finset.range count, (logT / count + if i < logT % count then 1 else 0) = logT
    rw [Finset.sum_add_distrib, Finset.sum_boole, hExtra]
    simp [Nat.div_add_mod]

/-- **A searched digit count is positive and at most the number of cycle bits.** The retained
search tries only counts in `pointerDomain`, which asks both.
`binary/descriptor.rs::PointerLayout::balanced_for_trace` -/
theorem pos_le_of_mem_pointerDigitCounts {logT count : ℕ}
    (h : count ∈ Full.pointerDigitCounts logT) : 0 < count ∧ count ≤ logT := by
  have hDomain := (List.mem_filter.mp h).2
  simp only [Full.pointerDomain, Bool.and_eq_true, decide_eq_true_eq] at hDomain
  exact ⟨hDomain.1.1.1.2, hDomain.1.1.2⟩

/-- **The balanced digit layout of a searched digit count.** It is `balanced` with the bounds of
`pos_le_of_mem_pointerDigitCounts`.

Why the premise: `h` says the retained search tries `count`, as admission asks of the
placement's digit count (`Full.Epoch1.PlacementAdmitted.pointer`).
`binary/descriptor.rs::PointerLayout::balanced_for_trace` -/
def ofCount (logT count : ℕ) (h : count ∈ Full.pointerDigitCounts logT) : DigitLayout logT :=
  balanced logT count (pos_le_of_mem_pointerDigitCounts h).1
    (pos_le_of_mem_pointerDigitCounts h).2

end DigitLayout

namespace CommittedPointer

variable {O : OracleBundle}

/-- **The committed pointer of the binary family `gf` on a placement.** Its family and
rectangles are those the placement gives for `gf`. Its auxiliary width is the placement's
pointer width.

How to read the arguments: `layout` is the descriptor's digit layout and `cell` the committed
bit of each cell. `placement`, `logT`, `logKRam`, `logKBytecode` and `entries` locate the
family's rectangles.

Why the premise: `hPresent` says the placement holds the family. `binaryRectsOf` is `none`
for an absent family, for an incomplete run of rectangles, and when a Keccak partition has no
segments. Rust has no pointer for the family in the same three cases. In the Keccak case,
`build_keccak` fails, so `RetainedShape::new` fails before any binary family is placed.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::place`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::new`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs::build_keccak`,
`binary/descriptor.rs::BinaryRecordShape::group_widths` -/
def ofPlacement {logT : ℕ} (layout : DigitLayout logT) (placement : Full.Placement)
    (logKRam logKBytecode : ℕ) (entries : Full.Epoch1.RecordEntries) (gf : Bool)
    (hPresent : (Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome)
    (cell : O.Data → ℕ × ℕ → Bool) : CommittedPointer O logT where
  layout := layout
  family := ((Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).get
    hPresent).1
  aux := Full.Epoch1.binaryAux placement logT
  rects := ((Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).get
    hPresent).2
  cell := cell

end CommittedPointer

end BinaryJoltQed.Piop.Binary
