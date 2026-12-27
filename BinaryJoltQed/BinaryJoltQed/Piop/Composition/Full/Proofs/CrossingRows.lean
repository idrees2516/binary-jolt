import BinaryJoltQed.Piop.Composition.Full.Defs.CrossingRecords
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Materialization
import BinaryJoltQed.Spec.Proofs.Blocks

/-!
# The crossing-row decoder inverts the pointer encoder

A crossing row stores each pointer as indicator bits, one per nonzero digit value
(`encodedPointer`). The decoder of the full run reads them back with `Full.Epoch1.readAffine`
over the widths `Spec.straddleWidths n` (`readIndicators`). This file proves that the read
returns the pointer that was written, for every pointer that fits in `n` bits.

## Main statements

* `readIndicators_encodedPointer`: reading the indicators of a pointer returns the pointer.
* `RowDecodes.decodeCrossingRow_eq`: a row that decodes to a projected record is decoded to that
  same record by `decodeCrossingRow`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Spec (PointerIndicator pointerIndicators straddleWidths readDigits
  straddleSum)
open BinaryJoltQed.Piop.Reduce.Ports (pointerWidth encodedPointer StraddleFamily)
open BinaryJoltQed.Piop.Reduce.Ports.Epoch1 (Geometry Row RowDecodes placedIndicator
  placedIndicator_bit indicator_length)

/-- **Each indicator cell of a pointer tests the digit value it names.** The cell at index
`cells.idxOf d` of the flattened indicator list holds the bit `d.bit x` of the encoded pointer.

Why the premise: `d` is one of the pointer's indicators, so its index is a cell of the row. -/
private theorem encoded_at_idxOf (n x : ℕ) {d : PointerIndicator}
    (mem : d ∈ (pointerIndicators (straddleWidths n)).flatten) :
    (if h : (pointerIndicators (straddleWidths n)).flatten.idxOf d < pointerWidth n then
        encodedPointer n x ⟨_, h⟩ else false) = d.bit x := by
  have inside : (pointerIndicators (straddleWidths n)).flatten.idxOf d <
      (pointerIndicators (straddleWidths n)).flatten.length := List.idxOf_lt_length_of_mem mem
  have width := inside
  rw [indicator_length] at width
  rw [dite_eq_left_of_eq_true (eq_true width), ← placedIndicator_bit]
  congr 1
  exact List.getElem_idxOf inside

/-- **Reading a pointer's indicators returns the pointer.** Write `x` with `encodedPointer n x`,
one bit per nonzero digit value. Reading those bits with `readIndicators n` gives back `x`.

How to read it: `readIndicators n` is `Full.Epoch1.readAffine (Spec.straddleWidths n)` on the
row's indicator columns.

Why the premise: `x < 2 ^ n` says that `x` fits in the pointer's `n` bits. A larger value
would lose its high digits.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::packed_cell` -/
theorem readIndicators_encodedPointer (n x : ℕ) (bound : x < 2 ^ n) :
    readIndicators n (encodedPointer n x) = x := by
  unfold readIndicators _root_.BinaryJoltQed.Full.Epoch1.readAffine
  apply readDigits
  · rwa [straddleSum]
  · intro d mem
    exact encoded_at_idxOf n x mem

/-- **The crossing-row decoder reads the record that a row decodes to.** If the row's indicators
encode the cycle and first word of `p`, and its increment is `p`'s, then `decodeCrossingRow`
returns `p`.

Why the premise: `RowDecodes row p` says that the row stores the canonical indicators of `p`,
with both pointers in range. It is what the crossing checks certify on a live rank.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records` -/
theorem RowDecodes.decodeCrossingRow_eq {geometry : Geometry} {family : StraddleFamily}
    {row : Row geometry family} {p : Straddle.Projected} (decodes : RowDecodes row p) :
    decodeCrossingRow row = p := by
  have cycle : readIndicators geometry.ports.logCycles row.cycleAux = p.cycle := by
    rw [decodes.cycle]
    exact readIndicators_encodedPointer _ _ decodes.cycleBound
  have base : readIndicators geometry.ports.logRamWords row.baseAux = p.baseWord := by
    rw [decodes.base]
    exact readIndicators_encodedPointer _ _ (Nat.lt_of_succ_lt decodes.baseBound)
  cases p
  simp only [decodeCrossingRow, Straddle.Projected.mk.injEq] at cycle base ⊢
  exact ⟨cycle, base, decodes.delta.symm⟩

end BinaryJoltQed.Piop.Composition.Full
