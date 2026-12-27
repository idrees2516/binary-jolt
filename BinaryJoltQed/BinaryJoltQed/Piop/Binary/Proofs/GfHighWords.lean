import BinaryJoltQed.Piop.Binary.Defs.PlacedView
import BinaryJoltQed.Piop.Binary.Proofs.BooleanIncrement
import BinaryJoltQed.Piop.Binary.Proofs.ColumnWords

/-!
# The committed Xgf128 high words are bits

An Xgf128 family commits its high increment as the word group of its records
(`binary/descriptor.rs::BinaryRecordShape::word_layouts`). A view on its placement reads each word
bit from a committed Boolean cell, or reads zero where the word group has no cell. So the premise
on the committed words of `BinaryView.highBoolean_of_certified` holds with no further fact.

## Main statements

* `CommittedPointer.placedWord_isBit`: a placed committed word holds bits.
* `BinaryView.onPlacement_committedCells`: the premise `hCells` of `committedWords_isBit` for a
  view on its placement, when the pointer reads the committed sheets.
* `TraceSources.highBoolean_of_onPlacement`: the claim on the cube gives a Boolean high
  increment, with no premise on the committed words.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Composition.Full (committedBundle)
open Spec.Full.Epoch1 (Shape)
open Protocol.Tables (IsBit)

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **A placed committed word holds bits.** Each bit is a committed Boolean cell read as 0 or 1,
or 0 where the word group has no cell.
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
theorem placedWord_isBit (data : O.Data) (record bit : ℕ) :
    IsBit (pointer.placedWord data record bit) := by
  obtain ⟨b, h⟩ := pointer.placedWord_bit data record bit
  rw [h]
  cases b
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

end CommittedPointer

namespace BinaryView

/-- **The premise `hCells` for a view on its placement.** Take a view over the committed bundle
on its placement. If each pointer cell reads a cell of the committed sheets, every word bit is
zero or a committed cell.

How to read it: the view's word is the placed word (`onPlacement`). A bit with no cell in the
word group reads zero.

Why the premise is there: `hRead` says where the pointer's cells sit in the committed sheets.
The pointer's cell reader is a field, so the placement alone does not fix it.
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
theorem onPlacement_committedCells (s : Shape) (base : BinaryView (committedBundle s))
    (pointer : CommittedPointer (committedBundle s) base.logT)
    (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
    (hRead : ∀ data c, ∃ cycle column,
      (if pointer.cell data c then (1 : F128) else 0) = committedCell s data cycle column)
    (data : (committedBundle s).Data) (record bit : ℕ) :
    (base.onPlacement pointer hLive).committed data record bit = 0 ∨
      ∃ cycle column, (base.onPlacement pointer hLive).committed data record bit =
        committedCell s data cycle column := by
  show pointer.placedWord data record bit = 0 ∨
    ∃ cycle column, pointer.placedWord data record bit = committedCell s data cycle column
  rcases hCell : pointer.family.cell pointer.aux pointer.rects 0 bit record with _ | c
  · left
    simp [CommittedPointer.placedWord, hCell]
  · right
    obtain ⟨cycle, column, h⟩ := hRead data c
    refine ⟨cycle, column, ?_⟩
    rw [← h]
    simp [CommittedPointer.placedWord, hCell]

end BinaryView

namespace TraceSources

variable {admitted : Verifier.Admitted} {O : OracleBundle} (sources : TraceSources admitted O)

/-- **For a view on its placement, the claim on the cube gives Rust's high increment as bits.**
No premise on the committed words is left: the placed words are committed bits.

Why each premise is there: `hCube` and `hEncodes` are as in `highBoolean_of_certifiedOnCube`,
for the view on the placement. `hLive` is the premise of `BinaryView.onPlacement`.
`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme` -/
theorem highBoolean_of_onPlacement {base : BinaryView O} {pointer : CommittedPointer O base.logT}
    {hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity}
    {digits : DigitPointer O (base.onPlacement pointer hLive).logT}
    (hLogT : (base.onPlacement pointer hLive).logT = admitted.logT) (data : O.Data)
    (hCube : (base.onPlacement pointer hLive).HighCertifiedOnCube digits data
      (fun i j => sources.high data i (Fin.cast (by rw [hLogT]) j)))
    {cycle : ℕ → ℕ}
    (hEncodes : digits.Encodes data (base.onPlacement pointer hLive).logRecords cycle) :
    sources.HighBoolean data :=
  sources.highBoolean_of_certifiedOnCube hLogT data hCube hEncodes
    fun record _ bit => pointer.placedWord_isBit data record bit

end TraceSources

end BinaryJoltQed.Piop.Binary
