import BinaryJoltQed.Piop.Binary.Defs.WordClaim
import BinaryJoltQed.Spec.Full.Proofs.Placement.Epoch1

/-!
# The word read of a stored record table is Rust's word claim

The record reduction's word read is the extension of the logical word `RecordReduction.word`
at the record point. When that word is the placed word of the committed cells, the read over
the record cube equals the claim on the cells below the capacity, because the placed word is
zero past the capacity. So the tensor claims of `RecordReduction.ReadClaimsHold` are those that
Rust forms on the committed cells (`RecordReduction.StoredClaimsHold`).

## Main statements

* `Full.Epoch1.BinaryFamily.cell_eq_none_of_capacity_le`: a rank at or past the capacity has
  no cell.
* `CommittedPointer.placedWord_of_capacity_le`: the placed word is zero there.
* `CommittedPointer.wordRead_iff_wordClaimHolds`: the word read over the record cube is the word
  claim on the committed cells.
* `RecordReduction.readClaimsHold_iff_storedClaimsHold`: with the logical word placed and the
  write term on exactly the Xgf128 family, the tensor claims are Rust's.
-/

noncomputable section

namespace BinaryJoltQed.Full.Epoch1

/-- **A rank at or past the capacity has no cell**, in every group and column.

How to read it: the capacity ranges tile $[0, B)$, so no range holds a rank $i \ge B$. The cell
lookup finds no range and returns `none`.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` -/
theorem BinaryFamily.cell_eq_none_of_capacity_le (family : BinaryFamily) (aux : ℕ)
    (rects : List Rect) (group column : ℕ) {rank : ℕ} (h : family.capacity ≤ rank) :
    family.cell aux rects group column rank = none := by
  have miss : (capacityRanges family.capacity).findIdx?
      (fun range => range.1 ≤ rank && rank < range.1 + 2 ^ range.2) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro range mem
    have bound := (capacityRanges_cover family.capacity).1 range mem
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, Nat.not_le]
    omega
  unfold BinaryFamily.cell
  simp only [miss, Option.bind_eq_bind, Option.bind_none]
  cases (family.groupWidths aux)[group]? <;> rfl

end BinaryJoltQed.Full.Epoch1

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The placed word is zero at or past the capacity.** -/
theorem placedWord_of_capacity_le (data : O.Data) {record : ℕ}
    (h : pointer.family.capacity ≤ record) (bit : ℕ) :
    pointer.placedWord data record bit = 0 := by
  unfold placedWord
  rw [pointer.family.cell_eq_none_of_capacity_le pointer.aux pointer.rects 0 bit h]

/-- **The word read over the record cube is the word claim on the committed cells.** A reported
value is the extension of the placed word at $(r_{\mathrm{bit}}, \rho)$ exactly when the word
claim holds.

How to read it: the left side is the word conjunct of `RecordReduction.ReadClaimsHold` for the
placed word. The extension sums over the $2^n$ ranks of the record cube. The word claim sums
over the $B$ ranks below the capacity.

Why the premise: `hRounds` makes the cube the $2^{\lceil \log_2 B \rceil}$ ranks of the
capacity, which hold every rank below it. The placed word is zero on the others. -/
theorem wordRead_iff_wordClaimHolds (data : O.Data) (bitPoint : Fin wordBits → F128) {n : ℕ}
    (hRounds : n = Full.clog2 pointer.family.capacity) (point : Fin n → F128) (output : F128) :
    output = multilinearAt point (fun record : Fin (2 ^ n) =>
        RecordReduction.bitWeight (pointer.placedWord data) bitPoint record) ↔
      pointer.WordClaimHolds data bitPoint point output := by
  have le : pointer.family.capacity ≤ 2 ^ n := hRounds ▸ Full.le_two_pow_clog2 _
  have sum : multilinearAt point (fun record : Fin (2 ^ n) =>
        RecordReduction.bitWeight (pointer.placedWord data) bitPoint record) =
      ∑ record ∈ Finset.range pointer.family.capacity, cubeWeight point record *
        RecordReduction.bitWeight (pointer.placedWord data) bitPoint record := by
    refine (Fin.sum_univ_eq_sum_range (fun record => cubeWeight point record *
      RecordReduction.bitWeight (pointer.placedWord data) bitPoint record) (2 ^ n)).trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ le, Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
    intro record mem
    have past := (Finset.mem_Ico.mp mem).1
    simp [RecordReduction.bitWeight, pointer.placedWord_of_capacity_le data past]
  rw [sum, WordClaimHolds, eq_comm]

end CommittedPointer

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The tensor claims of a record reduction are Rust's tensor claims on the committed cells**,
when its word is the placed word and its write term is that of an Xgf128 family.

How to read it: `ReadClaimsHold` reads the logical word `R.word` and asks the write term when
`R.writes` holds. `StoredClaimsHold` reads the committed word cells and asks the write term for
an Xgf128 family. The pointer claims are the same on both sides.

Why the premises: `hWrites` says the reduction adds the write term exactly for an Xgf128
family, as Rust's `reads` does. `hWord` says the logical word is the committed word. No field
of `RecordReduction` ties them to the placement, so both stay premises. `hRounds` makes the
record cube the capacity's.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
theorem readClaimsHold_iff_storedClaimsHold (pointer : CommittedPointer O R.logT)
    (data : O.Data) (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.readCount → F128) (hWrites : R.writes = pointer.family.gf)
    (hWord : R.word data = pointer.placedWord data)
    (hRounds : R.logRecords = Full.clog2 pointer.family.capacity) :
    R.ReadClaimsHold pointer data bitPoint cyclePoint writePoint draws point values ↔
      R.StoredClaimsHold pointer data bitPoint cyclePoint writePoint draws point values := by
  unfold ReadClaimsHold StoredClaimsHold
  rw [hWrites, hWord, pointer.wordRead_iff_wordClaimHolds data bitPoint hRounds]

end RecordReduction

end BinaryJoltQed.Piop.Binary
