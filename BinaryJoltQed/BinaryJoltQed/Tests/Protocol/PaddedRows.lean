import BinaryJoltQed.Tests.Protocol.BytecodeFolds
import BinaryJoltQed.Piop.Composition.Full.Program.Statements

/-!
# A padding row with a nonzero immediate

The reading facts of a committed key (`ReadsCommittedRows`) see the rows only through the packed
sheet and the valid rows. The packed sheet is zero on an invalid row. So the reading facts fix no
field of a padding row. `RowsEncoded` asks every field of an invalid row to be zero.

This module shows the gap on one table. Table `B` of `BytecodeFolds` gets the immediate 5 on its
invalid row 7. The reading facts still hold (`ReadsCommittedRows.padImmediates`), and the packed
sheet does not change (`paddedB_packedSheet`). `RowsEncoded` rejects the table
(`not_rowsEncoded_paddedB`).

What it means for the committed relation: `ReadsCommittedRows` does not imply `RowsEncoded`.
A relation must therefore assume `RowsEncoded` of the rows it quantifies over, as
`IdentitiesOnAccept` does, or use the normalized rows of `ReadRowsLower.encoded`, which are zero
on every invalid row.

## Main statements

* `ReadsCommittedRows.padImmediates`: any immediates on the invalid rows keep the reading facts.
* `not_rowsEncoded_paddedB`: table `B` with a nonzero padding immediate is not encoded.
-/

namespace BinaryJoltQed.Tests.Protocol.PaddedRows

open BinaryJoltQed.Protocol (RowsEncoded)
open BinaryJoltQed.Protocol.Configured (packedSheet rowAccess rowPair)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Piop.Composition.Full.Program (ReadsCommittedRows LowersTo CommittedTable
  StaticShape)
open BinaryJoltQed.Tests.Protocol.Bytecode (tableB lowestAddressB)

variable {a b : ℕ}

/-- The rows `pub` with the immediate `fill k` on each invalid row `k`. -/
def padImmediates (pub : PublicRows a b) (fill : Fin (2 ^ b) → BitVec 64) : PublicRows a b :=
  { pub with imm := fun k => if pub.valid k then pub.imm k else fill k }

/-- Padding immediates keep the packed sheet: the sheet is zero on an invalid row. -/
theorem packedSheet_padImmediates (cfg : Configuration) (lowestAddress : BitVec 64)
    (pub : PublicRows a b) (fill : Fin (2 ^ b) → BitVec 64) (k : Fin (2 ^ b)) (y : Fin 256) :
    packedSheet cfg lowestAddress (padImmediates pub fill) k y =
      packedSheet cfg lowestAddress pub k y := by
  cases hv : pub.valid k
  · have hv' : (padImmediates pub fill).valid k = false := hv
    unfold packedSheet
    rw [hv', hv]
    rfl
  · have himm : (padImmediates pub fill).imm k = pub.imm k := by simp [padImmediates, hv]
    unfold packedSheet rowAccess rowPair
    rw [himm]
    rfl

/-- Padding immediates keep every stored row, since a stored row is valid. -/
theorem storesRow_padImmediates {cfg : Configuration} {pub : PublicRows a b}
    {fill : Fin (2 ^ b) → BitVec 64} {k : Fin (2 ^ b)} {row : BinaryJoltQed.Bytecode.BytecodeRow}
    (stores : BinaryJoltQed.Constraints.Run.StoresRow cfg pub k row) :
    BinaryJoltQed.Constraints.Run.StoresRow cfg (padImmediates pub fill) k row :=
  { stores with imm := by simp [padImmediates, stores.valid, stores.imm] }

/-- Padding immediates keep the lowering. -/
theorem lowersTo_padImmediates {I : InstructionSet} {cfg : Configuration}
    {lowestAddress : BitVec 64} {code : I.Program} {pub : PublicRows a b}
    {fill : Fin (2 ^ b) → BitVec 64} (lowers : LowersTo I cfg lowestAddress code pub) :
    LowersTo I cfg lowestAddress code (padImmediates pub fill) where
  lists k hv := by
    obtain ⟨i, row, hc, hl, hs⟩ := lowers.lists k hv
    exact ⟨i, row, hc, hl, storesRow_padImmediates hs⟩
  covers pc i hc := by
    obtain ⟨k, row, hpc, hl, hs⟩ := lowers.covers pc i hc
    exact ⟨k, row, hpc, hl, storesRow_padImmediates hs⟩

/-- **Any immediates on the invalid rows keep the reading facts.** So `ReadsCommittedRows`
leaves the immediate of a padding row free. -/
theorem ReadsCommittedRows.padImmediates {I : InstructionSet} {cfg : Configuration}
    {key : BinaryJoltQed.Spec.Full.Epoch1.ValidMetadata cfg} {table : CommittedTable (StaticShape.ofKey key)}
    {code : I.Program} {pub : PublicRows 0 key.logKBytecode}
    (fill : Fin (2 ^ key.logKBytecode) → BitVec 64) (reads : ReadsCommittedRows key table code pub) :
    ReadsCommittedRows key table code (PaddedRows.padImmediates pub fill) where
  base := reads.base
  range := ⟨reads.range.aligned, reads.range.fits⟩
  sheet k y := (reads.sheet k y).trans (packedSheet_padImmediates cfg _ pub fill k y).symm
  lowers := lowersTo_padImmediates reads.lowers
  text := ⟨reads.text.first, reads.text.last, reads.text.below⟩
  gridPc := reads.gridPc
  aligned := reads.aligned
  empty := reads.empty

/-- Table `B` with the immediate 5 on every invalid row, among them row 7. -/
def paddedB := padImmediates tableB fun _ => 5#64

/-- Row 7 of table `B` is a padding row. -/
theorem tableB_valid_seven : tableB.valid ⟨7, by decide⟩ = false := by decide

/-- The padded table has the packed sheet of table `B`, at every configuration. -/
theorem paddedB_packedSheet (cfg : Configuration) (k y) :
    packedSheet cfg lowestAddressB paddedB k y =
      packedSheet cfg lowestAddressB tableB k y :=
  packedSheet_padImmediates cfg _ tableB _ k y

/-- **Table `B` with a nonzero padding immediate is not encoded.** `RowsEncoded` asks the
immediate of the invalid row 7 to be zero. It is 5. -/
theorem not_rowsEncoded_paddedB : ¬ RowsEncoded lowestAddressB paddedB := by
  intro enc
  obtain ⟨-, -, -, -, -, -, -, -, -, imm, -⟩ := enc.invalid ⟨7, by decide⟩ tableB_valid_seven
  have five : paddedB.imm ⟨7, by decide⟩ = 5#64 := by
    simp [paddedB, padImmediates, tableB_valid_seven]
  exact absurd (five.symm.trans imm) (by decide)

end BinaryJoltQed.Tests.Protocol.PaddedRows
