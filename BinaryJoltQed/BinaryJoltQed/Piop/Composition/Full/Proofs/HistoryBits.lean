import BinaryJoltQed.Piop.Composition.Full.Defs.MemoryPorts

/-!
# The RAM history of a full run holds bits

`historyBoolean_of_bits` asks two facts: every value of the RAM table `Tables.ramVal` is a bit,
and every value of each port write table is a bit. This file proves both for the memory read
batch over a full run, at every committed datum.

Both follow from the committed cells being bits. The read batch reads its trace bits as Booleans
(`ReadBits`), and embeds each one as zero or one (`readFieldTable`). The epoch-1 tables of
`Piop/Binary/Proofs/TableBits.lean` state the same law for a field-valued table. Here it holds
by the type, so no such premise is needed. The RAM table is built from those bits and the public
rows by sums and products, and bits stay bits under both in `F128`. A port write table reads the
bits of a word.

## Main statements

* `ramVal_isBit`: every value of the RAM table is a bit.
* `committedHooks_writeTable_isBit`: every value of a write table of `committedHooks` is a bit.
* `committedHistoryBoolean`: the run's RAM history holds bits.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Memory.Read (ReadConfig ReadBits readFieldTable)
open Spec.Full.Epoch1 (Shape)
open Ledger.Full (KeccakShape)

/-- An embedded Boolean is a bit. -/
theorem isBit_ofBool (b : Bool) : IsBit (Protocol.Tables.ofBool b : F128) := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

section Table

variable {T : ℕ} (bits : Fin T → Fin 256 → Bool)

/-- Every column of an embedded Boolean table is a bit. -/
theorem column_isBit (j : Fin T) (y : ℕ) :
    IsBit (Protocol.Tables.column (readFieldTable bits) j y) := by
  unfold Protocol.Tables.column
  split
  · exact isBit_ofBool _
  · exact .inl rfl

/-- Every restored chunk entry of an embedded Boolean table is a bit. -/
theorem restoredEntry_isBit (col : ℕ → ℕ) (k v : ℕ) (j : Fin T) :
    IsBit (Protocol.Tables.restoredEntry (readFieldTable bits) col k v j) := by
  unfold Protocol.Tables.restoredEntry
  split
  · exact IsBit.add (Or.inr rfl) (IsBit.sum _ _ fun w _ => column_isBit bits j (col w))
  · exact column_isBit bits j (col v)

/-- Every product of restored chunk entries of an embedded Boolean table is a bit. -/
theorem chunkProduct_isBit :
    ∀ (chunks : List (ℕ × ℕ)) (k : ℕ) (j : Fin T),
      IsBit (Protocol.Tables.chunkProduct (readFieldTable bits) chunks k j)
  | [], _, _ => .inr rfl
  | (_, _) :: chunks, _, j =>
    (restoredEntry_isBit bits _ _ _ j).mul (chunkProduct_isBit chunks _ j)

/-- **Every value of the RAM table is a bit**, for any Boolean trace table and public rows.

Why no premise: the initial RAM is the bits of public words, and each later term is a product
of bits of the table and of the public store flags. -/
theorem ramVal_isBit (widths : Protocol.Layout.ChunkWidths)
    (pub : Protocol.Tables.PublicRows (Protocol.Tables.logKRam widths) (Protocol.Tables.logKBytecode widths)) k
    bit cycle :
    IsBit (Protocol.Tables.ramVal widths (readFieldTable bits) pub k bit cycle) := by
  unfold Protocol.Tables.ramVal
  refine (isBit_ofBool _).add (IsBit.sum _ _ fun l _ => ?_)
  refine (((?_ : IsBit _).mul (chunkProduct_isBit bits _ _ l)).mul ?_).mul
    (column_isBit bits l _)
  · split
    · exact .inr rfl
    · exact .inl rfl
  · unfold Protocol.Tables.store Protocol.Tables.fetch Protocol.Tables.bcRa
    exact IsBit.sum _ _ fun _ _ => (chunkProduct_isBit bits _ _ l).mul (isBit_ofBool _)

end Table

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : Keccak.Link.LocalLogsOf keccak s.records)
  (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : ReadConfig) (router : Binary.RouterPrefix)

/-- **Every value of a write table of the run is a bit**: it is a bit of a port write word. -/
theorem committedHooks_writeTable_isBit writer data k z j :
    IsBit ((committedHooks admitted hlogs mirrors config router).writeTable writer data k z j) := by
  rw [committedHooks_writeTable]
  unfold Memory.Read.Epoch1.writeBits Straddle.wordBits Straddle.boolF
  split
  · exact .inr rfl
  · exact .inl rfl

/-- **The run's RAM history holds bits**: at every committed datum, every value of the memory
read batch's history over the run's port writes is zero or one.

Why no premise: the read batch's trace bits are Booleans, and the port writes are bits of
words. -/
theorem committedHistoryBoolean (bits : ReadBits config) data :
    HistoryBoolean config (committedHooks admitted hlogs mirrors config router) bits data :=
  historyBoolean_of_bits config _ bits data
    (fun _ _ _ => ramVal_isBit bits _ _ _ _ _)
    (fun _ _ _ _ => committedHooks_writeTable_isBit admitted hlogs mirrors config router _ _ _ _ _)

end BinaryJoltQed.Piop.Composition.Full
