import BinaryJoltQed.Constraints.Run.Defs.Premises
import BinaryJoltQed.Constraints.Run.Defs.Tables.Epoch1
import BinaryJoltQed.Constraints.Run.Proofs.Scan
import BinaryJoltQed.Constraints.Run.Proofs.Statements
import BinaryJoltQed.Machine.Run.Proofs.History
import BinaryJoltQed.Run.Sound.Step
import BinaryJoltQed.Run.Sound.Words

/-!
# The fetch and the PC of an extracted cycle

The first two facts of the replay of an epoch-1 proof, stated over the committed bit table
without the crossing checks.

* **Fetch.** On one-hot chunks the lane relation of each cycle rules out an invalid fetched row,
  since an invalid row has no variant. So each cycle fetches a valid public row, which the
  program lists as the lowering of an instruction at the cycle's PC, and the row's store bit is
  the store gate of that instruction (`replayFetch`).
* **PC.** The extracted state of cycle `n` has the PC that the bytecode chunks of cycle `n`
  select: the entry PC at cycle 0, and the committed next PC of the previous cycle afterwards
  (`replayPc`).

## Main statements

* `replayFetch`: each cycle fetches a lowered instruction of the program at its PC.
* `replayPc`: the PC of the extracted state is the fetched PC.

## References

* `crates/binary-jolt-verifier/src/program.rs:193-206` (`PublicProgram::lower`): the public rows
  of a program are the lowering of its instructions.
-/

namespace BinaryJoltQed.Constraints.Run.Epoch1

open BinaryJoltQed.Bytecode (BytecodeRow Configuration stores)
open BinaryJoltQed.Protocol (boolTable)
open BinaryJoltQed.Protocol.Layout (ChunkWidths constraintChunks)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open BinaryJoltQed.Run.Sound (pcAt nextPc_eq wordOf_eq_of_bits)
open BinaryJoltQed.Rv64i hiding ofBool

variable {logT : ℕ} {B : Fin (2 ^ logT) → Fin 256 → Bool} {widths : ChunkWidths}
  {pub : PublicRows (logKRam widths) (logKBytecode widths)} {rows : List CrossingRow}
  {cfg : Configuration} {prog : Program} {low : Word}

/-- **Each cycle fetches a lowered instruction of the program at its PC.** With one-hot chunks and
the lane relation at every cycle, the bytecode chunks of cycle `j` select a valid row `k` that
stores the lowering of an instruction at `pub.pc k`; the program lists an instruction at the
cycle's PC whose lowering is the cycle's lane row; and the store column of cycle `j` is the store
gate of that row. An invalid row has no variant, which the lane relation rejects.
`crates/binary-jolt-verifier/src/program.rs:193-206` (`PublicProgram::lower`) -/
theorem replayFetch (inst : ValidInstance cfg logT widths pub low prog)
    (hot : Machine.Run.Hot widths B)
    (lanes : ∀ j, Lane.Holds (laneWitness rows B widths pub cfg low j))
    (j : Fin (2 ^ logT)) :
    (∃ k i row, Protocol.Layout.bytecodeIndex widths (B j) = k.val ∧
      Configured.lower cfg low (pub.pc k) i = some row ∧ StoresRow cfg pub k row) ∧
    ∃ i, prog (pcAt widths B pub j.val) = some i ∧
      Configured.lower cfg low (pcAt widths B pub j.val) i =
        some (laneRow cfg B widths pub j) ∧
      Protocol.Tables.store widths (boolTable B) pub j =
        ofBool (stores (laneRow cfg B widths pub j)) := by
  obtain ⟨bound, read⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := ZMod 2) widths B j
    (fun c hc => hot j c (by simp [constraintChunks, hc]))
  let k : Fin (2 ^ logKBytecode widths) := ⟨_, bound⟩
  change ∀ f, Protocol.Tables.fetch widths (boolTable B) f j = f k at read
  have valid : pub.valid k = true := by
    by_contra ne
    have bad : pub.valid k = false := by simpa using ne
    have zero : (fun q => Protocol.Tables.variant widths (boolTable B) pub q j) = fun _ => 0 := by
      funext q
      simp only [Protocol.Tables.variant, read, (inst.encoded.invalid k bad).1]
      rfl
    have none : (laneRow cfg B widths pub j).variant = Option.none := by
      simp only [laneRow, zero, show Protocol.selected (fun _ : Fin (2 ^ 6) => (0 : ZMod 2)) =
        Option.none by decide]
      rfl
    have lane := (Lane.holds_witness_iff _).mp (lanes j)
    have rel := (Configured.laneWords_relation _ _ _ _ _
      (Protocol.laneParts_pos_lt B widths j)).mp lane
    unfold Configured.DecodedRelation at rel
    rw [none] at rel
    exact rel
  obtain ⟨i, bc, hf, lower, stored⟩ := inst.lists k valid
  refine ⟨⟨k, i, bc, rfl, lower, stored⟩, ?_⟩
  have pc : pcAt widths B pub j.val = pub.pc k := by
    simp only [pcAt, dite_eq_left j.isLt, Protocol.Tables.pc, read]
    exact Protocol.wordOf_wordBit _
  rw [pc, laneRow_of_storesRow cfg B widths pub _ k i bc j lower stored read]
  refine ⟨i, hf, lower, ?_⟩
  rw [Protocol.Tables.store, read, stored.store, store_digit]

/-- **The extracted PC is the fetched PC**: the extracted state of cycle `n` has the PC that the
bytecode chunks of cycle `n` select, from the entry PC and the committed next PC of each cycle. -/
theorem replayPc (cfg : Configuration) (rows : List CrossingRow)
    (entry : Protocol.EntryPc widths (boolTable B) pub) (n : ℕ) (bound : n ≤ 2 ^ logT) :
    (stateAt B widths pub rows cfg n).pc = pcAt widths B pub n := by
  cases n with
  | zero =>
    simp only [pcAt, dite_eq_left (Nat.two_pow_pos logT)]
    exact (wordOf_eq_of_bits entry).symm
  | succ n =>
    have lt : n < 2 ^ logT := bound
    rw [stateAt, dite_eq_left lt]
    simp only [cycleState, stepWithRecords, Run.postTotal,
      dite_eq_left (Protocol.laneParts_ramIndex_lt B widths ⟨n, lt⟩), post_pc]
    exact nextPc_eq widths B pub ⟨n, lt⟩

end BinaryJoltQed.Constraints.Run.Epoch1
