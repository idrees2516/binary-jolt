import BinaryJoltQed.Machine.Run.Proofs.History
import BinaryJoltQed.Constraints.Run.Proofs.Statements
import BinaryJoltQed.Constraints.Run.Proofs.Scan
import BinaryJoltQed.Constraints.Run.Proofs.Registers
import BinaryJoltQed.Cycle.M

/-!
# Register `x0` stays zero under the Zicclsm lines

The register history starts at zero, and a cycle changes register `x0` only through a write
whose destination is `x0`. If every cycle fetches a row that stores the lowered row of a source
instruction, and the lane relation holds at every cycle, each such write is discarded: a store
row closes the write gate, and on any other row the decoded destination equation forces the
write word to zero. So register `x0` holds zero at every cycle, in the $\mathbb{F}_2$ scan and in
every field of characteristic two.

## Main statements

* `rdWriteValue_eq_zero_of_lowered`: on a non-store row with destination `x0`, the lane relation
  forces the write word to zero.
* `regAt_zero_of_lowered`: the $\mathbb{F}_2$ history of register `x0` is zero.
* `regVal_zero_of_lowered`: the history of register `x0` in the 0/1 embedding is zero.

## References

* `crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression`: the
  register read check whose values this history models.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Protocol
open Rv64i (Instr Word StraddleRecord rowOf)
open Bytecode (Configuration BytecodeRow BaseWords SourceParts stores)
open Tables (logKRam logKBytecode PublicRows ofBool)
open BinaryJoltQed.Run.Sound (regAt regAt_succ regAt_zero regVal_eq_regAt)
open private discard_result from BinaryJoltQed.Constraints.Run.Proofs.Registers
open private lower_of_base_instruction cycleRelation_m_iff from BinaryJoltQed.Cycle.M

/-- **A write to `x0` on a non-store row is discarded**: when `row` lowers a source instruction
under the Zicclsm lines and the lane relation holds on the row's lane words, a destination of
`x0` forces the write word to zero. An M row and a base row carry this in their decoded
destination equation; a load's decoded equation writes zero to `x0`. -/
theorem rdWriteValue_eq_zero_of_lowered {cfg : Configuration} (lines : cfg.ZicclsmLines)
    {low pc : Word} {i : Instr} {row : BytecodeRow} {base : BaseWords} {parts : SourceParts}
    (lower : Rv64i.Configured.lower cfg low pc i = some row)
    (pos : parts.pos.toNat < 64)
    (lane : Lane.CycleRelation (Rv64i.Configured.laneWords cfg low row base parts))
    (dest : row.rd.setWidth 5 = 0) (notStore : stores row = false) :
    base.rdWriteValue = 0 := by
  cases access : i.isAccess with
  | false =>
    cases mul : i.inM with
    | true =>
      unfold Rv64i.Configured.lower at lower
      split at lower
      · contradiction
      cases i <;> try contradiction
      all_goals
        cases lower
        simp only [rowOf, Rv64i.sourceRow_rd] at dest
        exact ((cycleRelation_m_iff _ _ _ _ _ _ _ _ _ _ pos).mp lane).2 dest
    | false =>
      have width := Rv64i.Configured.access_width_eq_none_of_lower_of_no_access lower access
      rw [Rv64i.Configured.lane_words_of_no_access lines.2 width] at lane
      rw [(lower_of_base_instruction _ _ _ _ mul).1] at lower
      cases lower
      have decoded := (Rv64i.laneWords_relation _ _ _ _ pos).mp lane
      unfold Rv64i.DecodedRelation Rv64i.Configured.DecodedRelation at decoded
      split at decoded
      · contradiction
      · exact decoded.2.1.trans (discard_result _ _ _ access dest _)
  | true =>
    have mul : i.inM = false := by cases i <;> first | rfl | contradiction
    rw [(lower_of_base_instruction _ _ _ _ mul).1] at lower
    cases lower
    have decoded := (Rv64i.Configured.laneWords_relation _ _ _ _ _ pos).mp lane
    cases i with
    | load op rd a imm =>
      rw [Rv64i.rowOf_load_rd] at dest
      rw [((Rv64i.Configured.load_decoded_zicclsm lines _ _ _ _ _ _ _ _).mp decoded).2.1,
        ite_eq_left dest]
    | store => simp at notStore
    | _ => contradiction

variable {T : ℕ} {w : Layout.ChunkWidths} {pub : PublicRows (logKRam w) (logKBytecode w)}
  {cfg : Configuration} {low : Word} {rs : List StraddleRecord} {B : Fin T → Fin 256 → Bool}

/-- **The $\mathbb{F}_2$ history of `x0` is zero**: with one-hot chunks, a fetched row at every
cycle that stores the lowered row of a source instruction, and the lane relation at every cycle,
every bit of register `x0` is zero after each of the first `T` cycles. The scan starts at zero,
and each write to `x0` is gated off by a store row or discarded
(`rdWriteValue_eq_zero_of_lowered`). -/
theorem regAt_zero_of_lowered (lines : cfg.ZicclsmLines) (hot : Machine.Run.Hot w B)
    (selected : ∀ j, ∃ k i row, Layout.bytecodeIndex w (B j) = k.val ∧
      Rv64i.Configured.lower cfg low (pub.pc k) i = some row ∧ StoresRow cfg pub k row)
    (lanes : ∀ j, Lane.Holds (laneWitness rs B w pub cfg low j))
    (b : Fin 64) (n : ℕ) (hn : n ≤ T) :
    regAt w (boolTable B) pub 0 b n = 0 := by
  induction n with
  | zero => exact regAt_zero ..
  | succ n ih =>
    have lt : n < T := hn
    let j : Fin T := ⟨n, lt⟩
    obtain ⟨k, i, row, addr, lower, stored⟩ := selected j
    obtain ⟨_, read⟩ := bytecodeRowSelected_bytecodeIndex (R := ZMod 2) w B j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    have fetch (f : Fin (2 ^ logKBytecode w) → ZMod 2) :
        Tables.fetch w (boolTable B) f j = f k := (read f).trans (congrArg f (Fin.ext addr))
    have rd (u : Fin 32) : Tables.rdWa w (boolTable B) pub u j =
        if u.val = row.rd.toNat then 1 else 0 := by
      rw [Tables.rdWa, fetch, stored.rd]
      simp [ofBool]
    rw [regAt_succ _ _ _ _ _ _ lt, rd]
    by_cases dest : (0 : Fin 32).val = row.rd.toNat
    · rw [ite_eq_left dest, one_mul]
      cases store : stores row with
      | true =>
        have gate : Tables.store w (boolTable B) pub j = 1 := by
          rw [Tables.store, fetch, stored.store, store_digit, store]
          rfl
        rw [gate, CharTwo.add_self_eq_zero, zero_mul, add_zero, ih lt.le]
      | false =>
        have lane := (Lane.holds_witness_iff _).mp (lanes j)
        rw [laneRow_of_storesRow _ _ _ _ _ _ _ _ _ lower stored fetch] at lane
        have value := rdWriteValue_eq_zero_of_lowered lines lower (laneParts_pos_lt B w j) lane
          ((BinaryJoltQed.Run.regOf_eq stored.rd_lt 0).mp dest).symm store
        have bits := congrArg (fun x : Word => x.getLsbD b) value
        change (wordOf (fun t => Tables.rdPre w (boolTable B) pub t j +
          (1 + Tables.store w (boolTable B) pub j) * Tables.incTable (boolTable B) t j)).getLsbD b =
            (0 : Word).getLsbD b at bits
        have pre : Tables.rdPre w (boolTable B) pub b j = regAt w (boolTable B) pub 0 b n := by
          simp only [Tables.rdPre, rd, ← dest, ← Fin.ext_iff]
          simp [regVal_eq_regAt, j]
        rw [BinaryJoltQed.Run.Sound.getLsbD_wordOf, pre] at bits
        exact (by decide : ∀ x : ZMod 2, decide (x = 1) = false → x = 0) _
          (bits.trans (by simp [BitVec.getLsbD]))
    · rw [ite_eq_right dest, zero_mul, zero_mul, add_zero, ih lt.le]

/-- **The history of `x0` is zero in the 0/1 embedding**: under the premises of
`regAt_zero_of_lowered`, every bit of register `x0` in the register history over a field of
characteristic two is zero at every cycle. -/
theorem regVal_zero_of_lowered {F : Type} [Field F] [CharP F 2] (lines : cfg.ZicclsmLines)
    (hot : Machine.Run.Hot w B)
    (selected : ∀ j, ∃ k i row, Layout.bytecodeIndex w (B j) = k.val ∧
      Rv64i.Configured.lower cfg low (pub.pc k) i = some row ∧ StoresRow cfg pub k row)
    (lanes : ∀ j, Lane.Holds (laneWitness rs B w pub cfg low j)) (b : Fin 64) (j : Fin T) :
    Tables.regVal w (fun t c => (ofBool (B t c) : F)) pub 0 b j = 0 := by
  rw [Tables.embed_eq_mapTable, Tables.regVal_map, regVal_eq_regAt,
    regAt_zero_of_lowered lines hot selected lanes b j.val j.isLt.le, map_zero]

end BinaryJoltQed.Constraints.Run
