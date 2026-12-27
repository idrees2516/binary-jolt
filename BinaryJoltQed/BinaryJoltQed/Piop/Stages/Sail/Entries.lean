import BinaryJoltQed.Piop.Stages.Rv64i.SailCert
import BinaryJoltQed.Protocol.Constraints.Encoding
import BinaryJoltQed.Protocol.Constraints.Equations
import BinaryJoltQed.Protocol.Constraints.Lemmas
import BinaryJoltQed.Protocol.Routes.Correct.Invalid
import BinaryJoltQed.Run.Sound.Transfer
import BinaryJoltQed.Run.Statements.Common

/-!
# From the input claims of the plain RV64I PIOP to the ideal constraint entries

`rv64iPre_idealTrace` turns the input claims `Rv64iPre` of the plain RV64I PIOP into the ideal
trace: one-hot chunks, the lane relation at every cycle, the final RAM outputs and the entry PC.
The whole-run lemmas that lift a committed table to a machine run take more: the ideal
constraint entries of every batch, `Protocol.ConstraintEquations`. This file proves them from
`Rv64iPre`. `rv64iPre_admissibleSailRun` (`Piop/Stages/Sail/CoreLift.lean`) passes these entries
to the extractor of the whole-run lemmas.

The entries of `router.cycles` (`Protocol.RouterCyclesEntries`) are the new part. On a table with
one-hot chunks the bytecode chunks select one public row at each cycle. The lane relation makes
that row valid, and admission makes a valid row the row of a source instruction
(`Admitted.sourceRows`). From that row the register indicators are one-hot at its `rs1`, `rs2`
and `rd`, so every read word is the value of the named register. Register zero stays zero: at
each cycle either the row does not write `x0`, or it is a store (whose write gate is closed), or
its lane relation forces the write word to zero. One-hot RAM chunks select one RAM word, which
gives the RAM access entry.

The claimed row at the terminal point `r₆` of `reduce.cycles` is the true evaluation of every
committed column (`Run.columnRow`), so the column claims hold by definition. The other entries
are fields of the ideal trace, of `Rv64iPre`, or hold for every table (`initialMemory_holds`,
`pcSuccessor_holds`). A committed bit read as `0` or `1` gives the commitment premise.

## Main statements

* `rv64iPre_registerReads`: the register indicators are one-hot and the read words are the
  register history.
* `rv64iPre_registerZero`: register zero holds zero at every cycle.
* `rv64iPre_routerCyclesEntries`: the entries of `router.cycles` at every terminal point.
* `rv64iPre_constraintEquations`: the ideal constraint entries of every batch.

## References

* `sections/04_piop.tex` of the paper: the decoding lemma (`lem:piop-replay`).
* `crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleVariantSymbolic`: the
  router cycle claims whose ideal entries this file proves.
-/

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Bytecode (BytecodeRow Configuration)
open BinaryJoltQed.Run.Sound

variable {admitted : Admitted} {O : OracleBundle} {bitsOf : O.Data → BitTable admitted}
  {d : O.Data}

section Table

variable {bits : BitTable admitted}

/-- At every cycle of a table with one-hot chunks and the lane relation, the bytecode chunks
select one public row `k`, the row of a source instruction. Fetching any function of the public
rows at cycle `j` returns its value at row `k`, the public row stores the cycle's lane row, and
the lane row is the instruction's row (`Rv64i.rowOf`). Rust's lowering rejects every other row
(`crates/binary-jolt-arith/src/bytecode/row.rs::BytecodeRow::from_source`). -/
private theorem selectedSourceRow (R : Type) [CommRing R] [CharP R 2]
    (hot : ChunksOneHot admitted.widths (fieldTable bits))
    (rows : LaneRowsHold admitted.widths (fieldTable bits) admitted.pub
      admitted.lowestAddress.toBitVec) (j : Fin (2 ^ admitted.logT)) :
    ∃ (k : Fin (2 ^ admitted.logKBytecode)) (instr : Rv64i.Instr),
      (∀ f : Fin (2 ^ admitted.logKBytecode) → R,
        Tables.fetch admitted.widths (fun t y => Tables.ofBool (bits t y)) f j = f k) ∧
      StoresRow admitted.pub k (laneRow bits admitted.widths admitted.pub j) ∧
      laneRow bits admitted.widths admitted.pub j =
        Rv64i.rowOf admitted.lowestAddress.toBitVec (admitted.pub.pc k) instr := by
  obtain ⟨b, hb, holds⟩ := rows
  obtain rfl := boolBits_eq_of_embed (R := F128) (b₁ := bits) hb
  have bcHot : ∀ c ∈ Layout.bytecodeChunks admitted.widths, Tables.OneHot (bits j) c.1 c.2 :=
    fun c hc => constraintChunks_oneHot hot j c (by simp [Layout.constraintChunks, hc])
  obtain ⟨bound, fetch⟩ :=
    bytecodeRowSelected_bytecodeIndex (R := R) admitted.widths bits j bcHot
  let k : Fin (2 ^ admitted.logKBytecode) := ⟨_, bound⟩
  have valid : admitted.pub.valid k = true := by
    cases h : admitted.pub.valid k with
    | true => rfl
    | false => exact False.elim (Routes.not_laneHolds_invalid admitted.widths bits
        admitted.pub admitted.encoded j bcHot (k := k) rfl h (holds j))
  obtain ⟨instr, -, -, stored⟩ := admitted.sourceRows k valid
  have row := laneRow_rowOf bits admitted.widths admitted.pub admitted.lowestAddress.toBitVec
    j bcHot bound instr stored
  exact ⟨k, instr, fetch, row.symm ▸ stored, row⟩

/-- One-hot chunks and the lane relation give the register reads: the selected source row names
`rs1`, `rs2` and `rd`, and the register indicators are one-hot at those indices. -/
private theorem registerReads_of_rows (hot : ChunksOneHot admitted.widths (fieldTable bits))
    (rows : LaneRowsHold admitted.widths (fieldTable bits) admitted.pub
      admitted.lowestAddress.toBitVec) :
    RegisterReads admitted.widths (fieldTable bits) admitted.pub := by
  rw [registerReads_iff_oneHot]
  intro j
  obtain ⟨k, _, fetch, stored, -⟩ := selectedSourceRow F128 hot rows j
  change ∀ f : Fin (2 ^ admitted.logKBytecode) → F128,
    Tables.fetch admitted.widths (fieldTable bits) f j = f k at fetch
  refine ⟨⟨_, stored.rs1_lt⟩, ⟨_, stored.rs2_lt⟩, ⟨_, stored.rd_lt⟩,
    fun u => ?_, fun u => ?_, fun u => ?_⟩
  · simp [Tables.rs1Ra, fetch, stored.rs1, Tables.ofBool, Fin.ext_iff]
  · simp [Tables.rs2Ra, fetch, stored.rs2, Tables.ofBool, Fin.ext_iff]
  · simp [Tables.rdWa, fetch, stored.rd, Tables.ofBool, Fin.ext_iff]

/-- A source row that targets `x0` and is not a store writes zero on each of its three output
routes (`rdExpected`): the RV64I line of its variant with `rd = x0` has no register output, no
shift output and no load output. -/
private theorem rdExpected_zero_of_x0 {lowestAddress pc : Rv64i.Word} {instr : Rv64i.Instr}
    {row : BytecodeRow} (source : row = Rv64i.rowOf lowestAddress pc instr)
    (dest : row.rd.toNat = 0) (nonstore : row.variant.any isStore = false)
    (dense : ∀ v, row.variant = some v → v ∈ Configuration.rv64i.variants)
    (s : Bytecode.Sources) : (row.outputs .rv64i s).rdExpected = 0 := by
  obtain ⟨imm, v, rs1, rs2, rd, hrow⟩ := rowOf_eq_sourceRow lowestAddress pc instr
  rw [hrow] at source
  subst row
  have hrd : rd = 0 := by
    change (rd.setWidth 8).toNat = 0 at dest
    rw [BitVec.toNat_setWidth] at dest
    apply BitVec.eq_of_toNat_eq
    have := rd.isLt
    change rd.toNat = 0
    omega
  subst rd
  have mem := dense (Rv64i.withRdX0 v) rfl
  change isStore (Rv64i.withRdX0 v) = false at nonstore
  have lines : ∀ u ∈ Configuration.rv64i.variants, Rv64i.withRdX0 u = u → isStore u = false →
      (u.lineFor .rv64i).rdExpected = [] ∧ (u.lineFor .rv64i).shift = none ∧
        (u.lineFor .rv64i).access.bind (·.kind) = none := by decide
  have fixed : Rv64i.withRdX0 (Rv64i.withRdX0 v) = Rv64i.withRdX0 v := by cases v <;> rfl
  obtain ⟨output, shift, access⟩ := lines _ mem fixed nonstore
  simp only [Rv64i.sourceRow, ↓reduceIte, BytecodeRow.outputs, Bytecode.shiftOutput,
    Bytecode.loadOutput, output, shift, access]
  simp [Bytecode.Form.eval]

/-- Every bit of a lane word that is zero is zero in the bit field. -/
private theorem bit_zero_of_wordOf_eq_zero {f : Fin 64 → ZMod 2} (h : wordOf f = 0)
    (i : Fin 64) : f i = 0 := by
  have bit := getLsbD_wordOf f i
  simp [h] at bit
  generalize f i = b at bit ⊢
  revert b
  decide

/-- One cycle of register zero: if bit `i` of `x0` is zero before cycle `j`, it is zero after.
Either the selected row does not write `x0`, or it is a store and its write gate is closed, or
the lane relation makes its write word zero. -/
private theorem regZero_succ (hot : ChunksOneHot admitted.widths (fieldTable bits))
    (rows : LaneRowsHold admitted.widths (fieldTable bits) admitted.pub
      admitted.lowestAddress.toBitVec) (i : Fin 64) (j : Fin (2 ^ admitted.logT))
    (before : Tables.regVal admitted.widths (boolTable bits) admitted.pub 0 i j = 0) :
    regAt admitted.widths (boolTable bits) admitted.pub 0 i (j.val + 1) = 0 := by
  obtain ⟨k, instr, fetch, stored, source⟩ := selectedSourceRow (ZMod 2) hot rows j
  change ∀ f : Fin (2 ^ admitted.logKBytecode) → ZMod 2,
    Tables.fetch admitted.widths (boolTable bits) f j = f k at fetch
  let row := laneRow bits admitted.widths admitted.pub j
  have rdWa (u : Fin 32) : Tables.rdWa admitted.widths (boolTable bits) admitted.pub u j =
      if u.val = row.rd.toNat then 1 else 0 := by
    simp [Tables.rdWa, fetch, stored.rd, Tables.ofBool, row]
  rw [regAt_succ _ _ _ _ _ _ j.isLt, ← regVal_eq_regAt _ _ _ _ _ j]
  by_cases dest : row.rd.toNat = 0
  · have selects (u : Fin 32) : Tables.rdWa admitted.widths (boolTable bits) admitted.pub u j =
        if u = 0 then 1 else 0 := by
      simp only [rdWa, dest, Fin.ext_iff, Fin.val_zero]
    rw [selects, ite_eq_left rfl, one_mul]
    cases store : row.variant.any isStore with
    | true =>
      have gate : Tables.store admitted.widths (boolTable bits) admitted.pub j = 1 := by
        rw [Tables.store, fetch, stored.store]
        change Tables.ofBool (row.variant.any isStore) = (1 : ZMod 2)
        rw [store]
        rfl
      rw [gate, CharTwo.add_self_eq_zero, zero_mul, add_zero, before]
    | false =>
      have cycle := (laneRowsHold_iff_cycleRelation (R := F128) bits admitted.widths
        admitted.pub admitted.lowestAddress.toBitVec).mp rows j
      have decoded := (Rv64i.laneWords_relation _ _ _ _
        (laneParts_pos_lt bits admitted.widths j)).mp cycle
      obtain ⟨_, v, _, hv, _⟩ := stored.variant
      unfold Rv64i.DecodedRelation Rv64i.Configured.DecodedRelation at decoded
      rw [hv] at decoded
      have write := decoded.2.1.trans (rdExpected_zero_of_x0 source dest store
        (laneRow_variant_mem bits admitted.widths admitted.pub j) _)
      have pre : Tables.rdPre admitted.widths (boolTable bits) admitted.pub i j =
          Tables.regVal admitted.widths (boolTable bits) admitted.pub 0 i j := by
        simp [Tables.rdPre, selects]
      rw [← pre]
      exact bit_zero_of_wordOf_eq_zero write i
  · simp [rdWa, Ne.symm dest, before]

/-- One-hot chunks and the lane relation keep register zero at zero, by induction on the cycle
from the zero initial registers. -/
private theorem registerZero_of_rows (hot : ChunksOneHot admitted.widths (fieldTable bits))
    (rows : LaneRowsHold admitted.widths (fieldTable bits) admitted.pub
      admitted.lowestAddress.toBitVec) (i : Fin 64) (j : Fin (2 ^ admitted.logT)) :
    Tables.regVal admitted.widths (fieldTable bits) admitted.pub 0 i j = 0 := by
  have history (n : ℕ) (hn : n < 2 ^ admitted.logT) :
      regAt admitted.widths (boolTable bits) admitted.pub 0 i n = 0 := by
    induction n with
    | zero => exact regAt_zero _ _ _ _ _
    | succ n ih =>
      have lt := Nat.lt_of_succ_lt hn
      apply regZero_succ hot rows i ⟨n, lt⟩
      rw [regVal_eq_regAt]
      exact ih lt
  have embed : fieldTable bits = Tables.mapTable Tables.bitHom (boolTable bits) :=
    Tables.embed_eq_mapTable bits
  rw [embed, Tables.regVal_map, regVal_eq_regAt,
    history j.val j.isLt, map_zero]

/-- One selected RAM word per cycle gives the RAM access entry: the read word is that word's
value, and the history changes only at that word. -/
private theorem ramAccess_of_selected
    (selected : RamWordSelected admitted.widths (fieldTable bits)) :
    RamAccess admitted.widths (fieldTable bits) admitted.pub := by
  intro j
  obtain ⟨k, hk⟩ := selected j
  refine ⟨k, hk, fun i => ⟨?_, ?_⟩⟩
  · simp [Tables.ramRead, hk]
  · intro h k'
    rw [ramVal_eq_ramAt, ramVal_eq_ramAt, ramAt_succ (h := j.isLt), hk]
    split <;> simp

/-- One-hot RAM chunks select one RAM word at every cycle. -/
private theorem ramWordSelected_of_oneHot (hot : ChunksOneHot admitted.widths (fieldTable bits)) :
    RamWordSelected admitted.widths (fieldTable bits) := by
  intro j
  obtain ⟨_, selected⟩ := ramWordSelected_ramIndex (R := F128) admitted.widths bits j
    (fun c hc => constraintChunks_oneHot hot j c (by simp [Layout.constraintChunks, hc]))
  exact ⟨_, selected⟩

/-- A committed bit read in the field is `0` or `1`. -/
private theorem bitsBoolean_fieldTable : BitsBoolean (fieldTable bits) := by
  intro j c
  unfold fieldTable Tables.ofBool
  cases bits j c <;> simp

end Table

/-- **The input claims give the register reads.** On a bit table that satisfies `Rv64iPre`, at
every cycle the register indicators are one-hot at the `rs1`, `rs2` and `rd` of the source
instruction that the bytecode chunks select, and the read words are the values of those
registers in the register history.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
theorem rv64iPre_registerReads (pre : Rv64iPre admitted bitsOf d) :
    RegisterReads admitted.widths (fieldTable (bitsOf d)) admitted.pub :=
  have trace := rv64iPre_idealTrace pre
  registerReads_of_rows trace.oneHot trace.rows

/-- **The input claims keep register zero at zero.** On a bit table that satisfies `Rv64iPre`,
every bit of register `x0` is zero at every cycle of the register history: a cycle whose source
row targets `x0` is a store with a closed write gate, or its lane relation forces a zero write. -/
theorem rv64iPre_registerZero (pre : Rv64iPre admitted bitsOf d) (i : Fin 64)
    (j : Fin (2 ^ admitted.logT)) :
    Tables.regVal admitted.widths (fieldTable (bitsOf d)) admitted.pub 0 i j = 0 :=
  have trace := rv64iPre_idealTrace pre
  registerZero_of_rows trace.oneHot trace.rows i j

/-- **The input claims give the entries of `router.cycles`.** On a bit table that satisfies
`Rv64iPre`, at every terminal point `r₆` of `reduce.cycles` with the true column evaluations as
the claimed row: the position and bytecode chunks select one position and one public row, the
register reads and writes follow the register history with `x0` fixed at zero, one RAM word is
read and updated per cycle, the shifted PC is the next PC, and the column claims hold.
`crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleVariantSymbolic` -/
theorem rv64iPre_routerCyclesEntries (pre : Rv64iPre admitted bitsOf d)
    (r₆ : Fin admitted.logT → F128) :
    RouterCyclesEntries admitted.widths (fieldTable (bitsOf d)) admitted.pub r₆
      (Run.columnRow (fieldTable (bitsOf d)) r₆) := by
  have trace := rv64iPre_idealTrace pre
  have reads := rv64iPre_registerReads pre
  refine
    { position := positionSelected_of_oneHot (bitsOf d) ?_
      bytecodeRow := ?_
      registerReads := reads
      registerWrite := ?_
      ramAccess := ramAccess_of_selected (ramWordSelected_of_oneHot trace.oneHot)
      pcSuccessor := pcSuccessor_holds _ _ _
      columnClaims := fun _ => rfl }
  · intro j c
    exact constraintChunks_oneHot trace.oneHot j (Layout.posChunkStart c, 3)
      (by fin_cases c <;> simp [Layout.constraintChunks])
  · intro j
    obtain ⟨k, _, fetch, -⟩ := selectedSourceRow F128 trace.oneHot trace.rows j
    exact ⟨k, fetch⟩
  · intro j
    refine ⟨fun i => rv64iPre_registerZero pre i j, fun h i => ?_⟩
    obtain ⟨_, _, rd, -, -, selects, values⟩ := reads j
    rw [(values i).2.2]
    simp only [selects, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Tables.regVal_succ _ _ _ rd i j h, selects, ite_eq_left rfl, one_mul]

/-- **The input claims give the ideal constraint entries.** On a bit table that satisfies
`Rv64iPre`, the field table satisfies the ideal entries of every batch
(`Protocol.ConstraintEquations`) at every terminal point `r₆`, with the true column evaluations
as the claimed row. The lane relation, one-hot chunks, outputs and entry PC come from the ideal
trace, the routing from `rv64iPre_routedWitnessMatches`, the final halt row from `Rv64iPre`, the
initial memory and the PC successor hold for every table, and a committed bit is `0` or `1`.
`ProtectedStoresKeep`, the fourth input claim, is not an entry:
`runKeeps_of_protectedStoresKeep` (`Piop/Stages/Sail/CoreLift.lean`) uses it directly. -/
theorem rv64iPre_constraintEquations (pre : Rv64iPre admitted bitsOf d)
    (r₆ : Fin admitted.logT → F128) :
    ConstraintEquations admitted.widths (fieldTable (bitsOf d)) admitted.pub
      admitted.lowestAddress.toBitVec admitted.statement.panic r₆
      (Run.columnRow (fieldTable (bitsOf d)) r₆) :=
  have trace := rv64iPre_idealTrace pre
  { spartanOuter := ⟨trace.rows⟩
    routerSlots := ⟨rv64iPre_routedWitnessMatches pre⟩
    routerCycles := rv64iPre_routerCyclesEntries pre r₆
    memoryRead := ⟨trace.outputs⟩
    memoryValue := ⟨initialMemory_holds _ _ _⟩
    memoryBytecode := ⟨trace.entry, pre.2.2.2.2.2⟩
    reduceCycles := ⟨trace.oneHot, ramWordSelected_of_oneHot trace.oneHot⟩
    commitment := bitsBoolean_fieldTable }

end BinaryJoltQed.Piop.Stages
