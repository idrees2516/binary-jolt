import BinaryJoltQed.Exec.Derived
import BinaryJoltQed.Piop.Stages.Cycles.Defs
import BinaryJoltQed.Verifier.Stages.Reduce.Chunks

/-!
# The table identities of `reduce.cycles`

The members of `reduce.cycles` read the trace through products of cycle tables, and their input
claims read it through the tables of `Protocol.Tables`. This file proves the identities between
the two readings, one cycle row at a time:

* the restored digit vector of a chunk, read at a cycle point, is the chunk read from the column
  values at that point, since the restored digit zero is affine in the stored digits
  (`mleAt_chunkValueAt`, `mleAt_flippedChunkValueAt`);
* the successor weight read at a point is `next` there (`mleAt_next`);
* the product of the chunk reads of the bytecode chunks at their digit points is `BcRa` read at
  `a_bc`, and likewise for the RAM chunks and `RamRa` at `a_ram` (`bytecode_chunks_prod`,
  `ram_chunks_prod`): an address is the concatenation of its chunk digits, and the digit point
  of a RAM chunk is its slice of `a_ram` (`digitPoint_ramChunk`);
* the column combination of the bits reduction on one row is the `δ`-combination of the
  column tables `VariantBits`, `Pos₀`, `Pos₁`, `ShouldBranch` and `Inc` on that row, with the
  digit-zero corrections of the position tables (`columnWeight_row`);
* the mirror identity of a chunk holds exactly when its batched one-hot mirror residual vanishes
  at the point of the identity, since in characteristic two the residual there is the left side
  minus the right side (`mirrorIdentity_iff_eval_residual`).

## Main statements

* `mleAt_next`, `mleAt_chunkValueAt`, `mleAt_flippedChunkValueAt`, `mleAt_columns`: reads at a
  cycle point.
* `toArray_eq_ofFn_pointOf`: a point vector is the array of its coordinates.
* `digitPoint_ramChunk`: the digit point of a RAM chunk is its slice of `a_ram`.
* `bytecode_chunks_prod`, `ram_chunks_prod`: the address tables as chunk products.
* `eqAt_zero`, `columnWeight_row`, `sum_eq_mul_mleAt_eq_tableAt`: the bits combination as the
  column tables.
* `mirrorIdentity_iff_eval_residual`: the mirror identity of a chunk holds exactly when its
  batched one-hot mirror residual vanishes at the point of the identity.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Exec hiding columnWeight bitsColumnWeight

variable {L : StageLayout} {O : OracleBundle}

/-! ## Reads at a cycle point -/

/-- **The successor weight read at `r` is `next(p, r)`.** -/
theorem mleAt_next {n : ℕ} (p r : Fin n → F128) :
    mleAt r (fun j => Protocol.next p (bits j)) = Protocol.next p r := by
  let f : Fin (2 ^ n) → Fin (2 ^ n) → F128 := fun a b => if b.val = a.val + 1 then 1 else 0
  have value (y : Fin n → F128) : Protocol.next p y = twoPartValue p y f := by
    rw [next_eq_MLE]
    have h := eval_MLE_twoPart f (Fin.append p y)
    simp only [Fin.append_left, Fin.append_right] at h
    exact h
  have row (j : Fin (2 ^ n)) : twoPartValue p (bits j) f = ∑ a, Protocol.eq p (bits a) * f a j := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [eq_bits, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp only [value, row]
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A restored digit entry read at `r` is the entry restored from the column values at `r`:
the stored digits are columns, and digit zero is one plus their sum. -/
private theorem mleAt_mirrorChunk (view : TableView L O) (data : O.Data)
    (r : Fin L.logT → F128) (c : Fin (Layout.constraintChunks L.widths).length)
    (v : Fin (2 ^ digitWidth L.widths c)) :
    mleAt r (fun j => Tables.mirrorChunk L.widths
      (fun _ : Fin 1 => sheetZero (view.traceRow data j)) c v 0) =
    Tables.mirrorChunk L.widths (fun _ : Fin 1 => sheetZero (columnValuesAt view r data))
      c v 0 := by
  let rows := fun j => sheetZero (view.traceRow data j)
  let row := fun _ : Fin 1 => sheetZero (columnValuesAt view r data)
  have hcol (y : ℕ) : mleAt r (fun j => Tables.column rows j y) = Tables.column row 0 y := by
    by_cases hy : y < 256
    · by_cases hwidth : y < view.traceColumns <;>
        simp [Tables.column, rows, row, sheetZero, hy, hwidth, columnValuesAt, mleAt]
    · simp [Tables.column, hy, mleAt]
  exact Verifier.Stages.Reduce.mleAt_restoredEntry rows r _ hcol
    (fun w => ((Layout.constraintChunks L.widths)[c]).1 + w - 1)
    (digitWidth L.widths c) v

/-- A chunk read at a digit point, through any reindexing of its digits, commutes with reading
the rows at `r`. -/
private theorem mleAt_chunk (view : TableView L O) (data : O.Data)
    (r : Fin L.logT → F128) (c : Fin (Layout.constraintChunks L.widths).length)
    (u : Fin (digitWidth L.widths c) → F128)
    (digit : Fin (2 ^ digitWidth L.widths c) → Fin (2 ^ digitWidth L.widths c)) :
    mleAt r (fun j => ∑ v, Protocol.eq u (bits v) * Tables.mirrorChunk L.widths
      (fun _ : Fin 1 => sheetZero (view.traceRow data j)) c (digit v) 0) =
    ∑ v, Protocol.eq u (bits v) * Tables.mirrorChunk L.widths
      (fun _ : Fin 1 => sheetZero (columnValuesAt view r data)) c (digit v) 0 := by
  simp only [mleAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mleAt_mirrorChunk view data r c (digit v), mleAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **The chunk read `Chunk_c(u, ·)` at the cycle point `r`** is the chunk read from the column
values `C = Trace(r, ·)`. -/
theorem mleAt_chunkValueAt (view : TableView L O) (data : O.Data)
    (r : Fin L.logT → F128) (c : Fin (Layout.constraintChunks L.widths).length)
    (u : Fin (digitWidth L.widths c) → F128) :
    mleAt r (fun j => chunkValueAt L.widths (sheetZero (view.traceRow data j)) c u) =
      chunkValueAt L.widths (sheetZero (columnValuesAt view r data)) c u :=
  mleAt_chunk view data r c u id

/-- **The flipped chunk read `Flip_c(u, ·)` at the cycle point `r`** is the flipped read from the
column values `C = Trace(r, ·)`. -/
theorem mleAt_flippedChunkValueAt (view : TableView L O) (data : O.Data)
    (r : Fin L.logT → F128) (c : Fin (Layout.constraintChunks L.widths).length)
    (u : Fin (digitWidth L.widths c) → F128) :
    mleAt r (fun j => flippedChunkValueAt L.widths (sheetZero (view.traceRow data j)) c u) =
      flippedChunkValueAt L.widths (sheetZero (columnValuesAt view r data)) c u :=
  mleAt_chunk view data r c u Fin.rev

/-- **A linear combination of the trace columns read at `r`** is the combination of the column
values at `r`. -/
theorem mleAt_columns (view : TableView L O) (data : O.Data)
    (r : Fin L.logT → F128) (a : Fin view.traceColumns → F128) :
    mleAt r (fun j => ∑ y, a y * view.traceRow data j y) =
      ∑ y, a y * columnValuesAt view r data y := by
  rw [mleAt_sum]
  exact Finset.sum_congr rfl fun y _ => mleAt_const_mul r (a y) _

/-! ## The address tables -/

section Addresses

variable {n T : ℕ}

/-- The point of a vector is the array of its entries. -/
theorem toArray_eq_ofFn_pointOf {m : ℕ} (v : Vector F128 m) : v.toArray = Array.ofFn (pointOf v) :=
  Array.ext (by simp) fun i _ _ => by simp [pointOf]

/-- One restored digit read at a list of address coordinates. -/
private def digitEval (B : Fin T → Fin 256 → F128) (j : Fin T)
    (p : ℕ × ℕ) (u : List F128) : F128 :=
  ∑ v : Fin (2 ^ p.2), Protocol.eq (fun h => u.getD h.val 0) (bits v) *
    Tables.restoredEntry B (fun a => p.1 + a - 1) p.2 v j

/-- The first digit takes the low bits and leaves the quotient to the other chunks. -/
private theorem digit_product (B : Fin T → Fin 256 → F128) (j : Fin T) (u : Fin n → F128)
    (cs : List (ℕ × ℕ)) (o : ℕ) :
    (List.zipWith (digitEval B j) cs (EvalContext.chunkPoints u (cs.map Prod.snd) o)).prod =
      ∑ k ∈ Finset.range (2 ^ (cs.map Prod.snd).sum),
        eqN (EvalContext.coord u) o (cs.map Prod.snd).sum k * Tables.chunkProduct B cs k j := by
  induction cs generalizing o with
  | nil => simp [eqN, Tables.chunkProduct]
  | cons p cs ih =>
    obtain ⟨s, d⟩ := p
    have hhead : digitEval B j (s, d) ((List.range d).map fun i => EvalContext.coord u (o + i)) =
        ∑ v ∈ Finset.range (2 ^ d), eqN (EvalContext.coord u) o d v *
          Tables.restoredEntry B (fun a => s + a - 1) d v j := by
      rw [digitEval, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [eq_eqN _ o (EvalContext.coord u) (by
        intro i
        simp [List.getD_eq_getElem?_getD, i.isLt])]
    simp only [List.map_cons, List.sum_cons, EvalContext.chunkPoints, List.zipWith_cons_cons,
      List.prod_cons, hhead, ih]
    rw [pow_add, sum_range_mul, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v hv => ?_
    have hv := Finset.mem_range.mp hv
    rw [eqN_split _ _ _ _ hv, Tables.chunkProduct, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hv,
      zero_add]
    ac_rfl

/-- The whole digit product is the address table read at the address point. -/
private theorem address_product (B : Fin T → Fin 256 → F128) (j : Fin T) (u : Fin n → F128)
    (cs : List (ℕ × ℕ)) (ws : List ℕ) (hcs : cs.map Prod.snd = ws) (hn : ws.sum = n) :
    (List.zipWith (digitEval B j) cs (EvalContext.chunkPoints u ws 0)).prod =
      ∑ k, Protocol.eq u (bits k) * Tables.chunkProduct B cs k j := by
  have h := digit_product B j u cs 0
  rw [hcs, hn, ← Fin.sum_univ_eq_sum_range] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eq_eqN _ 0 (EvalContext.coord u) (by intro i; simp [EvalContext.coord, i.isLt])]

/-- The digit points in `Layout.constraintChunks` order: the bytecode chunks at consecutive
slices of `a_bc`, the RAM chunks at consecutive slices of `a_ram`, then the two position slots
`x_{s,6:9}` and `x_{s,9:12}`. -/
private def layoutDigitPoints (record : CycleRecord L) : List (List F128) :=
  EvalContext.chunkPoints (pointOf record.aBc) L.widths.bytecode 0 ++
    EvalContext.chunkPoints (pointOf record.aRam) L.widths.ram 0 ++
    [List.ofFn (EvalContext.slice (pointOf record.x) 6 3),
      List.ofFn (EvalContext.slice (pointOf record.x) 9 3)]

/-- The verifier's digit points are the consecutive slices of the points. -/
private theorem points_layout (i : CycleRecord L) :
    i.digitPoints = layoutDigitPoints i := by
  simp only [CycleRecord.digitPoints, Verifier.Stages.Reduce.digitPoints,
    toArray_eq_ofFn_pointOf, chunkPointsAt_ofFn, slicePt_ofFn, Array.toList_ofFn, layoutDigitPoints]

/-- A chunk read at its digit point is the digit read of its column pair. -/
private theorem digit_factor (i : CycleRecord L) (B : Fin T → Fin 256 → F128) (j : Fin T)
    (c : Fin (Layout.constraintChunks L.widths).length) :
    chunkValueAt L.widths (B j) c (digitPoint i c) =
      digitEval B j (Layout.constraintChunks L.widths)[c.val]
        ((layoutDigitPoints i).getD c.val []) := by
  rw [← points_layout]
  rfl

/-- Digit `h` of slice `i` of consecutive slices from offset `o` is coordinate
`o + ∑_{i' < i} w_{i'} + h` of the point. -/
private theorem getD_chunkPoints {n : ℕ} (u : Fin n → F128) :
    ∀ (ws : List ℕ) (o i h : ℕ), i < ws.length → h < ws.getD i 0 →
      ((EvalContext.chunkPoints u ws o).getD i []).getD h 0 =
        EvalContext.coord u (o + (ws.take i).sum + h)
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | w :: ws, o, 0, h, _, hh => by
    simp only [List.getD_cons_zero] at hh
    simp [EvalContext.chunkPoints, List.getD_eq_getElem?_getD, hh]
  | w :: ws, o, i + 1, h, hi, hh => by
    simp only [EvalContext.chunkPoints, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [getD_chunkPoints u ws (o + w) i h (Nat.lt_of_succ_lt_succ hi) hh]
    congr 1
    omega

/-- **The digit point of RAM chunk `i` is its slice of `a_ram`**: digit `h` is coordinate
`∑_{i' < i} k_{i'} + h` of `a_ram`, where `k_{i'}` are the RAM chunk widths, zero past the end
of `a_ram`. `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror`
(`new_shared`, lines 71-73) -/
theorem digitPoint_ramChunk (record : CycleRecord L) (i : Fin L.widths.ram.length)
    (h : Fin (digitWidth L.widths (ramChunk L.widths i))) :
    digitPoint record (ramChunk L.widths i) h =
      EvalContext.coord (pointOf record.aRam) ((L.widths.ram.take i.val).sum + h.val) := by
  have width : digitWidth L.widths (ramChunk L.widths i) =
      L.widths.ram[i.val] := by
    have chunk := Verifier.Stages.Reduce.getElem_constraintChunks_ram L.widths i.isLt
    rw [Exec.chunkWidth_ramChunk] at chunk
    exact congrArg Prod.snd chunk
  have bytecode := length_chunkPoints (pointOf record.aBc) L.widths.bytecode 0
  have ram := length_chunkPoints (pointOf record.aRam) L.widths.ram 0
  have hh : h.val < L.widths.ram.getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact width ▸ h.isLt
  have index : (ramChunk L.widths i).val = L.widths.bytecode.length + i.val := rfl
  rw [digitPoint, points_layout, layoutDigitPoints, index,
    List.getD_append _ _ _ _ (by simp only [List.length_append, bytecode, ram]; omega),
    List.getD_append_right _ _ _ _ (by omega), bytecode, Nat.add_sub_cancel_left,
    getD_chunkPoints _ _ _ _ _ i.isLt hh, Nat.zero_add]

variable (i : CycleRecord L) (B : Fin T → Fin 256 → F128) (j : Fin T)

/-- **The bytecode chunks read at their digit points multiply to `BcRa` read at `a_bc`**:
`∏_c Chunk_c(u_c, j) = ∑_q eq(a_bc, q) BcRa(q, j)`. -/
theorem bytecode_chunks_prod :
    ∏ c, chunkValueAt L.widths (B j) (bytecodeChunk L.widths c)
        (digitPoint i (bytecodeChunk L.widths c)) =
      ∑ k, Protocol.eq (pointOf i.aBc) (bits k) * Tables.bcRa L.widths B k j := by
  refine Eq.trans ?_ (address_product _ _ _ _ _ (map_snd_bytecodeChunks L.widths) rfl)
  rw [← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp [Layout.bytecodeChunks, length_chunkPoints]
  · intro k hk _
    rw [List.getElem_ofFn, List.getElem_zipWith, digit_factor]
    simp only [List.length_ofFn] at hk
    simp [bytecodeChunk, layoutDigitPoints, List.getD_eq_getElem?_getD,
      Layout.constraintChunks_eq, Layout.bytecodeChunks, Layout.ramChunks,
      length_chunkPoints, hk, List.getElem_append_left, List.getElem?_append]

/-- **The RAM chunks read at their digit points multiply to `RamRa` read at `a_ram`**:
`∏_c Chunk_c(u_c, j) = ∑_q eq(a_ram, q) RamRa(q, j)`. -/
theorem ram_chunks_prod :
    ∏ c, chunkValueAt L.widths (B j) (ramChunk L.widths c)
        (digitPoint i (ramChunk L.widths c)) =
      ∑ k, Protocol.eq (pointOf i.aRam) (bits k) * Tables.ramRa L.widths B k j := by
  refine Eq.trans ?_ (address_product _ _ _ _ _ (Tables.map_snd_ramChunks L.widths) rfl)
  rw [← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp [Layout.ramChunks, length_chunkPoints]
  · intro k hk _
    rw [List.getElem_ofFn, List.getElem_zipWith, digit_factor]
    simp only [List.length_ofFn] at hk
    simp [ramChunk, layoutDigitPoints, List.getD_eq_getElem?_getD,
      Layout.constraintChunks_eq, Layout.bytecodeChunks, Layout.ramChunks, length_chunkPoints, hk,
      List.getElem?_append]

end Addresses

/-! ## The column tables -/

section Columns

variable {w n t : ℕ}

/-- A window of consecutive indices sums from zero. -/
private theorem sum_window {N s d : ℕ} (h : s + d ≤ N) (f : ℕ → F128) :
    (∑ y ∈ Finset.range N, if s ≤ y ∧ y < s + d then f y else 0) =
      ∑ k ∈ Finset.range d, f (s + k) := by
  rw [← Finset.sum_filter, show (Finset.range N).filter (fun y => s ≤ y ∧ y < s + d) =
      Finset.Ico s (s + d) by ext; simp; omega, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]

/-- A column of sheet zero is the column of the row. -/
private theorem column_read (rows : Fin t → Fin w → F128) (j : Fin t) (y : ℕ)
    (hy : y < 256) (hw : 256 ≤ w) :
    Tables.column (fun l => sheetZero (rows l)) j y = rows j ⟨y, by omega⟩ := by
  simp [Tables.column, sheetZero, hy, hy.trans_le hw]

/-- A read at a point as a sum over the integer range. -/
private theorem mle_range (p : Fin n → F128) (f : ℕ → F128) :
    mleAt p (fun v => f v.val) = ∑ v ∈ Finset.range (2 ^ n), EvalContext.eqAt p v * f v := by
  rw [mleAt, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [EvalContext.eqAt, Nat.mod_eq_of_lt v.isLt]

variable (rows : Fin t → Fin w → F128) (hw : 256 ≤ w) (j : Fin t)

include hw in
/-- The variant weights read the variant table. -/
private theorem variant_row (adm : StageLayout) (p : Fin 10 → F128) (a : F128) :
    (∑ y : Fin w, (if y.val < Tables.variantEnd adm.widths then
      a * EvalContext.eqAt p (512 + y.val) else 0) * rows j y) =
    a * mleAt p (fun v => Tables.variantBits adm.widths (fun l => sheetZero (rows l)) v j) := by
  let B := fun l => sheetZero (rows l)
  let stop := Tables.variantEnd adm.widths
  have hs : stop ≤ 256 := adm.variantEnd_le
  have hsum := mle_range p (fun v => if 512 ≤ v ∧ v - 512 < stop then
    Tables.column B j (v - 512) else 0)
  unfold Tables.variantBits
  rw [hsum]
  simp only [mul_ite, mul_zero, show ∀ v, (512 ≤ v ∧ v - 512 < stop) ↔
    (512 ≤ v ∧ v < 512 + stop) from fun _ => by omega]
  rw [sum_window (by omega : 512 + stop ≤ 2 ^ 10), Finset.mul_sum]
  let f := fun y => a * EvalContext.eqAt p (512 + y) * Tables.column B j y
  have hwindow := sum_window (show 0 + stop ≤ w by omega) f
  simp only [zero_add, Nat.zero_le, true_and] at hwindow
  rw [← Fin.sum_univ_eq_sum_range] at hwindow
  refine Eq.trans ?_ (hwindow.trans ?_)
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y.val < stop
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold f B
      rw [column_read rows j _ (hy.trans_le hs) hw]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
  · simp [f, mul_assoc]

include hw in
/-- The low 64 columns are the increment word. -/
private theorem inc_row (p : Fin 6 → F128) (a : F128) :
    (∑ y : Fin w, (if y.val < 64 then a * EvalContext.eqAt p y else 0) * rows j y) =
    a * mleAt p (fun v => Tables.incTable (fun l => sheetZero (rows l)) v j) := by
  let B := fun l => sheetZero (rows l)
  let f := fun y => a * EvalContext.eqAt p y * Tables.column B j y
  have hwindow := sum_window (show 0 + 64 ≤ w by omega) f
  simp only [zero_add, Nat.zero_le, true_and] at hwindow
  rw [← Fin.sum_univ_eq_sum_range] at hwindow
  refine Eq.trans ?_ (hwindow.trans ?_)
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y.val < 64
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold f B
      rw [column_read rows j _ (by omega) hw]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
  · rw [show mleAt p (fun v => Tables.incTable B v j) = _ from
      mle_range p (Tables.column B j), Finset.mul_sum]
    simp only [f, mul_assoc]
    rfl

include hw in
/-- The branch weight selects column 64. -/
private theorem branch_row (a : F128) :
    (∑ y : Fin w, (if y.val = 64 then a else 0) * rows j y) =
      a * Tables.sbTable (fun l => sheetZero (rows l)) j := by
  let k : Fin w := ⟨64, by omega⟩
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left (show k.val = 64 from rfl), Tables.sbTable, Layout.shouldBranchColumn,
      column_read rows j 64 (by decide) hw]
  · intro y _ hy
    rw [ite_eq_right (show y.val ≠ 64 from fun h => hy (Fin.ext h)), zero_mul]
  · simp

/-- Restoring digit zero of a position chunk adds one equality weight. -/
private theorem restored_position (B : Fin t → Fin 256 → F128) (d : Fin 2) (p : Fin 3 → F128) :
    (∑ k ∈ Finset.range 7, (EvalContext.eqAt p (k + 1) + EvalContext.eqAt p 0) *
      Tables.column B j (Layout.posChunkStart d + k)) =
      mleAt p (fun v => Tables.posTable B d v j) + EvalContext.eqAt p 0 := by
  rw [show mleAt p (fun v => Tables.posTable B d v j) = _ from
    mle_range p (fun v => Tables.restoredEntry B (fun a => Layout.posChunkStart d + a - 1) 3 v j)]
  conv_rhs => rw [show (2 : ℕ) ^ 3 = 7 + 1 from rfl, Finset.sum_range_succ']
  simp only [Tables.restoredEntry, Nat.add_one_ne_zero, ↓reduceIte]
  rw [Finset.sum_Ico_eq_sum_range, show (2 : ℕ) ^ 3 - 1 = 7 from rfl]
  simp only [show ∀ s k : ℕ, s + (k + 1) - 1 = s + k from fun _ _ => by omega,
    show ∀ s k : ℕ, s + (1 + k) - 1 = s + k from fun _ _ => by omega,
    add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_one, add_assoc]
  rw [add_left_comm (EvalContext.eqAt p 0) (_ * _), CharTwo.add_self_eq_zero, add_zero]

include hw in
/-- The stored position columns read the position table with its digit-zero correction. -/
private theorem position_row (d : Fin 2) (p : Fin 3 → F128) (a : F128) :
    let s := Layout.posChunkStart d
    (∑ y : Fin w, (if s ≤ y.val ∧ y.val < s + 7 then
      a * (EvalContext.eqAt p (y.val + 1 - s) + EvalContext.eqAt p 0) else 0) * rows j y) =
      a * (mleAt p (fun v => Tables.posTable (fun l => sheetZero (rows l)) d v j) +
        EvalContext.eqAt p 0) := by
  let s := Layout.posChunkStart d
  have hs : s + 7 ≤ 256 := by unfold s Layout.posChunkStart; omega
  let B := fun l => sheetZero (rows l)
  let f := fun y => a * (EvalContext.eqAt p (y + 1 - s) + EvalContext.eqAt p 0) *
    Tables.column B j y
  have hwindow := sum_window (hs.trans hw) f
  rw [← Fin.sum_univ_eq_sum_range] at hwindow
  dsimp only
  rw [← restored_position]
  refine Eq.trans ?_ (hwindow.trans ?_)
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : s ≤ y.val ∧ y.val < s + 7
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold f B
      rw [column_read rows j _ (hy.2.trans_le hs) hw]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
  · rw [Finset.mul_sum]
    simp only [f, show ∀ k, s + k + 1 - s = k + 1 from fun _ => by omega, mul_assoc]
    rfl

/-- The digit-zero correction is `eq` at the position slot and the zero point. -/
theorem eqAt_zero {n : ℕ} (p : Fin n → F128) :
    EvalContext.eqAt p 0 = Protocol.eq p (fun _ => 0) := by
  rw [EvalContext.eqAt]
  congr 1
  funext i
  simp [Protocol.bits]

include hw in
/-- **The bits combination on one row is the `δ`-combination of the column tables**, the
position tables with their digit-zero corrections `eq(p, 0)`:
`∑_y w_y(a, b) Trace(j, y) = δ₀ a VariantBits(x_{s,0:10}, j) + δ₁ a (Pos₀(p, j) + eq(p, 0)) +
δ₂ a (Pos₁(q, j) + eq(q, 0)) + δ₃ a ShouldBranch(j) + δ₄ b Inc(x_{s,0:6}, j)`, with
`p = x_{s,6:9}` and `q = x_{s,9:12}`. -/
theorem columnWeight_row (i : CycleRecord L) (δ : Fin 5 → F128) (a b : F128) :
    (∑ y : Fin w, bitsColumnWeight i δ a b y.val * rows j y) =
      δ 0 * a * mleAt (EvalContext.slice (pointOf i.x) 0 10)
        (fun v => Tables.variantBits L.widths (fun l => sheetZero (rows l)) v j) +
      δ 1 * a * (mleAt (EvalContext.slice (pointOf i.x) 6 3)
          (fun v => Tables.posTable (fun l => sheetZero (rows l)) 0 v j) +
        Protocol.eq (EvalContext.slice (pointOf i.x) 6 3) (fun _ => 0)) +
      δ 2 * a * (mleAt (EvalContext.slice (pointOf i.x) 9 3)
          (fun v => Tables.posTable (fun l => sheetZero (rows l)) 1 v j) +
        Protocol.eq (EvalContext.slice (pointOf i.x) 9 3) (fun _ => 0)) +
      δ 3 * a * Tables.sbTable (fun l => sheetZero (rows l)) j +
      δ 4 * b * mleAt (EvalContext.slice (pointOf i.x) 0 6)
        (fun v => Tables.incTable (fun l => sheetZero (rows l)) v j) := by
  simp only [← eqAt_zero]
  simp only [bitsColumnWeight, Widths.variantEnd_eq, Widths.toChunkWidths_ofChunkWidths,
    Verifier.Stages.Reduce.columnWeight, toArray_eq_ofFn_pointOf, slicePt_ofFn, eqIndex_ofFn,
    Vector.getElem_ofFn, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (inc_row rows hw j _ _)
  refine congrArg₂ (· + ·) ?_ (branch_row rows hw j _)
  refine congrArg₂ (· + ·) ?_ (position_row rows hw j 1 _ _)
  exact congrArg₂ (· + ·) (variant_row rows hw j L _ _) (position_row rows hw j 0 _ _)

end Columns

/-- **A cycle-weighted read of a table on its rows is the table read at both points**:
`∑_j eq(r, j) T(p, j) = T(p, r)`. -/
theorem sum_eq_mul_mleAt_eq_tableAt {n t : ℕ} (p : Fin n → F128) (r : Fin t → F128)
    (B : Fin (2 ^ n) → Fin (2 ^ t) → F128) :
    (∑ j, Protocol.eq r (bits j) * mleAt p (fun v => B v j)) = tableAt p r B := by
  simp only [mleAt, tableAt, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-! ## The mirror identity -/

section Mirror

open MvPolynomial

variable {F : Type} [Field F] [CharP F 2] {n t : ℕ}

/-- The equality polynomial at a Boolean vector `v`, evaluated at `u`, is `eq(u, v)` with `v`
read through its low-first integer index. -/
private theorem eval_eqPolynomial_boolean (u : Fin n → F) (v : Fin n → Fin 2) :
    eval u (eqPolynomial (v : Fin n → F)) = Protocol.eq u (bits (finFunctionFinEquiv v)) := by
  change eqTilde (v : Fin n → F) u = _
  rw [← eq_eq_eqTilde]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bits_finFunctionFinEquiv]
  exact add_right_comm _ _ _

/-- ArkLib's integer-indexed multilinear extension evaluates to the read `mleAt`. -/
private theorem eval_mle_eq_mleAt (u : Fin n → F) (f : Fin (2 ^ n) → F) :
    eval u (MLE' f) = mleAt u f := by
  rw [MLE', MLE_eval, mleAt, ← finFunctionFinEquiv.sum_comp]
  exact Finset.sum_congr rfl fun v _ => congrArg (· * f (finFunctionFinEquiv v))
    (eval_eqPolynomial_boolean u v)

/-- Complementing every coordinate of the point reverses the integer-indexed table. -/
private theorem eval_flip_mle_eq_rev (u : Fin n → F) (f : Fin (2 ^ n) → F) :
    eval u (OneHotMirror.flip (MLE' f)) = mleAt u (fun v => f v.rev) := by
  have hcomp : (aeval (R := F) u).comp OneHotMirror.flip = aeval (fun i => 1 + u i) := by
    ext1 i
    simp [OneHotMirror.flip]
  have heval : eval u (OneHotMirror.flip (MLE' f)) = eval (fun i => 1 + u i) (MLE' f) :=
    DFunLike.congr_fun hcomp _
  rw [heval, eval_mle_eq_mleAt, mleAt, mleAt]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun v => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hbit : v.rev.val.testBit i.val = !v.val.testBit i.val := by
    change (BitVec.ofFin v).toFin.rev.val.testBit i.val = _
    rw [← BitVec.toFin_not]
    change (~~~BitVec.ofFin v).getLsbD i.val = !(BitVec.ofFin v).getLsbD i.val
    simp [i.isLt]
  simp only [bits, hbit, CharTwo.add_cancel_left]
  cases v.val.testBit i.val <;>
    simp [add_comm (1 : F) (u i), add_assoc, CharTwo.add_self_eq_zero]

/-- The batched mirror residual at `(r, u)` is the `eq(r, ·)`-weighted sum of the products of the
digit vector read at `u` and at `1 + u`, minus the target `∏_h u_h (1 + u_h)`. -/
private theorem eval_batchedResidual_eq (r : Fin t → F) (u : Fin n → F)
    (f : Fin (2 ^ t) → Fin (2 ^ n) → F) :
    eval (Sum.elim r u) (OneHotMirror.batchedResidual
      (fun j v => f (finFunctionFinEquiv j) (finFunctionFinEquiv v))) =
    mleAt r (fun j => mleAt u (f j) * mleAt u (fun v => f j v.rev)) - mirrorTarget u := by
  have hrow (j : Fin (2 ^ t)) :
      eval u (OneHotMirror.mirrorResidual (fun v => f j (finFunctionFinEquiv v))) =
        mleAt u (f j) * mleAt u (fun v => f j v.rev) - mirrorTarget u := by
    change eval u (MLE' (f j) * OneHotMirror.flip (MLE' (f j)) - OneHotMirror.target) = _
    rw [map_sub, map_mul, eval_mle_eq_mleAt, eval_flip_mle_eq_rev, mirrorTarget_eq_eval_target]
  simp only [OneHotMirror.batchedResidual, map_sum, map_mul, eval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, eval_eqPolynomial_boolean, hrow, mul_sub, Finset.sum_sub_distrib]
  have hweight := mleAt_one r
  simp only [mleAt, mul_one] at hweight
  rw [← Finset.sum_mul, finFunctionFinEquiv.sum_comp (fun j => Protocol.eq r (bits j)),
    hweight, one_mul]
  congr 1
  exact finFunctionFinEquiv.sum_comp (fun j => Protocol.eq r (bits j) *
    (mleAt u (f j) * mleAt u (fun v => f j v.rev)))

/-- **The mirror identity of chunk `c` is the vanishing of its batched mirror residual.** On the
rows `B` of `2^logT` cycles, the identity
`∑_j eq(r, j) Chunk_c(u, j) Flip_c(u, j) = ∏_h u_h (1 + u_h)` that `reduce.cycles` tests holds
exactly when the batched one-hot mirror residual of chunk `c`
(`OneHotMirror.batchedResidual` of `mirrorFamily`) vanishes at `(r, u)`. With `r = r₃` and, for
a RAM chunk, `u` its slice of `a_ram`, the right side is the claim of `RamMirrorPending` that
`memory.read` leaves. In characteristic two the residual is the left side minus the right side.
`crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` (lines 69-71) -/
theorem mirrorIdentity_iff_eval_residual {logT : ℕ} (widths : Layout.ChunkWidths)
    (B : Fin (2 ^ logT) → Fin 256 → F128) (r : Fin logT → F128)
    (c : Fin (Layout.constraintChunks widths).length) (u : Fin (digitWidth widths c) → F128) :
    (∑ j, Protocol.eq r (bits j) * chunkValueAt widths (B j) c u *
        flippedChunkValueAt widths (B j) c u = mirrorTarget u) ↔
      eval (Sum.elim r u) (OneHotMirror.batchedResidual (mirrorFamily widths B c)) = 0 := by
  have heval := eval_batchedResidual_eq r u fun j v => Tables.mirrorChunk widths B c v j
  have hsum : (∑ j, Protocol.eq r (bits j) * chunkValueAt widths (B j) c u *
      flippedChunkValueAt widths (B j) c u) = mleAt r (fun j =>
        mleAt u (fun v => Tables.mirrorChunk widths B c v j) *
        mleAt u (fun v => Tables.mirrorChunk widths B c v.rev j)) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hsum, ← sub_eq_zero]
  exact Iff.of_eq (congrArg (· = 0) heval.symm)

end Mirror

end BinaryJoltQed.Piop.Stages
