import BinaryJoltQed.Piop.Stages.Router.BytecodeSeam
import BinaryJoltQed.Piop.Stages.Router.Cycles.Deferred

/-!
# The exact seam from `router.cycles` to the RV64I tail

On plain RV64I the tail reads only the output `y` of `router.cycles`: the slot point `x`, the
cycle point `r₃` and the 18 sent values. Its input is `tailInputOf mirror y`, at the shape with no
added column claim and no family (`plainRv64iShape`). This file proves that the claims before the
tail (`TailInputHolds`) are exactly the output claims of `router.cycles` with the claims it binds
at `r₃` (`routerCyclesDeferredStage`) together with the claim that the final row of the public
program is the halt that the statement's panic bit claims (`FinalRowHalts`).

The claims match as follows:

* the four read claims of `memory.read`, the ten fetched claims of `memory.bytecode` and the four
  router claims of `reduce.cycles` are the 18 sent values, which the output claims say are the
  factors at `(x, r₃)` (`routerOpenings`);
* `P(x_{0:6}, r₃) = 0`, `OutputsAt` and the restricted RAM and bytecode mirror claims are output
  claims of the same form;
* the entry and membership terms of `memory.bytecode` are `EntryAt` and `FinalRowValid`
  (`bytecodeTerms_iff`), and `FinalRowHalts` implies `FinalRowValid`
  (`finalRowValid_of_finalRowHalts`);
* `FinalRowHalts` is the claim of the halt check of `memory.bytecode`;
* the mirror identity of `Pos_δ` in `reduce.cycles` is the vanishing of its batched residual at
  `r₃` and the digit point `x_{6+3δ : 9+3δ}` (`posDigitPoint_eq_slice`), which is
  `PosMirrorAtCycle`. Neither memory stage tests the position chunks. The other chunks that
  neither memory stage tests (the *untested* chunks of `TailClaims.lean`) have one-bit digits, and
  their identities hold on every bit table.

The claims of the tail that range over the outputs of the memory stages are instantiated, in the
direction from `TailInputHolds` to the output claims, at outputs with every value zero: none of
them reads those outputs.

## Main definitions

* `plainRv64iShape`: the cycle batch shape of plain RV64I.
* `tailInputOf`: the tail input built from the output of `router.cycles`.

## Main statements

* `routerCyclesFeedsTail_tailInputOf`: the tail input carries the output of `router.cycles`.
* `posDigitPoint_eq_slice`: the digit point of `Pos_δ` is `x_{6+3δ : 9+3δ}`.
* `positionChunk_untested`, `exists_mirrorIndex_positionChunk`, `eq_positionChunk_of_not_lt`:
  `Pos_δ` is untested, in every mirror set, and the only chunk past the bytecode and RAM chunks.
* `mirrorSum_oneBit`, `mirrorSum_positionChunk_iff`: the mirror identity of a one-bit chunk holds
  on every bit table, and that of `Pos_δ` at any cycle input is its batched residual at
  `(r₃, x_{6+3δ : 9+3δ})`. They hold for any row table, so the configured rows use them too.
* `finalRowValid_of_finalRowHalts`: the claimed halt implies that the final row is valid.
* `routerCyclesDeferred_post_iff_tailPre`: the output claims of `router.cycles` with its deferred
  claims, and the claimed halt, are the claims before the tail.

## References

* `sections/04_piop.tex` of the paper, subsection "Routers" (`sec:piop-routers`), and the one-hot
  mirror identity of §4.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 171-279): `reduce.cycles` reads `x` from `router.slots` (lines 207, 219) and `r₃` and
  the router values from `router.cycles` (lines 180, 247-260); in the model `router.cycles` passes
  `x` on. It forms no straddle, IncLink or bridge claim on plain RV64I (lines 221-240, 263).
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::ReductionShape::new`
  (line 156): the family member is present only with live family records.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
  (lines 67-77): the digit point of `Pos_δ` is its slice of `x`.
* `crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks` (lines 699-706): Rust tests
  the mirror identity only of the chunks of more than one bit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Verifier.Stages.Router.Cycles (Values)

variable {admitted : Admitted} {O : OracleBundle} {view : TableView admitted O}

/-! ## The plain RV64I input -/

/-- **The cycle batch shape of plain RV64I**: the mirror set `mirror`, no added column claim and
no family. Rust forms the straddle, IncLink and bridge claims only with Zicclsm, ports or a
bridge (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`,
lines 221-240 and 263), and the family member only with live family records
(`ReductionShape::new`, line 156). -/
def plainRv64iShape (mirror : MirrorSet admitted.widths) : CycleBatchShape admitted :=
  { mirror, addedCount := 0, familyCount := none }

/-- **The tail input from the output `y` of `router.cycles`**: the slot point, the cycle point and
the 18 sent values of `y`. The fields `rs1Ra` to `store` of the fetched claims are zero: the tail
fills them from `memory.read` and `memory.value` (`bytecodeInputOf`). The read values feed
`memory.read`, the fetched claims `memory.bytecode` and the router claims `reduce.cycles`:
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::upstream_cells`
(lines 192-202) and
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` (lines 171-279) -/
def tailInputOf (mirror : MirrorSet admitted.widths) (y : RouterCyclesOutput admitted) :
    TailInput view (plainRv64iShape mirror) where
  x := y.x
  r₃ := y.r₃
  rs1Value := y.values.rs1
  rs2Value := y.values.rs2
  rdPreValue := y.values.rdPre
  ramReadValue := y.values.ramRead
  fetched :=
    { imm := y.values.imm
      fallThroughPC := y.values.fallThroughPC
      pcPlusImm := y.values.pcPlusImm
      pc := y.values.pc
      nextPC := y.values.nextPC
      variant := y.values.variant
      shiftKind := y.values.shiftKind
      accessKind := y.values.accessKind
      keyKind := y.values.keyKind
      branch := y.values.branch
      rs1Ra := 0
      rs2Ra := 0
      rdWaRead := 0
      rdWaWrite := 0
      store := 0 }
  variantBits := y.values.variantBits
  posRa0 := y.values.pos0
  posRa1 := y.values.pos1
  shouldBranch := y.values.shouldBranch
  added := Fin.elim0
  family := Fin.elim0

/-- **The tail input `tailInputOf mirror y` carries the output `y` of `router.cycles`.** -/
theorem routerCyclesFeedsTail_tailInputOf (mirror : MirrorSet admitted.widths)
    (y : RouterCyclesOutput admitted) :
    RouterCyclesFeedsTail y (tailInputOf (view := view) mirror y) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-! ## The position chunks -/

/-- **The position chunk `Pos_δ` sits after the bytecode and RAM chunks**: its index is the
number of bytecode and RAM chunks plus `δ`. -/
theorem positionChunk_val (δ : Fin 2) :
    (positionChunk admitted.widths δ).val =
      admitted.widths.bytecode.length + admitted.widths.ram.length + δ.val := by
  simp only [positionChunk, Layout.bytecodeChunks, Layout.ramChunks, List.length_map,
    List.length_finRange]

/-- Entry `a + b + i` of `A ++ B ++ C`, with `A` of length `a` and `B` of length `b`, is entry `i`
of `C`. -/
private theorem getD_append_append_add {α : Type} {A B C : List α} {a b : ℕ}
    (hA : A.length = a) (hB : B.length = b) (i : ℕ) (d : α) :
    (A ++ B ++ C).getD (a + b + i) d = C.getD i d := by
  subst hA hB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append,
    Nat.add_sub_cancel_left]

/-- **The digit point of `Pos_δ` in any cycle record is its slice `x_{6+3δ : 9+3δ}` of the slot
point** of the record. -/
theorem digitPoint_positionChunk (record : CycleRecord admitted) (δ : Fin 2) :
    digitPoint record (positionChunk admitted.widths δ) =
      slice (pointOf record.x) (6 + 3 * δ.val) _ := by
  have len (u : Array F128) (ws : List ℕ) (o : ℕ) :
      (Exec.chunkPointsAt u ws o).length = ws.length := by
    simpa only [List.length_map] using
      congrArg List.length (Verifier.Stages.Reduce.map_length_chunkPointsAt u ws o)
  have points : record.digitPoints.getD
      (positionChunk admitted.widths δ).val [] =
        [List.ofFn (slice (pointOf record.x) 6 3), List.ofFn (slice (pointOf record.x) 9 3)].getD
          δ.val [] := by
    simp only [CycleRecord.digitPoints, Verifier.Stages.Reduce.digitPoints,
      toArray_eq_ofFn_pointOf, Exec.slicePt_ofFn, Array.toList_ofFn, positionChunk_val]
    exact getD_append_append_add (len _ _ _) (len _ _ _) _ _
  have hh (h : Fin (digitWidth admitted.widths (positionChunk admitted.widths δ))) : h.val < 3 :=
    positionChunk_width admitted.widths δ ▸ h.isLt
  funext h
  unfold digitPoint
  rw [points]
  have := hh h
  fin_cases δ <;> simp only [List.getD_eq_getElem?_getD, slice] <;> simp <;>
    rcases h with ⟨_ | _ | _ | n, hn⟩ <;>
    first | rfl | exact absurd this (Nat.not_lt.mpr (Nat.le_add_left 3 n))

/-- **The digit point of `Pos_δ` in the cycle record of the tail input is `x_{6+3δ : 9+3δ}`**,
the slice of the slot point `x` that `router.cycles` passes on, whatever the outputs `r`, `z`,
`b` of the memory stages.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
(lines 67-77) -/
theorem posDigitPoint_eq_slice (mirror : MirrorSet admitted.widths)
    (y : RouterCyclesOutput admitted) (r : ReadStageOutput admitted) (z : ValueOutput admitted)
    (b : BytecodeOutput admitted) (δ : Fin 2) :
    digitPoint (cycleRecordOf (tailInputOf (view := view) mirror y) r z b)
        (positionChunk admitted.widths δ) =
      slice y.x (6 + 3 * δ.val) _ :=
  (digitPoint_positionChunk _ δ).trans
    (congrArg (fun u => slice u (6 + 3 * δ.val) _) (pointOf_ofFn y.x))

/-- **`Pos_δ` is neither a tested RAM chunk nor a tested bytecode chunk**: neither memory stage
tests its mirror identity. -/
theorem positionChunk_untested (δ : Fin 2) :
    positionChunk admitted.widths δ ∉ ramMirrorChunks admitted ∧
      positionChunk admitted.widths δ ∉ bytecodeMirrorChunks admitted := by
  have val := positionChunk_val (admitted := admitted) δ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ram : (positionChunk admitted.widths δ).val <
        admitted.widths.bytecode.length + admitted.widths.ram.length :=
      (of_decide_eq_true (List.mem_filter.mp h).2).2
    exact absurd ram (by omega)
  · have bc : (positionChunk admitted.widths δ).val < admitted.widths.bytecode.length :=
      of_decide_eq_true (List.mem_filter.mp h).2
    exact absurd bc (by omega)

/-- **`Pos_δ` is a chunk of every mirror set**, since it has three digit bits and a mirror set
leaves out only chunks of one digit bit. -/
theorem exists_mirrorIndex_positionChunk (mirror : MirrorSet admitted.widths)
    (δ : Fin 2) : ∃ k, mirrorIndex mirror k = positionChunk admitted.widths δ := by
  have mem : positionChunk admitted.widths δ ∈ mirror.chunks := by
    by_contra out
    have := (positionChunk_width admitted.widths δ).symm.trans
      (mirror.digitWidth_eq_one_of_not_mem _ out)
    omega
  have range : positionChunk admitted.widths δ ∈ Set.range (mirrorIndex mirror) := by
    simpa only [mirrorIndex, Finset.range_orderEmbOfFin, Finset.mem_coe] using mem
  exact range

/-- **A chunk past the bytecode and RAM chunks is a position chunk.** -/
theorem eq_positionChunk_of_not_lt
    (c : Fin (Layout.constraintChunks admitted.widths).length)
    (hc : ¬c.val < admitted.widths.bytecode.length + admitted.widths.ram.length) :
    ∃ δ, c = positionChunk admitted.widths δ := by
  have len := Batches.length_constraintChunks admitted.widths
  have := c.isLt
  exact ⟨⟨c.val - (admitted.widths.bytecode.length + admitted.widths.ram.length), by omega⟩,
    Fin.ext (by rw [positionChunk_val]; exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hc)).symm)⟩

/-! ## The mirror identities of the untested chunks -/

variable {bitsOf : O.Data → BitTable admitted}

/-- The restored digit `0` of a one-bit chunk is one plus its stored digit `1`. -/
private theorem restoredEntry_zero_of_oneBit {T : ℕ} (b : Fin T → Fin 256 → F128)
    (col : ℕ → ℕ) {k : ℕ} (hk : k = 1) (j : Fin T) :
    Tables.restoredEntry b col k 0 j = 1 + Tables.restoredEntry b col k 1 j := by
  subst hk
  simp only [Tables.restoredEntry, ↓reduceIte, one_ne_zero,
    show Finset.Ico 1 (2 ^ 1) = {1} by decide, Finset.sum_singleton]

/-- The stored digit `1` of a chunk on a bit table is a bit `e`, so `e (1 + e) = 0`. -/
private theorem restoredEntry_one_mul (bits : BitTable admitted) (col : ℕ → ℕ) (k : ℕ)
    (j : Fin (2 ^ admitted.logT)) :
    Tables.restoredEntry (fun _ : Fin 1 => fieldTable bits j) col k 1 0 *
      (1 + Tables.restoredEntry (fun _ : Fin 1 => fieldTable bits j) col k 1 0) = 0 := by
  simp only [Tables.restoredEntry, one_ne_zero, ↓reduceIte, Tables.column, fieldTable,
    Tables.ofBool]
  split_ifs <;> simp [CharTwo.add_self_eq_zero]

/-- **The mirror identity of a one-bit chunk holds on a bit table**: the identity states
`∑_j eq(r₃, j) E₁(j) (1 + E₁(j)) = 0` (`sum_mul_oneBit`), and each stored bit `E₁(j)` is `0`
or `1`. -/
theorem mirrorSum_oneBit {shape : CycleBatchShape admitted}
    (agree : TableAgrees view bitsOf)
    (c : CycleInput view shape) (d : O.Data) (k : Fin shape.mirror.chunks.card)
    (hw : digitWidth admitted.widths (mirrorIndex shape.mirror k) = 1) :
    mirrorSum view shape c d k = ∏ p, digitPoint c.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint c.base (mirrorIndex shape.mirror k) p) := by
  have key := sum_mul_oneBit hw (pointOf c.base.r₃) (digitPoint c.base (mirrorIndex shape.mirror k))
    (fun j v => Tables.restoredEntry (fun _ : Fin 1 => tableBits view d j)
      (fun w => ((Layout.constraintChunks admitted.widths)[mirrorIndex shape.mirror k]).1 + w - 1)
      ((Layout.constraintChunks admitted.widths)[mirrorIndex shape.mirror k]).2 v 0)
    (fun _ => restoredEntry_zero_of_oneBit _ _ hw 0)
  refine key.trans ?_
  rw [Finset.sum_eq_zero fun j _ => ?_, zero_add]
  rw [agree d, restoredEntry_one_mul, mul_zero]

variable (bitsOf)

/-- **The mirror identity of `Pos_δ` is the vanishing of its batched residual at
`(r₃, x_{6+3δ : 9+3δ})`**, at any cycle input `c` whose slot point is `x` and whose cycle point is
`r₃`: its digit point is that slice of `x` (`digitPoint_positionChunk`), so the identity is the
vanishing of the batched residual of `Pos_δ` there (`mirrorSum_eq_iff`). At the tail input this
is `PosMirrorAtCycle` at `δ`. -/
theorem mirrorSum_positionChunk_iff (agree : TableAgrees view bitsOf)
    {shape : CycleBatchShape admitted} (c : CycleInput view shape) {x : Fin 17 → F128}
    {r₃ : Fin admitted.logT → F128} (hx : pointOf c.base.x = x) (hr : pointOf c.base.r₃ = r₃)
    (d : O.Data) (k : Fin shape.mirror.chunks.card) (δ : Fin 2)
    (hk : mirrorIndex shape.mirror k = positionChunk admitted.widths δ) :
    (mirrorSum view shape c d k =
        ∏ p, digitPoint c.base (mirrorIndex shape.mirror k) p *
          (1 + digitPoint c.base (mirrorIndex shape.mirror k) p)) ↔
      eval (Sum.elim r₃ (slice x (6 + 3 * δ.val) _))
        (OneHotMirror.batchedResidual (mirrorFamily admitted.widths (fieldTable (bitsOf d))
          (positionChunk admitted.widths δ))) = 0 := by
  refine (mirrorSum_eq_iff view shape c d k).trans ?_
  have hd : digitPoint c.base (positionChunk admitted.widths δ) = slice x (6 + 3 * δ.val) _ :=
    (digitPoint_positionChunk _ δ).trans (congrArg (fun u => slice u (6 + 3 * δ.val) _) hx)
  change eval (Sum.elim (pointOf c.base.r₃) (digitPoint c.base (mirrorIndex shape.mirror k)))
    (OneHotMirror.batchedResidual (mirrorFamily admitted.widths (tableBits view d)
      (mirrorIndex shape.mirror k))) = 0 ↔ _
  rw [hk, hr, agree d, hd]

/-! ## The seam -/

/-- Two value records with equal fields are equal. -/
private theorem values_ext {v w : Values} (rs1 : v.rs1 = w.rs1) (rs2 : v.rs2 = w.rs2)
    (rdPre : v.rdPre = w.rdPre) (imm : v.imm = w.imm)
    (fallThroughPC : v.fallThroughPC = w.fallThroughPC) (pcPlusImm : v.pcPlusImm = w.pcPlusImm)
    (pc : v.pc = w.pc) (nextPC : v.nextPC = w.nextPC) (variantBits : v.variantBits = w.variantBits)
    (variant : v.variant = w.variant) (shiftKind : v.shiftKind = w.shiftKind)
    (pos0 : v.pos0 = w.pos0) (pos1 : v.pos1 = w.pos1) (ramRead : v.ramRead = w.ramRead)
    (accessKind : v.accessKind = w.accessKind) (keyKind : v.keyKind = w.keyKind)
    (branch : v.branch = w.branch) (shouldBranch : v.shouldBranch = w.shouldBranch) : v = w := by
  cases v
  cases w
  dsimp only at *
  subst_vars
  rfl

/-- The four sent values that `reduce.cycles` reads, as the router claims of the tail. -/
private theorem routerOpenings_cycleFields (w : BitTable admitted) (s : Fin 17 → F128)
    (r : Fin admitted.logT → F128) :
    (routerOpenings w s r).variantBits =
        twoPartValue (slice s 0 10) r (Tables.variantBits admitted.widths (fieldTable w)) ∧
      (routerOpenings w s r).pos0 =
        twoPartValue (slice s 6 3) r (Tables.posTable (fieldTable w) 0) ∧
      (routerOpenings w s r).pos1 =
        twoPartValue (slice s 9 3) r (Tables.posTable (fieldTable w) 1) ∧
      (routerOpenings w s r).shouldBranch =
        ∑ j, Protocol.eq r (Protocol.bits j) * Tables.sbTable (fieldTable w) j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [routerOpenings, EvalContext.mleAt]

/-- A table read at `(u, r)` is its two-part value there. -/
private theorem tableAt_eq_twoPartValue {n m : ℕ} (u : Fin n → F128) (r : Fin m → F128)
    (T : Fin (2 ^ n) → Fin (2 ^ m) → F128) : tableAt u r T = twoPartValue u r T :=
  rfl

/-- **The claimed halt implies that the final row is valid**: `FinalRowHalts` names the final row
and asks that it be valid. So the membership term of `memory.bytecode` holds whenever the halt
check passes. -/
theorem finalRowValid_of_finalRowHalts
    (halts : FinalRowHalts admitted.widths admitted.pub admitted.statement.panic) :
    FinalRowValid admitted :=
  let ⟨_, f, final, valid, _⟩ := halts
  ⟨f, final, valid⟩

/-- **The output claims of `router.cycles` with the claims it binds at `r₃`, and the claimed halt
of the final row, are exactly the claims before the plain RV64I tail**, at the tail input
`tailInputOf mirror y`, when the two readings of the committed data agree:

* the 18 sent values are the factors at `(x, r₃)` exactly when the read claims of `memory.read`,
  the fetched claims of `memory.bytecode` and the router claims of `reduce.cycles` hold;
* `P(x_{0:6}, r₃) = 0` and `OutputsAt` are the claims `protectedWrites` and `outputs` of
  `memory.read`, and the restricted mirror claims are those of `memory.read` and
  `memory.bytecode`;
* `EntryAt` is the entry term, and `FinalRowValid`, which `FinalRowHalts` implies
  (`finalRowValid_of_finalRowHalts`), is the membership term (`bytecodeTerms_iff`);
* `FinalRowHalts` is the claim of the halt check of `memory.bytecode` (`TailInputHolds.halts`);
* `PosMirrorAtCycle` is the mirror identity of `Pos₀` and `Pos₁` (`mirrorSum_positionChunk_iff`),
  and the identities of the other untested chunks, of one bit, hold on every bit table.

The tail has no added column claim and no tensor claim on this shape. -/
theorem routerCyclesDeferred_post_iff_tailPre (agree : TableAgrees view bitsOf)
    (mirror : MirrorSet admitted.widths) (y : RouterCyclesOutput admitted) (d : O.Data) :
    (routerCyclesDeferredStage admitted bitsOf).Post y d ∧
        FinalRowHalts admitted.widths admitted.pub admitted.statement.panic ↔
      TailInputHolds view (plainRv64iShape mirror) bitsOf (tailInputOf mirror y) d := by
  have px (r z b) : pointOf (cycleInputOf (tailInputOf (view := view) mirror y) r z b).base.x =
      y.x := pointOf_ofFn y.x
  have pr (r z b) : pointOf (cycleInputOf (tailInputOf (view := view) mirror y) r z b).base.r₃ =
      y.r₃ := pointOf_ofFn y.r₃
  obtain ⟨vb, p₀, p₁, sb⟩ := routerOpenings_cycleFields (bitsOf d) y.x y.r₃
  rw [routerCyclesDeferredStage_post]
  constructor
  · rintro ⟨⟨⟨values, ⟨ram, bc⟩, prot, pos⟩, entry, outputs⟩, halts⟩
    rw [← values] at vb p₀ p₁ sb
    refine ⟨⟨⟨congrArg Values.rs1 values, congrArg Values.rs2 values,
        congrArg Values.rdPre values, congrArg Values.ramRead values, prot, outputs⟩, ram⟩,
      fun r z => (bytecodeTerms_iff _ r z _).2
        ⟨⟨congrArg Values.imm values, congrArg Values.fallThroughPC values,
          congrArg Values.pcPlusImm values, congrArg Values.pc values,
          congrArg Values.nextPC values, congrArg Values.variant values,
          congrArg Values.shiftKind values, congrArg Values.accessKind values,
          congrArg Values.keyKind values, congrArg Values.branch values⟩, entry,
          finalRowValid_of_finalRowHalts halts⟩,
      bc, halts,
      fun r z b => ⟨?_, ?_, ?_, ?_, fun i => i.elim0, fun i => i.elim0, fun k h₁ h₂ => ?_⟩⟩
    · rw [px, pr, agree d, tableAt_eq_twoPartValue]
      exact vb
    · rw [px, pr, agree d, tableAt_eq_twoPartValue]
      exact p₀
    · rw [px, pr, agree d, tableAt_eq_twoPartValue]
      exact p₁
    · rw [pr, agree d]
      exact sb
    · by_cases hc : (mirrorIndex mirror k).val <
          admitted.widths.bytecode.length + admitted.widths.ram.length
      · exact mirrorSum_oneBit agree _ d k (digitWidth_eq_one_of_untested _ hc h₁ h₂)
      · obtain ⟨δ, hδ⟩ := eq_positionChunk_of_not_lt _ hc
        exact (mirrorSum_positionChunk_iff bitsOf agree _ (px r z b) (pr r z b) d k δ hδ).2
          (pos δ)
  · rintro ⟨⟨⟨rs1, rs2, rdPre, ramRead, prot, outputs⟩, ram⟩, bytecode, bc, halts, cycles⟩
    let r : ReadStageOutput admitted := ⟨⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0⟩⟩, 0⟩
    let z : ValueOutput admitted := ⟨0, 0, 0, ⟨0, 0, 0, 0⟩⟩
    let b : BytecodeOutput admitted :=
      ⟨bytecodeInputOf (tailInputOf (view := view) mirror y) r z, 0, 0, 0⟩
    obtain ⟨f, entry, -⟩ := (bytecodeTerms_iff _ r z _).1 (bytecode r z)
    obtain ⟨variantBits, pos₀, pos₁, shouldBranch, -, -, mirrorClaims⟩ := cycles r z b
    rw [px, pr, agree d, tableAt_eq_twoPartValue] at variantBits pos₀ pos₁
    rw [pr, agree d] at shouldBranch
    refine ⟨⟨⟨values_ext rs1 rs2 rdPre f.imm f.fallThroughPC f.pcPlusImm f.pc f.nextPC
        (variantBits.trans vb.symm) f.variant f.shiftKind (pos₀.trans p₀.symm)
        (pos₁.trans p₁.symm) ramRead f.accessKind f.keyKind f.branch
        (shouldBranch.trans sb.symm),
      ⟨ram, bc⟩, prot, fun δ => ?_⟩, entry, outputs⟩, halts⟩
    obtain ⟨k, hk⟩ := exists_mirrorIndex_positionChunk mirror δ
    obtain ⟨n₁, n₂⟩ := positionChunk_untested (admitted := admitted) δ
    exact (mirrorSum_positionChunk_iff bitsOf agree _ (px r z b) (pr r z b) d k δ hk).1
      (mirrorClaims k (hk ▸ n₁) (hk ▸ n₂))

end BinaryJoltQed.Piop.Stages
