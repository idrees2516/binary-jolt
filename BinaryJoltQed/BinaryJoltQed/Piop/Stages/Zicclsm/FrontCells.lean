import BinaryJoltQed.Piop.Stages.Zicclsm.Front

/-!
# The cells of the value bind's field tables, and the front at them

`outerToSlotsZicclsm_cert` holds for any cell maps of the field tables `loadValueTables` and
`storeValueTables`. This file builds the cell maps of the admitted instance and states the front
at them, with no cell map left as a parameter.

A point of a family's cube is a rank `g` and an output bit `i`. On a live rank of class `h`, the
trace part of the bit equation reads one trace bit `v` (`forwardTraceBit`): bit `i` of `RdOut` for
a load, the source bit of `RdPreValue` for a store. Its cell is `(v, j)` in the trace source,
where `j` is the record's cycle. The old-word part of lane `ℓ` reads one bit `b` of the old pair
(`forwardOldBit`), the bit `b mod 64` of the RAM word `A + ⌊b / 64⌋` before the record's cycle,
so its cell is that bit at the word and the cycle in the RAM source. A point reads no cell off the
live ranks, off the bits that the class reads, or when the cycle or the word is outside the trace
or the RAM; the field table is zero there too (`straddleSource`, `straddleOldWords`). The trace
gather is thus indexed by the cycles, as `router.cycles` reduces it, and the RAM gathers by the
words and the cycles, as `memory.read` reads them.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::backwards` (lines 52-80) maps each
output bit to the trace bit and the old-pair bit it reads.

## Main definitions

* `Zicclsm.forwardTraceBit`, `Zicclsm.forwardOldBit`: the trace bit and the old-pair bit that an
  output bit reads.
* `Zicclsm.valueTraceCell`, `Zicclsm.valueRamCell`, `Zicclsm.valueCells`: the cells of a family's
  field tables.
* `Zicclsm.loadCells`, `Zicclsm.storeCells`: the cells of `loadValueTables` and
  `storeValueTables`.
* `outerToSlotsZicclsmCells`: the front at these cells.

## Main statements

* `Zicclsm.forwardPart_zero_eq`, `Zicclsm.forwardPart_succ_eq`: each part reads one bit.
* `outerToSlotsZicclsmCells_eq_script`: the front at the cells runs the block `zicclsmFront`.
* `outerToSlotsZicclsmCells_cert`, `outerToSlotsZicclsmCells_errBound`: the front at the cells of
  the admitted instance is certified with the error `(4t + 61 + valueBindLoss) / |F|`, for every
  data side family `dataSide` with the degree bound `deg`. The certificate is over the abstract
  admission `ZicclsmAdmitted` and the supplied table readings `view` and `bitsOf`; it does not
  assume that they agree or that the placement is the allocator's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive (OracleBundle)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Piop.Straddle (Family resultBit deltaBit)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

namespace Zicclsm

/-! ## The bit that each part reads -/

section Parts

variable {F : Type} [CommRing F]

/-- **The trace bit that output bit `i` reads**: bit `i` of a load below 64, and for a store
below 128 the source bit `v` that the mask maps it to.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::backwards` (lines 52-80) -/
def forwardTraceBit (family : Family) (pair : StraddlePair) (i : ℕ) : Option ℕ :=
  match family with
  | .load => if i < 64 then some i else none
  | .store => if i < 128 then deltaBit pair (i / 64) (i % 64) else none

/-- **The old-pair bit that output bit `i` reads in lane `lane`**: the bit `b` of the pair, which
is bit `b mod 64` of word `A + ⌊b / 64⌋`, when it lies in word `A` for lane 0 and outside it for
lane 1. A load's bit below 64 reads `resultBit`, a store's masked bit below 128 reads itself.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::backwards` (lines 52-80) -/
def forwardOldBit (family : Family) (pair : StraddlePair) (lane : Fin 2) (i : ℕ) : Option ℕ :=
  match family with
  | .load =>
    if i < 64 then
      (resultBit pair i).bind fun b =>
        if decide (b / 64 = 0) = decide (lane.val = 0) then some b else none
    else none
  | .store =>
    if i < 128 ∧ decide (i / 64 = 0) = decide (lane.val = 0) then
      (deltaBit pair (i / 64) (i % 64)).map fun _ => i
    else none

/-- **The trace part reads one trace bit.** -/
theorem forwardPart_zero_eq (family : Family) (pair : StraddlePair) (S : ℕ → F)
    (M : ℕ → ℕ → F) (i : ℕ) :
    forwardPart family pair S M 0 i = (forwardTraceBit family pair i).elim 0 S := by
  cases family with
  | load =>
    by_cases h : i < 64 <;>
      simp only [forwardPart, forwardTraceBit, h, ↓reduceIte, Option.elim_some, Option.elim_none]
  | store =>
    by_cases h : i < 128 <;>
      simp only [forwardPart, forwardTraceBit, h, ↓reduceIte, Option.elim_none]

/-- **An old-word part reads one bit of the old pair.** -/
theorem forwardPart_succ_eq (family : Family) (pair : StraddlePair) (S : ℕ → F)
    (M : ℕ → ℕ → F) (lane : Fin 2) (i : ℕ) :
    forwardPart family pair S M (lane.val + 1) i =
      (forwardOldBit family pair lane i).elim 0 fun b => M (b / 64) (b % 64) := by
  rcases lane with ⟨_ | _ | l, hl⟩
  rotate_right
  · exact absurd hl (by omega)
  all_goals
    cases family with
    | load =>
      by_cases h : i < 64 <;>
        simp only [forwardPart, forwardOldBit, h, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
          Option.elim_none]
      cases resultBit pair i with
      | none => simp only [Option.elim_none, Option.bind_none]
      | some b =>
        by_cases hb : b / 64 = 0 <;>
          simp only [hb, Option.elim_some, Option.bind_some, decide_true, decide_false,
            Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Option.elim_none]
    | store =>
      simp only [forwardPart, forwardOldBit]
      cases deltaBit pair (i / 64) (i % 64) with
      | none => split_ifs <;> rfl
      | some v =>
        by_cases hb : i / 64 = 0 <;> by_cases h : i < 128 <;>
          simp only [h, hb, Nat.reduceAdd, Nat.reduceEqDiff, decide_true, decide_false,
            Bool.false_eq_true, Bool.true_eq_false, and_true, and_false,
            ↓reduceIte, Option.elim_none, Option.elim_some, Option.map_some]

end Parts

/-! ## The cells of the admitted instance -/

variable (adm : ZicclsmAdmitted) {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable)

/-- **The trace cell of rank `g` and output bit `i`** of a family: on a live rank of class `h`,
the trace bit `v` that bit `i` reads at the record's cycle, when both lie inside the word and the
trace. -/
def valueTraceCell (family : Family) (d : O.Data) (g i : ℕ) :
    Option (Fin (2 ^ 6) × Fin (2 ^ adm.layout.logT)) :=
  (((adm.table family (adm.straddleRowsOf view d family)).valueShape 0).census.unrank g).bind
    fun p => (forwardTraceBit family (family.pair p.1) i).bind fun v =>
      if hv : v < 64 ∧ (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT then
        some (⟨v, hv.1⟩, ⟨_, hv.2⟩)
      else none

/-- **The RAM cell of lane `lane`, rank `g` and output bit `i`** of a family: on a live rank of
class `h`, the bit `b mod 64` of the word `A + ⌊b / 64⌋` at the record's cycle, for the old-pair
bit `b` that bit `i` reads in the lane, when the word and the cycle lie inside the RAM and the
trace. -/
def valueRamCell (family : Family) (lane : Fin 2) (d : O.Data) (g i : ℕ) :
    Option (Fin (2 ^ 6) × (Fin (2 ^ adm.layout.logKRam) × Fin (2 ^ adm.layout.logT))) :=
  (((adm.table family (adm.straddleRowsOf view d family)).valueShape 0).census.unrank g).bind
    fun p => (forwardOldBit family (family.pair p.1) lane i).bind fun b =>
      if hb : (adm.straddleRowsOf view d family g).baseWord + b / 64 < 2 ^ adm.layout.logKRam ∧
          b % 64 < 64 ∧ (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT then
        some (⟨b % 64, hb.2.1⟩, (⟨_, hb.1⟩, ⟨_, hb.2.2⟩))
      else none

/-- The RAM before each cycle with the record increments, by word bit, word and cycle: the RAM
source of both old-word gathers (`SourceId::RamPre`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:236-241`). -/
def valueRamSource (d : O.Data) (b : Fin (2 ^ 6))
    (k : Fin (2 ^ adm.layout.logKRam) × Fin (2 ^ adm.layout.logT)) : F128 :=
  zicclsmRamVal adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d)) k.1 ⟨b.val, b.isLt⟩
    k.2

variable (family : Family) (d : O.Data) (g i : ℕ)

/-- **The trace part of a family's residual is the pull-back of its trace source.** -/
theorem valueEntry_zero_eq :
    valueEntry ((adm.table family (adm.straddleRowsOf view d family)).valueShape 0)
        (straddleWitness adm view bitsOf d family) 0 g i =
      (valueTraceCell adm view family d g i).elim 0 fun p =>
        straddleSource adm bitsOf d family p.2 p.1 := by
  simp only [valueEntry, valueTraceCell, Nat.ofNat_pos, ↓reduceIte]
  generalize ((adm.table family (adm.straddleRowsOf view d family)).valueShape 0).census.unrank g
    = u
  rcases u with _ | ⟨h, k⟩
  · rfl
  · dsimp only [Option.bind_some, straddleWitness]
    rw [forwardPart_zero_eq]
    cases forwardTraceBit family (family.pair h) i with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_some, Option.elim_some]
      by_cases hv : v < 64 ∧ (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT
      · rw [dite_eq_left hv]
        rfl
      · rw [dite_eq_right hv, Option.elim_none, straddleSource,
          dite_eq_right fun h' => hv ⟨h'.2, h'.1⟩]

/-- **An old-word part of a family's residual is the pull-back of the RAM source.** -/
theorem valueEntry_succ_eq (lane : Fin 2) :
    valueEntry ((adm.table family (adm.straddleRowsOf view d family)).valueShape 0)
        (straddleWitness adm view bitsOf d family) (lane.val + 1) g i =
      (valueRamCell adm view family lane d g i).elim 0 fun p =>
        valueRamSource adm view bitsOf d p.1 p.2 := by
  simp only [valueEntry, valueRamCell, ite_eq_left (by omega : lane.val + 1 < 3)]
  generalize ((adm.table family (adm.straddleRowsOf view d family)).valueShape 0).census.unrank g
    = u
  rcases u with _ | ⟨h, k⟩
  · rfl
  · dsimp only [Option.bind_some, straddleWitness]
    rw [forwardPart_succ_eq]
    cases forwardOldBit family (family.pair h) lane i with
    | none => rfl
    | some b =>
      dsimp only [Option.bind_some, Option.elim_some]
      by_cases hb : (adm.straddleRowsOf view d family g).baseWord + b / 64 <
          2 ^ adm.layout.logKRam ∧ b % 64 < 64 ∧
          (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT
      · rw [dite_eq_left hb, straddleOldWords, dite_eq_left hb]
        rfl
      · rw [dite_eq_right hb, Option.elim_none, straddleOldWords, dite_eq_right hb]

/-- **The cells of a family's field tables** on the cube of `m + k` coordinates, rank in the low
`m` and output bit in the high `k`, for tables `T` whose first three fields are the parts of the
family's residual: the trace source by cycle and the RAM source by word and cycle. -/
def valueCells (m k e : ℕ) (T : O.Data → Fin (3 + e) → Fin (2 ^ (m + k)) → F128)
    (hT : ∀ d (c : Fin 3) x, T d (Fin.castAdd e c) x =
      valueEntry ((adm.table family (adm.straddleRowsOf view d family)).valueShape 0)
        (straddleWitness adm view bitsOf d family) c (Tables.slice x 0 m) (Tables.slice x m k)) :
    FamilyCells O (m + k) e T where
  KT := Fin (2 ^ adm.layout.logT)
  KR := Fin (2 ^ adm.layout.logKRam) × Fin (2 ^ adm.layout.logT)
  traceCell d x := valueTraceCell adm view family d (Tables.slice x 0 m) (Tables.slice x m k)
  traceSource d b j := straddleSource adm bitsOf d family j b
  ramCell l d x := valueRamCell adm view family l d (Tables.slice x 0 m) (Tables.slice x m k)
  ramSource := valueRamSource adm view bitsOf
  pulls_trace d x := (hT d 0 x).trans (valueEntry_zero_eq adm view bitsOf family d _ _)
  pulls_ram l d x := (hT d l.succ x).trans (valueEntry_succ_eq adm view bitsOf family d _ _ l)

/-- **The cells of the load tables** `loadValueTables` at record dimension `m`. -/
def loadCells (m : ℕ) : FamilyCells O (m + 6) 0 (loadValueTables adm view bitsOf m) :=
  valueCells adm view bitsOf .load m 6 0 _ fun _ _ _ => rfl

/-- **The cells of the store tables** `storeValueTables` at record dimension `m`. -/
def storeCells (m : ℕ) : FamilyCells O (m + 7) 1 (storeValueTables adm view bitsOf m) :=
  valueCells adm view bitsOf .store m 7 1 _ fun _ _ _ => rfl

end Zicclsm

/-! ## The front at the cells of the admitted instance -/

variable {O : OracleBundle} {ι : Type} (dataSide : O.Data → ι → MvPolynomial (Fin 17) F128)
  (adm : ZicclsmAdmitted) (view : TableView adm.layout O) (bitsOf : O.Data → adm.layout.BitTable)
  (deg : ∀ d i j, (dataSide d i).degreeOf j ≤ 2)

/-- **The front of the `RV64I_Zicclsm` verifier at the cells of the admitted instance**: the
gathers of `router.slots` read the trace source by cycle and the RAM source by word and cycle
(`Zicclsm.loadCells`, `Zicclsm.storeCells`). -/
def outerToSlotsZicclsmCells :
    Stage O SpartanOuterInput
      (ZicclsmSlotsOutput adm.layout.logT (ZicclsmValueBindOutput adm) adm.occupancy.any) :=
  outerToSlotsZicclsm dataSide adm view bitsOf (Zicclsm.loadCells adm view bitsOf)
    (Zicclsm.storeCells adm view bitsOf) deg

/-- **The script of the front at the cells** is the block `zicclsmFront` of `Zicclsm/Front.lean`
at the cell maps `Zicclsm.loadCells` and `Zicclsm.storeCells`. -/
theorem outerToSlotsZicclsmCells_eq_script :
    (outerToSlotsZicclsmCells dataSide adm view bitsOf deg).script =
      zicclsmFront dataSide adm view bitsOf (Zicclsm.loadCells adm view bitsOf)
        (Zicclsm.storeCells adm view bitsOf) deg :=
  rfl

/-- **The error of the front at the cells** is `(4t + 61 + valueBindLoss) / |F|`. -/
theorem outerToSlotsZicclsmCells_errBound :
    (outerToSlotsZicclsmCells dataSide adm view bitsOf deg).errBound =
      (4 * adm.layout.logT + 61 + adm.occupancy.valueBindLoss : ℝ≥0∞) / Fintype.card F128 :=
  outerToSlotsZicclsm_errBound dataSide adm view bitsOf _ _ deg

/-- **The front of the `RV64I_Zicclsm` verifier at the cells of the admitted instance is
certified**, with the error `(4t + 61 + valueBindLoss) / |F|`, for every admitted instance `adm`,
every trace view `view`, every bit table reading `bitsOf` and every data side family `dataSide`,
given `deg` (each polynomial of `dataSide` has degree at most two in each variable).

The script is the block `zicclsmFront` (`outerToSlotsZicclsmCells_eq_script`). The input claims
say that every lane residual of the outer witness is zero, that the field tables hold the value
relation and that every polynomial of `dataSide` is zero (`outerToSlotsZicclsm_pre`). The output
claims are those of `router.slots` at the gathers of these cells (`outerToSlotsZicclsm_post`).

This is a certificate over the abstract admission and the supplied table readings. `bitsOf` is
independent of `view`: `TableAgreesZicclsm`, which ties them to one committed table, is not a
premise. Nor is `ZicclsmAdmitted.PlacementAllocated`, so the placement may give a declared family
too few rectangles, and a record bit with no rectangle decodes as clear
(`SizedTable.cellSet`). `ZicclsmAdmitted` also admits a declared family with zero ranks. Rust
declares no family of zero capacity
(`crates/binary-jolt-arith/src/family/capacity/table.rs::RecordTable::new`, lines 64-69, through
`crates/binary-jolt-verifier/src/statement/straddle.rs:50`) and rejects a placement with too few
rectangles (`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles`, lines
380-383). A specialization to the Rust instance would add these three facts as premises. -/
theorem outerToSlotsZicclsmCells_cert :
    (outerToSlotsZicclsmCells dataSide adm view bitsOf deg).Cert :=
  outerToSlotsZicclsm_cert dataSide adm view bitsOf _ _ deg

end BinaryJoltQed.Piop.Stages
