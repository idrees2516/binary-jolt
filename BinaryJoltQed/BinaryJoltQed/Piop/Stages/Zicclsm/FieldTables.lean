import BinaryJoltQed.Piop.Stages.TableEval
import BinaryJoltQed.Piop.Stages.Zicclsm.Admitted
import BinaryJoltQed.Piop.Stages.Zicclsm.ValueBind

/-!
# The field tables of the straddle value bind

`straddleValueBindStage` reads, for each declared family, the field tables $T_0, \dots,
T_{2 + \mathrm{slot}}$ on the cube of $m + 6 + \mathrm{slot}$ coordinates. This file builds them
from the committed data of the admitted instance and states what their value identity means.

A point of the cube is a rank $g < 2^m$ in its low $m$ bits and an output bit $i$ in its high
bits, as Rust draws the point `records[m] ++ theta`. The bit equation of rank $g$ and output bit
$i$ is the residual `ValueWitness.residual` of the crossing value check: on a live rank of class
$h$, the trace bit plus the old-word bits that bit $i$ of $h$ reads, and for a store the committed
increment bit on a physical rank. The four tables split this residual by what the verifier reads
for it:

* $T_0$, the trace part: bit $i$ of the result `RdOut` $= \mathrm{RdPre} + \mathrm{Inc}$ of a
  load, or the source bit $v$ of `RdPreValue` that bit $i$ of a store's increment reads, at the
  record's cycle;
* $T_1$, $T_2$, the old-word parts: the bit of the RAM word at $A$, resp. $A + 1$, before the
  record's cycle, on the RAM history with the record increments;
* $T_3$ (stores only), the committed increment bit $i$ of rank $g$, read from its cell of the
  increment segment, on the physical ranks $g < R$.

The value identity of these tables (`ValueHolds`) is then the records' value identity
`RecordsValueHold`, every residual on the Boolean ranks and output bits vanishing against the
witness `straddleWitness` that reads the same data (`valueHolds_load_iff`, `valueHolds_store_iff`,
`straddleValuesHold_iff`).

The store's output claim $v_3 = \tilde T_3(z_S)$ is a tensor claim over the committed table:
$\tilde T_3(z_S)$ is the sum over the committed cells of the cell weight
$\omega(j, z) = \sum_{g < R, i} \mathrm{eq}(u, g)\, \mathrm{eq}(\theta, i)\, [\text{cell of bit } i
\text{ of rank } g = (j, z)]$ times the cell, with $z_S = u \Vert \theta$ (`storeDelta_tensor`).
This is Rust's `delta_claim`, which reads the record pieces of segment 0 under the window
$\mathrm{eq}(\theta, \cdot)$, and the claim goes on to `reduce.cycles`.

Rust: `crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::delta_claim` (lines 258-279)
builds the increment claim, `straddle.rs::trace_source` (lines 144-150) names the trace sources,
and `straddle.rs::backwards` (lines 50-78) the bits each output bit reads.

## Main definitions

* `forwardPart`: the trace and old-word parts of one record's bit equation.
* `valueEntry`: the four parts of the residual of rank $g$ and output bit $i$.
* `SizedTable.cellIndex`, `SizedTable.cellValue`: the committed cell of a table cell.
* `straddleWitness`: the trace sources, old words and committed increments of the instance.
* `loadValueTables`, `storeValueTables`: the field tables of the declared families.
* `RecordsValueHold`, `StraddleValueHolds`: the records' value identity of one family and of
  every declared family.
* `storeDeltaWeight`, `storeDeltaClaim`: the store's increment claim as a tensor claim.

## Main statements

* `forward_eq_sum`, `valueEntry_sum_load`, `valueEntry_sum_store`: the parts sum to the residual.
* `valueHolds_load_iff`, `valueHolds_store_iff`, `straddleValuesHold_iff`: the tables' value
  identity is the records' value identity.
* `storeDelta_tensor`, `storeDeltaClaim_holds`: the increment field is a true tensor claim.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open scoped BigOperators
open Interactive (OracleBundle)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Piop.Straddle (Family Projected ValueShape ValueWitness resultBit deltaBit
  forward)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The committed cell of a table cell -/

namespace SizedTable

variable {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)

/-- **The committed cell of a table cell**: table cell `(column, row)` is the cell of cycle
`row mod T` and committed column `⌊row / T⌋ · 256 + column`, as `cellSet` reads it. No cell, or a
cell outside the committed table, has none. -/
def cellIndex : Option (ℕ × ℕ) → Option (Fin (2 ^ logT) × Fin (256 * 2 ^ view.logCommittedSheets))
  | none => none
  | some (column, row) =>
    if h : column < 256 ∧ row / 2 ^ logT < 2 ^ view.logCommittedSheets then
      some (⟨row % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
        ⟨row / 2 ^ logT * 256 + column, view.committedColumn_lt h.1 h.2⟩)
    else none

/-- The committed field element of a table cell, zero when it has no committed cell. -/
def cellValue (d : O.Data) (cell : Option (ℕ × ℕ)) : F128 :=
  (view.cellIndex cell).elim 0 fun p => view.cells d p.1 p.2

/-- A table cell's value is the sum of the committed cells weighted by the indicator of its
committed cell. -/
theorem cellValue_eq_sum (d : O.Data) (cell : Option (ℕ × ℕ)) :
    view.cellValue d cell =
      ∑ j, ∑ z, (if view.cellIndex cell = some (j, z) then 1 else 0) * view.cells d j z := by
  unfold cellValue
  cases view.cellIndex cell with
  | none => simp only [Option.elim_none, reduceCtorEq, ↓reduceIte, zero_mul,
      Finset.sum_const_zero]
  | some p =>
    simp only [Option.elim_some, ← Fintype.sum_prod_type', Prod.mk.eta, Option.some.injEq,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end SizedTable

namespace Zicclsm

/-! ## The parts of one bit equation -/

section Parts

variable {F : Type} [CommRing F]

/-- **The parts of output bit `i` of one record's equation** `forward`: part 0 on the trace word
`S`, part 1 on the old word at $A$ and part 2 on the old word at $A + 1$. A load's bit $i < 64$
reads trace bit $i$ and the old bit `resultBit`; a store's masked bit $i < 128$ reads source bit
$v$ and old bit $i$ of lane $\lfloor i / 64 \rfloor$.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::backwards` (lines 52-80) -/
def forwardPart (family : Family) (pair : StraddlePair) (S : ℕ → F) (M : ℕ → ℕ → F)
    (c i : ℕ) : F :=
  match family with
  | .load =>
    if i < 64 then
      if c = 0 then S i
      else (resultBit pair i).elim 0 fun j =>
        if c = 1 then (if j / 64 = 0 then M (j / 64) (j % 64) else 0)
        else if j / 64 = 0 then 0 else M (j / 64) (j % 64)
    else 0
  | .store =>
    if i < 128 then
      (deltaBit pair (i / 64) (i % 64)).elim 0 fun v =>
        if c = 0 then S v
        else if c = 1 then (if i / 64 = 0 then M (i / 64) (i % 64) else 0)
        else if i / 64 = 0 then 0 else M (i / 64) (i % 64)
    else 0

/-- **The three parts sum to the bit equation.** -/
theorem forward_eq_sum (family : Family) (pair : StraddlePair) (S : ℕ → F) (M : ℕ → ℕ → F)
    (i : ℕ) : forward family pair S M i = ∑ c : Fin 3, forwardPart family pair S M c i := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  cases family with
  | load =>
    simp only [forward, forwardPart, ↓reduceIte, Nat.reduceEqDiff]
    cases resultBit pair i <;> simp only [Option.elim_none, Option.elim_some] <;> split_ifs <;>
      ring
  | store =>
    simp only [forward, forwardPart, ↓reduceIte, Nat.reduceEqDiff]
    cases deltaBit pair (i / 64) (i % 64) <;> simp only [Option.elim_none, Option.elim_some] <;>
      split_ifs <;> ring

end Parts

/-- **The four parts of the residual** of rank `g` and output bit `i`: for `c < 3` the part `c`
of the bit equation of a live rank's class, and for `c = 3` the committed increment bit of a
store on a physical rank. -/
def valueEntry {family : Family} (shape : ValueShape family) (w : ValueWitness F128)
    (c g i : ℕ) : F128 :=
  if c < 3 then
    match shape.census.unrank g with
    | some (h, _) =>
      forwardPart family (family.pair h) (w.sources family.valueSource (w.pointer g))
        (w.oldWords g) c i
    | none => 0
  else if family = .store ∧ g < shape.ranks then w.committed shape.deltaView g i else 0

/-- The three parts of a load's residual sum to it. -/
theorem valueEntry_sum_load (shape : ValueShape .load) (w : ValueWitness F128) (g i : ℕ) :
    ∑ c : Fin (3 + 0), valueEntry shape w c g i = w.residual shape g i := by
  change ∑ c : Fin 3, valueEntry shape w c g i = _
  rw [Fin.sum_univ_three]
  simp only [valueEntry, ValueWitness.residual, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceLT, ↓reduceIte, reduceCtorEq, false_and, zero_add]
  cases shape.census.unrank g with
  | none => simp only [add_zero]
  | some p =>
    obtain ⟨h, k⟩ := p
    dsimp only
    rw [forward_eq_sum, Fin.sum_univ_three]
    rfl

/-- The four parts of a store's residual sum to it. -/
theorem valueEntry_sum_store (shape : ValueShape .store) (w : ValueWitness F128) (g i : ℕ) :
    ∑ c : Fin (3 + 1), valueEntry shape w c g i = w.residual shape g i := by
  change ∑ c : Fin 4, valueEntry shape w c g i = _
  rw [Fin.sum_univ_four, ValueWitness.residual]
  conv_rhs => rw [add_comm]
  congr 1
  · simp only [valueEntry, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceIte]
    cases shape.census.unrank g with
    | none => simp only [add_zero]
    | some p =>
      obtain ⟨h, k⟩ := p
      dsimp only
      rw [forward_eq_sum, Fin.sum_univ_three]
      rfl

/-- **Every point of the cube is a rank and an output bit**: a statement on the low `m` bits and
the high `k` bits of every point of the cube of `m + k` coordinates is a statement on every
rank below $2^m$ and every bit below $2^k$. -/
theorem forall_slice_iff {m k : ℕ} (P : ℕ → ℕ → Prop) :
    (∀ x : Fin (2 ^ (m + k)), P (Tables.slice x 0 m) (Tables.slice x m k)) ↔
      ∀ g < 2 ^ m, ∀ i < 2 ^ k, P g i := by
  refine ⟨fun h g hg i hi => ?_, fun h x => h _ (Fin.isLt _) _ (Fin.isLt _)⟩
  have bound : g + 2 ^ m * i < 2 ^ (m + k) := by
    have := Nat.mul_le_mul_left (2 ^ m) (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at this
    rw [pow_add]
    omega
  have := h ⟨g + 2 ^ m * i, bound⟩
  simp only [Tables.slice, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hg, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hg,
    zero_add, Nat.mod_eq_of_lt hi] at this
  exact this

/-! ## The tables of the admitted instance -/

variable (adm : ZicclsmAdmitted) {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **The trace sources of a family**, by cycle and bit: bit `z` at cycle `j` of `RdOut`
$= \mathrm{RdPre} + \mathrm{Inc}$ for a load and of `RdPreValue` for a store, zero off the
trace.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::trace_source` (lines 143-149) -/
def straddleSource (family : Family) (j z : ℕ) : F128 :=
  if h : j < 2 ^ adm.layout.logT ∧ z < 64 then
    Tables.rdPre adm.widths (bitsField (bitsOf d)) adm.pub ⟨z, h.2⟩ ⟨j, h.1⟩ +
      if family = .load then Tables.incTable (bitsField (bitsOf d)) ⟨z, h.2⟩ ⟨j, h.1⟩ else 0
  else 0

/-- **The old words of a family's ranks**: bit `z` of the RAM word $A + \ell$ of rank `g`
before its cycle, on the RAM history with the record increments of the decoded rows; zero off
the RAM or the trace. Rust gathers them as `SourceId::RamPre`
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:236-241`). -/
def straddleOldWords (family : Family) (g lane z : ℕ) : F128 :=
  if h : (adm.straddleRowsOf view d family g).baseWord + lane < 2 ^ adm.layout.logKRam ∧ z < 64 ∧
      (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT then
    zicclsmRamVal adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d)) ⟨_, h.1⟩
      ⟨z, h.2.1⟩ ⟨_, h.2.2⟩
  else 0

/-- **The committed increment of a family**: bit `i` of rank `g` is the committed cell of local
cell `i` of segment 0, of $2^7$ cells per record. For a store segment 0 is the increment.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::delta_claim` (lines 258-279) -/
def straddleCommitted (family : Family) (g i : ℕ) : F128 :=
  view.cellValue d (recordCell (adm.placement.rects family) (adm.ranks family) 0 7 g i)

/-- **What the value identity of a family reads** at committed data `d`: the decoded cycles as
record pointers, the trace sources `straddleSource`, the old words `straddleOldWords` and the
committed increment `straddleCommitted`, at every view. -/
def straddleWitness (family : Family) : ValueWitness F128 where
  pointer g := (adm.straddleRowsOf view d family g).cycle
  sources _ := straddleSource adm bitsOf d family
  oldWords := straddleOldWords adm view bitsOf d family
  committed _ := straddleCommitted adm view d family

/-- **The load family's field tables** at record dimension `m`: $T_c$ at the point of rank `g`
and output bit `i` is part `c` of the residual. -/
def loadValueTables (m : ℕ) (d : O.Data) (c : Fin (3 + 0)) (x : Fin (2 ^ (m + 6))) : F128 :=
  valueEntry ((adm.table .load (adm.straddleRowsOf view d .load)).valueShape 0)
    (straddleWitness adm view bitsOf d .load) c (Tables.slice x 0 m) (Tables.slice x m 6)

/-- **The store family's field tables** at record dimension `m`: $T_c$ at the point of rank `g`
and output bit `i` is part `c` of the residual, $T_3$ the committed increment. -/
def storeValueTables (m : ℕ) (d : O.Data) (c : Fin (3 + 1)) (x : Fin (2 ^ (m + 7))) : F128 :=
  valueEntry ((adm.table .store (adm.straddleRowsOf view d .store)).valueShape 0)
    (straddleWitness adm view bitsOf d .store) c (Tables.slice x 0 m) (Tables.slice x m 7)

/-- **The records' value identity of a family**: the bit equation of every rank below $2^m$ and
every output bit vanishes against the data that `straddleWitness` reads. This is the statement
of `Piop.Straddle.ValueHolds` for the decoded table and this witness.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`
(lines 178-255) -/
def RecordsValueHold (family : Family) : Prop :=
  ∀ g < 2 ^ (adm.table family (adm.straddleRowsOf view d family)).logRecords,
    ∀ i < family.outputWidth, (straddleWitness adm view bitsOf d family).residual
      ((adm.table family (adm.straddleRowsOf view d family)).valueShape 0) g i = 0

/-- **The records' value identity of every declared family**: the input claim of the value bind
that the admitted instance's `ZicclsmPre` does not state. -/
def StraddleValueHolds : Prop :=
  ∀ family m, adm.occupancy.records family = some m → RecordsValueHold adm view bitsOf d family

variable {adm} in
/-- **The load tables' value identity is the load records' value identity.** -/
theorem valueHolds_load_iff {m : ℕ} (hm : adm.occupancy.load = some m) :
    ValueHolds (loadValueTables adm view bitsOf m) d ↔
      RecordsValueHold adm view bitsOf d .load := by
  have logRecords : (adm.table .load (adm.straddleRowsOf view d .load)).logRecords = m := by
    change (adm.occupancy.load).getD 0 = m
    rw [hm, Option.getD_some]
  unfold ValueHolds RecordsValueHold
  simp only [loadValueTables, valueEntry_sum_load]
  rw [forall_slice_iff (fun g i => (straddleWitness adm view bitsOf d .load).residual
    ((adm.table .load (adm.straddleRowsOf view d .load)).valueShape 0) g i = 0), logRecords]
  rfl

variable {adm} in
/-- **The store tables' value identity is the store records' value identity.** -/
theorem valueHolds_store_iff {m : ℕ} (hm : adm.occupancy.store = some m) :
    ValueHolds (storeValueTables adm view bitsOf m) d ↔
      RecordsValueHold adm view bitsOf d .store := by
  have logRecords : (adm.table .store (adm.straddleRowsOf view d .store)).logRecords = m := by
    change (adm.occupancy.store).getD 0 = m
    rw [hm, Option.getD_some]
  unfold ValueHolds RecordsValueHold
  simp only [storeValueTables, valueEntry_sum_store]
  rw [forall_slice_iff (fun g i => (straddleWitness adm view bitsOf d .store).residual
    ((adm.table .store (adm.straddleRowsOf view d .store)).valueShape 0) g i = 0), logRecords]
  rfl

/-- **The value bind's input identity is the records' value identity**: the value identity of
the declared families' tables `loadValueTables`, `storeValueTables` is `StraddleValueHolds`. -/
theorem straddleValuesHold_iff :
    StraddleValuesHold (loadValueTables adm view bitsOf) (storeValueTables adm view bitsOf)
      adm.occupancy d ↔ StraddleValueHolds adm view bitsOf d := by
  refine ⟨fun h family m hm => ?_, fun h => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
  · cases family with
    | load => exact (valueHolds_load_iff view bitsOf d hm).mp (h.1 m hm)
    | store => exact (valueHolds_store_iff view bitsOf d hm).mp (h.2 m hm)
  · exact (valueHolds_load_iff view bitsOf d hm).mpr (h .load m hm)
  · exact (valueHolds_store_iff view bitsOf d hm).mpr (h .store m hm)

/-! ## The store's increment claim -/

/-- **The cell weight of the store's increment claim** at the point `z = u ‖ θ`: the indicator
that committed cell `(j, w)` holds bit `i` of a physical rank `g < R`, read at `u` in `g` and at
`θ` in `i`. Rust reads the record pieces of segment 0 under the window $\mathrm{eq}(\theta, \cdot)$.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::delta_claim` (lines 258-279) -/
def storeDeltaWeight (m : ℕ) (z : Fin (m + 7) → F128) (j : Fin (2 ^ adm.layout.logT))
    (w : Fin (256 * 2 ^ view.logCommittedSheets)) : F128 :=
  mleAt (fun k => z (Fin.castAdd 7 k)) fun g => mleAt (fun k => z (Fin.natAdd m k)) fun i =>
    if (g : ℕ) < adm.ranks .store ∧ view.cellIndex
        (recordCell (adm.placement.rects .store) (adm.ranks .store) 0 7 g i) = some (j, w)
    then 1 else 0

/-- **The store's increment claim** for `reduce.cycles`: the weight `storeDeltaWeight` at the
point `z` and the claimed value `v`.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::delta_claim` (lines 258-279) -/
def storeDeltaClaim (m : ℕ) (z : Fin (m + 7) → F128) (v : F128) : TensorClaim view :=
  ⟨storeDeltaWeight adm view m z, v⟩

/-- The increment table at rank `g` and bit `i` is the committed cells weighted by the
indicator of the rank's cell. -/
private theorem storeEntry_eq_sum (m : ℕ) (g : Fin (2 ^ m)) (i : Fin (2 ^ 7)) :
    valueEntry ((adm.table .store (adm.straddleRowsOf view d .store)).valueShape 0)
        (straddleWitness adm view bitsOf d .store) 3 g i =
      ∑ j, ∑ w, (if (g : ℕ) < adm.ranks .store ∧ view.cellIndex
          (recordCell (adm.placement.rects .store) (adm.ranks .store) 0 7 g i) = some (j, w)
        then 1 else 0) * view.cells d j w := by
  simp only [valueEntry, Nat.reduceLT, ↓reduceIte, true_and, Straddle.Table.valueShape,
    ZicclsmAdmitted.table]
  by_cases hg : (g : ℕ) < adm.ranks .store
  · simp only [hg, ↓reduceIte, true_and]
    exact view.cellValue_eq_sum d _
  · simp only [hg, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]

/-- **The increment field is a tensor claim**: the reading of the store's increment table at
`z` is the sum over the committed cells of `storeDeltaWeight` times the cell. -/
theorem storeDelta_tensor (m : ℕ) (z : Fin (m + 7) → F128) :
    ∑ j, ∑ w, storeDeltaWeight adm view m z j w * view.cells d j w =
      mleAt z (storeValueTables adm view bitsOf m d 3) := by
  have table : storeValueTables adm view bitsOf m d 3 = fun x : Fin (2 ^ (m + 7)) => valueEntry
      ((adm.table .store (adm.straddleRowsOf view d .store)).valueShape 0)
      (straddleWitness adm view bitsOf d .store) 3 (Tables.slice x 0 m) (Tables.slice x m 7) :=
    rfl
  rw [table]
  conv_rhs => rw [← Fin.append_castAdd_natAdd (f := z)]
  rw [mleAt_append_slice (fun k => z (Fin.castAdd 7 k)) (fun k => z (Fin.natAdd m k)) fun g i =>
    valueEntry ((adm.table .store (adm.straddleRowsOf view d .store)).valueShape 0)
      (straddleWitness adm view bitsOf d .store) 3 g i]
  simp only [storeEntry_eq_sum, mleAt_sum, mleAt_mul_const, storeDeltaWeight]

/-- **The store's output claim is a true tensor claim**: when the increment field `v` is the
increment table's reading at `z`, the claim `storeDeltaClaim m z v` holds in the form
`reduce.cycles` takes it. -/
theorem storeDeltaClaim_holds (m : ℕ) (z : Fin (m + 7) → F128) (v : F128)
    (h : v = mleAt z (storeValueTables adm view bitsOf m d 3)) :
    (storeDeltaClaim adm view m z v).value =
      ∑ j, ∑ w, (storeDeltaClaim adm view m z v).weight j w * view.cells d j w :=
  h.trans (storeDelta_tensor adm view bitsOf d m z).symm

end Zicclsm

end BinaryJoltQed.Piop.Stages
