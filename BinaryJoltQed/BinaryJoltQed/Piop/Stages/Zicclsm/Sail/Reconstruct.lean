import BinaryJoltQed.Constraints.Run.Proofs.Scan
import BinaryJoltQed.Piop.Straddle.Projection

/-!
# The crossing scan and the reconstructed straddle records

A mask-2 proof commits each crossing record of a live rank as its projection: the cycle pointer,
the base pointer and, for a store, the 128-bit increment $\Delta$ of both words. The class of the
record is public, the class of the tile that holds its rank. No old word and no store source is
committed. The extractor therefore rebuilds the semantic records itself.

It first runs the RAM scan of committed increments (`Crossing.scanWord`): before cycle $j + 1$,
RAM is RAM before $j$ with the native increment of $j$ at the word its RAM chunks select, when
its row stores, and with the committed $\Delta$ of every store row naming $j$ at its base word
and the next word. A word before cycle $j$ depends only on rows of strictly earlier cycles
(`Crossing.scanWord_filter`). A crossing row then becomes a semantic record
(`Crossing.reconstruct`) whose old words are the scan before the row's cycle and whose store
source is the cycle's `RdPreValue`. The record depends on no row of its own cycle or later, so it
never depends on its own $\Delta$ (`Crossing.reconstruct_filter`).

On one-hot chunks the scan is the committed RAM history: the native history plus the committed
increments of every earlier cycle, bit by bit (`Crossing.history_eq_scanWord`). So the old words
and source of a reconstructed record are the memory equalities of `StraddleRecord.Agrees` read
from the committed history, with no premise about the row
(`Crossing.reconstruct_agrees_history`). When every committed store $\Delta$ is the increment of
its reconstructed record (`Crossing.DeltasMatch`, which the crossing value check establishes),
the committed updates are the record updates of the reconstructed records
(`Crossing.increment_eq_of_deltasMatch`), and the scan is the record-aware scan `Run.scanRam` of
those records (`Crossing.scanWord_eq_of_deltasMatch`). The whole-run lemmas over semantic records
then apply.

The definitions are on the row type `StraddlePair × Projected` of the decoded family tables
(`Piop.Straddle.Table.live`), with no port record in between.

## Main definitions

* `Crossing.rowWrite`, `Crossing.delta`, `Crossing.increment`: the committed update of a row,
  of every row naming a cycle, and the same sum as a field table.
* `Crossing.scanWord`: RAM before a cycle under the native and committed updates.
* `Crossing.rdPreAt`, `Crossing.reconstruct`, `Crossing.records`: the semantic records.
* `Crossing.RowsStraddle`, `Crossing.DeltasMatch`: every class straddles, and every committed
  store $\Delta$ is the reconstructed increment.

## Main statements

* `Crossing.scanWord_filter`, `Crossing.reconstruct_filter`: the scan before a cycle and the
  record of a row read only rows of earlier cycles.
* `Crossing.reconstruct_project`: reconstruction inverts the projection.
* `Crossing.history_eq_scanWord`, `Crossing.reconstruct_agrees_history`: the scan is the
  committed history, and the reconstructed old words and source agree with it.
* `Crossing.increment_eq_of_deltasMatch`, `Crossing.scanWord_eq_of_deltasMatch`: under
  `DeltasMatch` the committed updates and the scan are those of the reconstructed records.
* `Crossing.records_map`: the records keep the class, cycle and base word of their rows.

## References

* `crates/binary-jolt-prover/src/plane/replay.rs:181-210`: the replay applies the native
  increment, then each port's $\Delta$ at its word.
* `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words`
  (lines 49-59): lane $\ell$ of $\Delta$ is the increment of word $A + \ell$.
-/

namespace BinaryJoltQed.Piop.Stages.Crossing

open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (straddles)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Projected deltaPair)
open BinaryJoltQed.Protocol (boolTable wordOf)
open BinaryJoltQed.Protocol.Layout (ChunkWidths constraintChunks ramIndex)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode wordBit)
open BinaryJoltQed.Constraints.Run (storesAt incWord)
open BinaryJoltQed.Run.Sound (ramAt ramAt_zero ramAt_succ sum_prefix_succ)

/-! ## The committed updates -/

/-- **The committed update of a crossing row at RAM word `k`**: for a store class, lane 0 of the
row's $\Delta$ at its base word $A$ and lane 1 at $A + 1$, zero when the row holds no $\Delta$;
for a load class, nothing. A load's $\Delta$ field never enters.
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction/straddle.rs::StraddlePort::delta`
(lines 21-27), `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words`
(lines 49-59) -/
def rowWrite (row : StraddlePair × Projected) (k : ℕ) : Word :=
  if row.1.kind.isStore then
    if k = row.2.baseWord then (row.2.delta.getD 0).extractLsb' 0 64
    else if k = row.2.baseWord + 1 then (row.2.delta.getD 0).extractLsb' 64 64
    else 0
  else 0

/-- **The committed update of RAM word `k` at `cycle`**: the XOR of the updates of every row
naming `cycle`.
`crates/binary-jolt-prover/src/plane/replay.rs:205-209` -/
def delta (rows : List (StraddlePair × Projected)) (cycle k : ℕ) : Word :=
  ((rows.filter fun row => row.2.cycle == cycle).map fun row => rowWrite row k).foldl (· ^^^ ·) 0

/-- Bit `bit` of the committed update of RAM word `word` at `cycle`, as a field table: the sum of
that bit over every row naming the cycle. This is the port share that the RAM value check adds to
the native increment.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-311`: the value check adds
the port write shares to the native increment. -/
def increment {R : Type*} [CommRing R] {T : ℕ} (widths : ChunkWidths)
    (rows : List (StraddlePair × Projected)) (word : Fin (2 ^ logKRam widths)) (bit : Fin 64)
    (cycle : Fin T) : R :=
  ((rows.filter fun row => row.2.cycle == cycle.val).map fun row =>
    Protocol.Tables.ofBool ((rowWrite row word.val).getLsbD bit.val)).sum

/-- In characteristic two the field table of the committed update is the embedded bit of the
XOR, `Crossing.delta`. -/
theorem increment_eq (R : Type) [CommRing R] [CharP R 2] {T : ℕ} (widths : ChunkWidths)
    (rows : List (StraddlePair × Projected)) (k : Fin (2 ^ logKRam widths)) (i : Fin 64)
    (j : Fin T) :
    increment (R := R) widths rows k i j =
      Protocol.Tables.ofBool ((delta rows j.val k.val).getLsbD i.val) := by
  unfold delta
  rw [Constraints.Run.xor_fold_bit, List.map_map]
  simp [increment, Function.comp_def, Protocol.Tables.ofBool]

/-! ## The scan of committed updates -/

section Scan

variable {T : ℕ} (boolBits : Fin T → Fin 256 → Bool) (widths : ChunkWidths)
  (pub : PublicRows (logKRam widths) (logKBytecode widths)) (rows : List (StraddlePair × Projected))

/-- **RAM word `k` before cycle `j`** of the crossing scan: the public initial RAM at `j = 0`,
zero past the window; before `j + 1`, the word before `j`, XOR the native increment when cycle
`j` stores to word `k`, XOR the committed update of every row naming `j` (`Crossing.delta`).
Past the trace the words stay. Words are indexed by `ℕ`, because the second word of a record
may lie past the window.
`crates/binary-jolt-prover/src/plane/replay.rs:181-210` -/
def scanWord : ℕ → ℕ → Word
  | 0 => fun k => if h : k < 2 ^ logKRam widths then pub.initialRam ⟨k, h⟩ else 0
  | j + 1 => fun k =>
    if h : j < T then
      scanWord j k ^^^
        (if storesAt boolBits widths pub ⟨j, h⟩ = true ∧ ramIndex widths (boolBits ⟨j, h⟩) = k
          then incWord boolBits ⟨j, h⟩ else 0) ^^^
        delta rows j k
    else scanWord j k

/-- The update at `cycle` is the same when only rows satisfying `keep` stay, if every row naming
`cycle` satisfies it. -/
theorem delta_filter (keep : StraddlePair × Projected → Bool) (cycle k : ℕ)
    (kept : ∀ row ∈ rows, row.2.cycle = cycle → keep row = true) :
    delta (rows.filter keep) cycle k = delta rows cycle k := by
  unfold delta
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro row mem
  by_cases e : row.2.cycle = cycle
  · simp [e, kept row mem e]
  · simp [e]

/-- The scan before `j` is the same when only the rows of cycles below any `n ≥ j` are kept. -/
private theorem scanWord_filter_of_le (n : ℕ) :
    ∀ j ≤ n, scanWord boolBits widths pub rows j =
      scanWord boolBits widths pub (rows.filter fun row => row.2.cycle < n) j
  | 0, _ => rfl
  | j + 1, h => by
    funext k
    have ih := scanWord_filter_of_le n j (Nat.le_of_succ_le h)
    have keep := delta_filter rows (fun row => row.2.cycle < n) j k fun row _ e => by
      simp only [e, decide_eq_true_eq]; omega
    simp only [scanWord, ih, keep]

/-- **The scan reads only earlier rows**: RAM before cycle `j` is the same when only the rows of
cycles below `j` are kept.
`crates/binary-jolt-prover/src/plane/replay.rs:181-210` -/
theorem scanWord_filter (j : ℕ) :
    scanWord boolBits widths pub rows j =
      scanWord boolBits widths pub (rows.filter fun row => row.2.cycle < j) j :=
  scanWord_filter_of_le boolBits widths pub rows j j le_rfl

/-- **The committed RAM history** $\mathrm{RamVal}[k,i,j]$: the native history plus, for every
earlier cycle $\ell < j$, bit `i` of the committed update of word `k` at $\ell$.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-311`: the value check adds
the port write shares to the native increment. -/
def ramVal {R : Type*} [CommRing R] (bits : Fin T → Fin 256 → R) (k : Fin (2 ^ logKRam widths))
    (i : Fin 64) (j : Fin T) : R :=
  Protocol.Tables.ramVal widths bits pub k i j +
    ∑ l : Fin T, (if l < j then 1 else 0) * increment widths rows k i l

/-- At each prefix the native history and the committed updates sum to the scanned bit. -/
private theorem scan_bits
    (hot : ∀ j, ∀ c ∈ constraintChunks widths, Protocol.Tables.OneHot (boolBits j) c.1 c.2)
    (k : Fin (2 ^ logKRam widths)) (i : Fin 64) (n : ℕ) (hn : n ≤ T) :
    ramAt widths (boolTable boolBits) pub k i n +
      (∑ l : Fin T, (if l.val < n then 1 else 0) * increment widths rows k i l) =
        wordBit (scanWord boolBits widths pub rows n k.val) i := by
  induction n with
  | zero => simp [ramAt_zero, scanWord, Protocol.Tables.initialRam, k.isLt]
  | succ n ih =>
    have lt : n < T := hn
    let j : Fin T := ⟨n, lt⟩
    obtain ⟨hk, fetch⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := ZMod 2) widths
      boolBits j (fun c hc => hot j c (by simp [constraintChunks, hc]))
    have store : Protocol.Tables.store widths (boolTable boolBits) pub j =
        Protocol.Tables.ofBool (storesAt boolBits widths pub j) := by
      unfold Protocol.Tables.store storesAt
      rw [dite_eq_left hk]
      exact fetch _
    have sel : Protocol.Tables.ramRa widths (boolTable boolBits) k j =
        if k.val = ramIndex widths (boolBits j) then 1 else 0 :=
      Protocol.Tables.ramRa_oneHot widths boolBits j
        (fun c hc => hot j c (by simp [constraintChunks, hc])) k
    have inc : Protocol.Tables.incTable (boolTable boolBits) i j =
        Protocol.Tables.ofBool ((incWord boolBits j).getLsbD i) := by
      rw [Constraints.Run.incWord_eq boolBits widths, Protocol.laneParts,
        Protocol.getLsbD_boolWord]
      exact Protocol.Tables.column_ofBool boolBits j _
    rw [ramAt_succ _ _ _ _ _ _ lt, sum_prefix_succ, dite_eq_left lt, add_add_add_comm,
      ih lt.le, store, sel, inc, increment_eq (ZMod 2)]
    simp only [scanWord, dite_eq_left lt]
    simp only [wordBit, BitVec.getLsbD_xor, Protocol.Tables.ofBool_xor, add_assoc]
    by_cases he : k.val = ramIndex widths (boolBits j) <;>
      cases hs : storesAt boolBits widths pub j <;>
      simp [Protocol.Tables.ofBool, show (⟨n, lt⟩ : Fin T) = j from rfl, he,
        show (ramIndex widths (boolBits j) = k.val) ↔ k.val = ramIndex widths (boolBits j) from
          eq_comm]

/-- **The scan is the committed RAM history**: on one-hot chunks, the word of `Crossing.ramVal`
before each cycle is `Crossing.scanWord`. This holds for every list of rows.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-311`: the value check adds
the port write shares to the native increment. -/
theorem history_eq_scanWord
    (hot : ∀ j, ∀ c ∈ constraintChunks widths, Protocol.Tables.OneHot (boolBits j) c.1 c.2)
    (k : Fin (2 ^ logKRam widths)) (j : Fin T) :
    wordOf (fun i => ramVal widths pub rows (boolTable boolBits) k i j) =
      scanWord boolBits widths pub rows j.val k.val := by
  apply Run.Sound.wordOf_eq_of_bits
  intro i
  rw [ramVal, Run.Sound.ramVal_eq_ramAt]
  exact scan_bits boolBits widths pub rows hot k i j.val j.isLt.le

end Scan

/-! ## The reconstructed records -/

section Records

variable {T : ℕ} (boolBits : Fin T → Fin 256 → Bool) (widths : ChunkWidths)
  (pub : PublicRows (logKRam widths) (logKBytecode widths)) (rows : List (StraddlePair × Projected))

/-- The `RdPreValue` of cycle `cycle` read from the table, and zero past the trace. A store
record's source is this word.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` (lines 179-196) -/
def rdPreAt (cycle : ℕ) : Word :=
  if h : cycle < T then (Protocol.laneBase boolBits widths pub ⟨cycle, h⟩).rdPreValue else 0

/-- **The semantic record of a crossing row**, when its class straddles: the row's cycle, class
and base word, the old words that the scan gives before the cycle at the base word and the next
word, and for a store the cycle's `RdPreValue` as source. A load gets source zero, as its
committed part has (`StraddleRecord.committed`). Nothing about the row is assumed.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs`
(lines 142-146) -/
def reconstruct (row : StraddlePair × Projected) : Option StraddleRecord :=
  if h : straddles row.1.kind.width row.1.offset = true then
    let scan := scanWord boolBits widths pub rows row.2.cycle
    some (row.2.lift row.1 h (scan row.2.baseWord) (scan (row.2.baseWord + 1))
      (if row.1.kind.isStore then rdPreAt boolBits widths pub row.2.cycle else 0))
  else none

/-- The semantic records of the rows whose class straddles, in row order. -/
def records : List StraddleRecord :=
  rows.filterMap (reconstruct boolBits widths pub rows)

/-- Every row's class straddles, as every class of a family does.
`crates/binary-jolt-arith/src/straddle.rs::Family::pairs` -/
def RowsStraddle : Prop :=
  ∀ row ∈ rows, straddles row.1.kind.width row.1.offset = true

/-- **The committed increments are the reconstructed ones**: every store row's committed
$\Delta$, zero when absent, is the increment of both lanes of its reconstructed record. The
crossing value check establishes this equation bit by bit on the RAM words it reads before each
cycle. A load row is not constrained: its $\Delta$ field enters neither its update nor the value
check.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` (lines 179-196),
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words`
(lines 49-59) -/
def DeltasMatch : Prop :=
  ∀ row ∈ rows, row.1.kind.isStore = true → ∀ record,
    reconstruct boolBits widths pub rows row = some record → row.2.delta.getD 0 = deltaPair record

/-- Every row whose class straddles has a reconstructed record. -/
theorem reconstruct_isSome (straddling : RowsStraddle rows) (row : StraddlePair × Projected)
    (hrow : row ∈ rows) : (reconstruct boolBits widths pub rows row).isSome := by
  simp [reconstruct, straddling row hrow]

/-- A reconstructed record keeps the cycle, class and base word of its row. -/
theorem reconstruct_fields {row : StraddlePair × Projected} {record : StraddleRecord}
    (h : reconstruct boolBits widths pub rows row = some record) :
    record.cycle = row.2.cycle ∧ record.pair = row.1 ∧ record.baseWord = row.2.baseWord := by
  unfold reconstruct at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- **Reconstruction is not circular**: the record of a row is the same when only the rows of
strictly earlier cycles are kept. It depends neither on the row's own $\Delta$ nor on any row of
its cycle or later. -/
theorem reconstruct_filter (row : StraddlePair × Projected) :
    reconstruct boolBits widths pub rows row =
      reconstruct boolBits widths pub (rows.filter fun other => other.2.cycle < row.2.cycle)
        row := by
  unfold reconstruct
  rw [scanWord_filter boolBits widths pub rows row.2.cycle]

/-- **Reconstruction inverts the projection**: if a semantic record's old words are the scan
before its cycle and, for a store, its source is the cycle's `RdPreValue`, then the row of its
public class and its projection reconstructs to its committed part.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::straddle_record` (lines 738-753) -/
theorem reconstruct_project (family : Piop.Straddle.Family) (record : StraddleRecord)
    (oldLow : record.oldLow = scanWord boolBits widths pub rows record.cycle record.baseWord)
    (oldHigh :
      record.oldHigh = scanWord boolBits widths pub rows record.cycle (record.baseWord + 1))
    (source : record.kind.isStore = true →
      record.source = rdPreAt boolBits widths pub record.cycle) :
    reconstruct boolBits widths pub rows (record.pair, Piop.Straddle.project family record) =
      some record.committed := by
  unfold reconstruct
  split
  · change some { record with
      oldLow := scanWord boolBits widths pub rows record.cycle record.baseWord
      oldHigh := scanWord boolBits widths pub rows record.cycle (record.baseWord + 1)
      source := if record.kind.isStore then rdPreAt boolBits widths pub record.cycle else 0 } =
      some record.committed
    rw [← oldLow, ← oldHigh, StraddleRecord.committed]
    by_cases store : record.kind.isStore = true
    · simp only [ite_eq_left store, ← source store]
    · simp only [ite_eq_right store]
  · rename_i h
    exact (h record.straddling).elim

/-- **Reconstructed records agree with the committed history**: on one-hot chunks, the old words
of a reconstructed record are the words of `Crossing.ramVal` before its cycle at the base word
and the next word, and a store's source is the cycle's `RdPreValue`. No premise about the row is
needed: these are the memory equalities of `StraddleRecord.Agrees` on the committed history.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` (lines 179-196) -/
theorem reconstruct_agrees_history
    (hot : ∀ j, ∀ c ∈ constraintChunks widths, Protocol.Tables.OneHot (boolBits j) c.1 c.2)
    (row : StraddlePair × Projected) (record : StraddleRecord)
    (h : reconstruct boolBits widths pub rows row = some record) (j : Fin T)
    (hj : record.cycle = j.val) :
    (∀ k : Fin (2 ^ logKRam widths), k.val = record.baseWord →
      wordOf (fun i => ramVal widths pub rows (boolTable boolBits) k i j) = record.oldLow) ∧
    (∀ k : Fin (2 ^ logKRam widths), k.val = record.baseWord + 1 →
      wordOf (fun i => ramVal widths pub rows (boolTable boolBits) k i j) = record.oldHigh) ∧
    (record.kind.isStore = true →
      record.source = (Protocol.laneBase boolBits widths pub j).rdPreValue) := by
  unfold reconstruct at h
  split at h
  · cases Option.some.inj h
    change row.2.cycle = j.val at hj
    have history := history_eq_scanWord boolBits widths pub rows hot
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun store => ?_⟩
    · exact (history k j).trans (by simp only [hk, ← hj, Piop.Straddle.Projected.lift])
    · exact (history k j).trans (by simp only [hk, ← hj, Piop.Straddle.Projected.lift])
    · change row.1.kind.isStore = true at store
      simp only [Piop.Straddle.Projected.lift, ite_eq_left store, hj, rdPreAt,
        dite_eq_left j.isLt, Fin.eta]
  · contradiction

/-- A store row's update is the update of its record, when the row's $\Delta$ is the record's
increment. A load row and a load record both update nothing. -/
theorem rowWrite_eq_delta (row : StraddlePair × Projected) (record : StraddleRecord)
    (kind : row.1.kind = record.kind) (base : row.2.baseWord = record.baseWord)
    (lanes : row.1.kind.isStore = true → row.2.delta.getD 0 = deltaPair record)
    {memorySize : ℕ} (index : Fin memorySize) :
    rowWrite row index.val = record.delta index := by
  unfold rowWrite StraddleRecord.delta StraddleRecord.applyIncrements
  rw [base]
  cases store : record.kind.isStore with
  | false => simp [StraddleRecord.increment, store, kind]
  | true =>
    have rowStore : row.1.kind.isStore = true := by rw [kind]; exact store
    rw [ite_eq_left rowStore, lanes rowStore, deltaPair,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
    simp only [show (0 : Word) = 0#64 from rfl, BitVec.zero_xor]

private theorem map_recordsAt (straddling : RowsStraddle rows) {α : Type*} (cycle : ℕ)
    (f : StraddlePair × Projected → α) (g : StraddleRecord → α)
    (same : ∀ row ∈ rows, ∀ record, reconstruct boolBits widths pub rows row = some record →
      f row = g record) :
    (rows.filter fun row => row.2.cycle == cycle).map f =
      (StraddleRecord.recordsAt (records boolBits widths pub rows) cycle).map g := by
  unfold StraddleRecord.recordsAt records
  simp only [← List.filterMap_eq_map, List.filterMap_filter, List.filterMap_filterMap]
  apply List.filterMap_congr
  intro row hr
  obtain ⟨record, h⟩ : ∃ record, reconstruct boolBits widths pub rows row = some record := by
    rw [reconstruct, dite_eq_left (straddling row hr)]
    exact ⟨_, rfl⟩
  simp only [h, Option.bind_some, (reconstruct_fields boolBits widths pub rows h).1,
    Function.comp_apply, same row hr record h]

/-- Under `DeltasMatch`, each row's update is its reconstructed record's update. -/
private theorem same_of_deltasMatch (deltas : DeltasMatch boolBits widths pub rows)
    {memorySize : ℕ} (index : Fin memorySize) (row : StraddlePair × Projected) (hr : row ∈ rows)
    (record : StraddleRecord) (h : reconstruct boolBits widths pub rows row = some record) :
    rowWrite row index.val = record.delta index := by
  obtain ⟨_, pair, base⟩ := reconstruct_fields boolBits widths pub rows h
  exact rowWrite_eq_delta row record (congrArg StraddlePair.kind pair).symm base.symm
    (fun store => deltas row hr store record h) index

/-- **The committed update is the reconstructed one**: when every class straddles and every
committed store $\Delta$ is the reconstructed increment, the committed update of every cycle and
word is `Run.recordDelta` of the reconstructed records. -/
theorem delta_eq_of_deltasMatch (straddling : RowsStraddle rows)
    (deltas : DeltasMatch boolBits widths pub rows) {memorySize : ℕ} (cycle : ℕ)
    (index : Fin memorySize) :
    delta rows cycle index.val =
      Constraints.Run.recordDelta (records boolBits widths pub rows) cycle index := by
  unfold delta Constraints.Run.recordDelta
  rw [map_recordsAt boolBits widths pub rows straddling cycle _ (fun record => record.delta index)
    (same_of_deltasMatch boolBits widths pub rows deltas index)]

/-- **The committed update table is the reconstructed one**, bit by bit, under `RowsStraddle`
and `DeltasMatch`. -/
theorem increment_eq_of_deltasMatch (straddling : RowsStraddle rows)
    (deltas : DeltasMatch boolBits widths pub rows) {R : Type*} [CommRing R]
    (k : Fin (2 ^ logKRam widths)) (i : Fin 64) (j : Fin T) :
    increment (R := R) widths rows k i j =
      Constraints.Run.recordIncrement widths (records boolBits widths pub rows) k i j := by
  unfold increment Constraints.Run.recordIncrement
  apply congrArg List.sum
  apply map_recordsAt boolBits widths pub rows straddling
  intro row hr record h
  rw [same_of_deltasMatch boolBits widths pub rows deltas k row hr record h]

/-- **The committed history is the record-aware history** of the reconstructed records, for
every committed table `bits`, under `RowsStraddle` and `DeltasMatch`. -/
theorem ramVal_eq_of_deltasMatch (straddling : RowsStraddle rows)
    (deltas : DeltasMatch boolBits widths pub rows) {R : Type*} [CommRing R] [CharP R 2]
    (bits : Fin T → Fin 256 → R) :
    ramVal widths pub rows bits =
      Constraints.Run.ramVal widths bits (records boolBits widths pub rows) pub := by
  funext k i j
  simp only [ramVal, Constraints.Run.ramVal,
    increment_eq_of_deltasMatch boolBits widths pub rows straddling deltas]

/-- **The crossing scan is the record-aware scan** `Run.scanRam` of the reconstructed records,
under `RowsStraddle` and `DeltasMatch`. -/
theorem scanWord_eq_of_deltasMatch (straddling : RowsStraddle rows)
    (deltas : DeltasMatch boolBits widths pub rows) (j : ℕ) (k : Fin (2 ^ logKRam widths)) :
    scanWord boolBits widths pub rows j k.val =
      Constraints.Run.scanRam boolBits widths (records boolBits widths pub rows) pub j k := by
  induction j with
  | zero => simp [scanWord, Constraints.Run.scanRam, k.isLt]
  | succ j ih =>
    simp only [scanWord, Constraints.Run.scanRam, ih,
      delta_eq_of_deltasMatch boolBits widths pub rows straddling deltas]

/-- **The records keep their rows' public data**: when every class straddles, the reconstructed
records are the rows in order, with the same class, cycle and base word. -/
theorem records_map (straddling : RowsStraddle rows) :
    (records boolBits widths pub rows).map (fun record => (record.pair, record.cycle,
        record.baseWord)) =
      rows.map fun row => (row.1, row.2.cycle, row.2.baseWord) := by
  unfold records
  rw [List.map_filterMap, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro row hr
  obtain ⟨record, h⟩ : ∃ record, reconstruct boolBits widths pub rows row = some record := by
    rw [reconstruct, dite_eq_left (straddling row hr)]
    exact ⟨_, rfl⟩
  obtain ⟨cycle, pair, base⟩ := reconstruct_fields boolBits widths pub rows h
  simp only [h, Option.map_some, Function.comp_apply, cycle, pair, base]

end Records

end BinaryJoltQed.Piop.Stages.Crossing
