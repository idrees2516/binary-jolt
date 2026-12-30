import BinaryJoltQed.Piop.Stages.Zicclsm.LaneRows
import BinaryJoltQed.Constraints.Run.Proofs.Crossing
import BinaryJoltQed.Constraints.Run.Proofs.Statements
import BinaryJoltQed.Constraints.Run.Proofs.Stored

/-!
# The mask-2 routing identity at each cycle

`Constraints.Run.Routing.column` proves the routing identity for the sources of a record list.
The mask-2 sources read the decoded records through a `StraddleReading` instead: a count per
family and cycle, and an increment per RAM word, bit and cycle. No record list gives that
reading directly, since no straddle record changes bits 0-7 of RAM word 0. This file applies
`Routing.column` one cycle `j` at a time instead, with

* public rows whose initial RAM already holds the increments of the cycles before `j`
  (`withInitialRam`), so that the RAM history read at `j` is the reading's history; and
* at most one load and one store record at `j`, both with zero increment, which carry the
  parity of the two record counts (`crossingParityRecords`).

Only the cycle-`j` column of the routed witness is compared, so the records and RAM chosen for
`j` need not agree with those of other cycles. Rust routes the witness in
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-474).

## Main definitions

* `withInitialRam`: public rows with the initial RAM replaced.
* `crossingParityRecords`: zero-increment records at one cycle with given family parities.
* `zicclsmCycleRows`: the public rows of the routing argument at one cycle.
* `ZicclsmCyclesStored`: every cycle fetches a stored row.

## Main statements

* `zicclsmRoutedColumns_of_cycles`: `ZicclsmRoutedColumns` from Boolean counts and increments,
  one-hot chunks, a stored fetched row at every cycle and no crossing load without the load
  family.
* `zicclsmCyclesStored_of_pre`: every cycle fetches a stored row under `ZicclsmPre`, since the
  vanishing residual selects a valid row and a valid encoded row stores a bytecode row.
* `crossingBit_eq_counts`: the crossing bit at a cycle is the parity of the record counts.
* `crossingLoadsAdmitted_of_zicclsmPre`: without the load family no cycle fetches a crossing
  load, since a crossing cycle then carries a store record, whose kind the key link gives to the
  fetched row.
* `zicclsmRoutedColumns_of_pre`, `straddleCyclesQuiet_of_zicclsmPre`: the routing identity and
  the quiet straddling cycles under `ZicclsmPre` alone, and the four corollaries
  `portOverlapResidual_eq_zero_of_zicclsmPre`, `portOverlapValue_eq_zero_of_zicclsmPre` (which
  also take `reads : PortReadsAtRecords`), `writeCyclesDisjoint_of_zicclsmPre` and
  `combinedProtection_splits_of_zicclsmPre` (which also take `writes : PortWritesAtStores`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (ofBool ofBool_xor PublicRows logKRam logKBytecode)
open BinaryJoltQed.Rv64i (StraddleRecord)
open BinaryJoltQed.Bytecode (BytecodeRow)
open BinaryJoltQed.Verifier.Transcript (F128)
open Interactive (OracleBundle)

/-- The public rows `pub` with initial RAM `M` and every other field unchanged. -/
def withInitialRam {a b : ℕ} (pub : PublicRows a b) (M : Fin (2 ^ a) → BitVec 64) :
    PublicRows a b :=
  { pub with initialRam := M }

/-- A row stored in `pub` is stored in `withInitialRam pub M`: `StoresRow` reads no RAM. -/
theorem storesRow_withInitialRam {a b : ℕ} {cfg : Bytecode.Configuration} {pub : PublicRows a b}
    {M : Fin (2 ^ a) → BitVec 64} {k : Fin (2 ^ b)} {row : BytecodeRow}
    (h : Constraints.Run.StoresRow cfg pub k row) :
    Constraints.Run.StoresRow cfg (withInitialRam pub M) k row :=
  ⟨h.valid, h.variant, h.shiftKind, h.accessKind, h.keyKind, h.branch, h.store, h.rs1_lt,
    h.rs2_lt, h.rd_lt, h.rs1, h.rs2, h.rd, h.imm, h.pcImm⟩

/-- A straddle record at `cycle` with old words and source zero, so with zero increment: an
`SD` at offset 1 when `store`, an `LD` at offset 1 otherwise. -/
def crossingParityRecord (cycle : ℕ) (store : Bool) : StraddleRecord where
  cycle := cycle
  kind := if store then .SD else .LD
  offset := 1
  straddling := by cases store <;> decide
  baseWord := 0
  oldLow := 0
  oldHigh := 0
  source := 0

/-- One zero-increment load record at `cycle` when `load` and one store record when `store`. -/
def crossingParityRecords (cycle : ℕ) (load store : Bool) : List StraddleRecord :=
  (if load then [crossingParityRecord cycle false] else []) ++
    (if store then [crossingParityRecord cycle true] else [])

section Records

variable {R : Type*} [CommRing R] {T : ℕ}

/-- The family counts of `crossingParityRecords` at their cycle are the two given bits. -/
theorem familyCount_crossingParityRecords (j : Fin T) (load store isStore : Bool) :
    Constraints.Run.familyCount (R := R) (crossingParityRecords j.val load store) isStore j =
      ofBool (if isStore then store else load) := by
  cases load <;> cases store <;> cases isStore <;>
    simp [Constraints.Run.familyCount, crossingParityRecords, crossingParityRecord,
      StraddleRecord.recordsAt, ofBool, Bytecode.AccessKind.isStore]

/-- At every other cycle `crossingParityRecords` adds no increment. -/
theorem recordIncrement_crossingParityRecords {widths : Layout.ChunkWidths} (cycle : ℕ)
    (load store : Bool) (k : Fin (2 ^ logKRam widths)) (i : Fin 64) (l : Fin T)
    (h : l.val ≠ cycle) :
    Constraints.Run.recordIncrement (R := R) widths (crossingParityRecords cycle load store) k i l =
      0 := by
  have ne : (cycle == l.val) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
  cases load <;> cases store <;>
    simp [Constraints.Run.recordIncrement, crossingParityRecords, crossingParityRecord,
      StraddleRecord.recordsAt, ne]

end Records

/-- A finite sum of Boolean field elements is Boolean in characteristic two. -/
theorem sum_ofBool_exists {ι : Type*} (s : Finset ι) (f : ι → F128)
    (h : ∀ i, ∃ b, f i = ofBool b) : ∃ b, ∑ i ∈ s, f i = ofBool b := by
  classical
  refine Finset.induction_on s ⟨false, by simp [ofBool]⟩ ?_
  intro a s ha ih
  obtain ⟨b, hb⟩ := ih
  obtain ⟨c, hc⟩ := h a
  exact ⟨c ^^ b, by rw [Finset.sum_insert ha, hc, hb, ofBool_xor]⟩

/-- A row stored in `withInitialRam pub M` is stored in `pub`. -/
theorem storesRow_of_withInitialRam {a b : ℕ} {cfg : Bytecode.Configuration}
    {pub : PublicRows a b} {M : Fin (2 ^ a) → BitVec 64} {k : Fin (2 ^ b)} {row : BytecodeRow}
    (h : Constraints.Run.StoresRow cfg (withInitialRam pub M) k row) :
    Constraints.Run.StoresRow cfg pub k row :=
  ⟨h.valid, h.variant, h.shiftKind, h.accessKind, h.keyKind, h.branch, h.store, h.rs1_lt,
    h.rs2_lt, h.rd_lt, h.rs1, h.rs2, h.rd, h.imm, h.pcImm⟩

/-- Encoded rows stay encoded with any initial RAM: `RowsEncoded` reads no RAM. -/
theorem rowsEncoded_withInitialRam {a b : ℕ} {cfg : Bytecode.Configuration} {low : BitVec 64}
    {pub : PublicRows a b} {M : Fin (2 ^ a) → BitVec 64}
    (h : Configured.RowsEncoded cfg low pub) :
    Configured.RowsEncoded cfg low (withInitialRam pub M) :=
  ⟨h.invalid, h.kinds, h.registers, h.target, h.window⟩

variable {adm : ZicclsmAdmitted}

/-- The public rows of the routing argument at one cycle: initial RAM word `k` XORed with the
history bits `D k`, the record increments of the cycles before it. -/
def zicclsmCycleRows (adm : ZicclsmAdmitted)
    (D : Fin (2 ^ adm.layout.logKRam) → Fin 64 → Bool) :
    PublicRows adm.layout.logKRam adm.layout.logKBytecode :=
  withInitialRam adm.pub fun k => adm.pub.initialRam k ^^^ BitVec.ofFnLE (D k)

/-- With Boolean increments the RAM history that cycle `j` reads from the records is a table of
bits `D`. -/
theorem cycleHistory_exists {R : StraddleReading adm.layout}
    (incBit : ∀ k i j, ∃ b, R.increment k i j = ofBool b) (j : Fin (2 ^ adm.layout.logT)) :
    ∃ D : Fin (2 ^ adm.layout.logKRam) → Fin 64 → Bool, ∀ k i,
      (∑ l : Fin (2 ^ adm.layout.logT), (if l < j then (1 : F128) else 0) * R.increment k i l) =
        ofBool (D k i) := by
  have sumBit : ∀ k i, ∃ b, (∑ l : Fin (2 ^ adm.layout.logT),
      (if l < j then (1 : F128) else 0) * R.increment k i l) = ofBool b := by
    intro k i
    refine sum_ofBool_exists _ _ fun l => ?_
    split_ifs
    · simpa only [one_mul] using incBit k i l
    · exact ⟨false, by simp [ofBool]⟩
  choose D hD using sumBit
  exact ⟨D, hD⟩

/-- **The mask-2 routed witness at one cycle is a configured routed witness**: at cycle `j`, if
the record counts are the bits `bl`, `bs` and the RAM history is the table of bits `D`, the
mask-2 routed witness is the configured routed witness of `crossingParityRecords` on
`zicclsmCycleRows adm D`. -/
theorem zicclsmLaneWitness_cycle {bits : adm.layout.BitTable} {R : StraddleReading adm.layout}
    {j : Fin (2 ^ adm.layout.logT)} {bl bs : Bool}
    (hl : R.count .load j = ofBool bl) (hs : R.count .store j = ofBool bs)
    {D : Fin (2 ^ adm.layout.logKRam) → Fin 64 → Bool}
    (hD : ∀ k i, (∑ l : Fin (2 ^ adm.layout.logT),
      (if l < j then (1 : F128) else 0) * R.increment k i l) = ofBool (D k i))
    (c : Fin 448) :
    zicclsmLaneWitness adm bits R c j =
      Constraints.Run.routedWitness adm.widths (fun t y => ofBool (bits t y))
        (crossingParityRecords j.val bl bs) (zicclsmCycleRows adm D) (zicclsmRoutes adm) c j := by
  let pub' := zicclsmCycleRows adm D
  let rs := crossingParityRecords j.val bl bs
  let bits' : Fin (2 ^ adm.layout.logT) → Fin 256 → F128 := fun t y => ofBool (bits t y)
  have ram (k : Fin (2 ^ logKRam adm.widths)) (i : Fin 64) :
      zicclsmRamVal adm bits R k i j = Constraints.Run.ramVal adm.widths bits' rs pub' k i j := by
    have none (l : Fin (2 ^ adm.layout.logT)) : (if l < j then (1 : F128) else 0) *
        Constraints.Run.recordIncrement adm.widths rs k i l = 0 := by
      by_cases hlj : l < j
      · rw [recordIncrement_crossingParityRecords _ _ _ _ _ _ (Fin.val_ne_of_ne (ne_of_lt hlj)),
          mul_zero]
      · simp only [hlj, ↓reduceIte, zero_mul]
    have init : (Tables.initialRam adm.widths pub' k i : F128) =
        Tables.initialRam adm.widths adm.pub k i + ofBool (D k i) := by
      simp only [Tables.initialRam, Tables.wordBit, pub', zicclsmCycleRows, withInitialRam,
        BitVec.getLsbD_xor, BitVec.getLsbD_ofFnLE, Fin.is_lt, dite_true, ofBool_xor]
    simp only [zicclsmRamVal, Constraints.Run.ramVal, none, Finset.sum_const_zero, add_zero,
      Tables.ramVal, hD, init]
    rw [add_right_comm]
    rfl
  have src (r : Tables.LaneRouter)
      (s : Fin (2 ^ Constraints.Run.sourceBits zicclsmConfiguration.zicclsm r)) :
      zicclsmSource adm bits R r s j = Constraints.Run.source adm.widths bits' rs pub'
        zicclsmConfiguration.zicclsm adm.occupancy.hasLoad r s j := by
    cases r with
    | variant =>
      simp only [zicclsmSource, Constraints.Run.source, rs, familyCount_crossingParityRecords,
        hl, hs, Bool.false_eq_true, ↓reduceIte]
      rfl
    | memory =>
      simp only [zicclsmSource, Constraints.Run.source, zicclsmRamRead, Constraints.Run.ramRead,
        ram]
      rfl
    | shift => rfl
    | compare => rfl
    | branch => rfl
  simp only [zicclsmLaneWitness, Constraints.Run.routedWitness, src]
  rfl

/-- The crossing term of control bit 3 at cycle `j` on the records `crossingParityRecords` is
the crossing bit plus the two record bits. -/
theorem crossingCorrection_cycle (bits : adm.layout.BitTable)
    (D : Fin (2 ^ adm.layout.logKRam) → Fin 64 → Bool) (j : Fin (2 ^ adm.layout.logT))
    (bl bs : Bool) :
    Constraints.Run.crossingCorrection (R := F128) zicclsmConfiguration bits adm.widths
        (crossingParityRecords j.val bl bs) (zicclsmCycleRows adm D) j =
      ofBool (Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j ^^
        (bl ^^ bs)) := by
  simp only [Constraints.Run.crossingCorrection, familyCount_crossingParityRecords,
    Bool.false_eq_true, ↓reduceIte, ofBool_xor]
  rw [add_assoc]
  rfl

/-- **The mask-2 routing identity from per-cycle facts.** If every record count and record
increment of the reading `R` is Boolean, every chunk is one-hot, every cycle fetches a stored
row, and without the load family no cycle fetches a crossing load, then `ZicclsmRoutedColumns`
holds. At cycle `j` the proof applies `Constraints.Run.Routing.column` to
`crossingParityRecords` and to the public rows whose initial RAM is XORed with the increments of
the cycles before `j` (`zicclsmLaneWitness_cycle`). -/
theorem zicclsmRoutedColumns_of_cycles {bits : adm.layout.BitTable}
    {R : StraddleReading adm.layout}
    (countBit : ∀ family j, ∃ b, R.count family j = ofBool b)
    (incBit : ∀ k i j, ∃ b, R.increment k i j = ofBool b)
    (chunks : ChunksOneHot adm.widths (bitsField bits))
    (stored : ∀ j, ∃ (k : Fin (2 ^ logKBytecode adm.widths)) (row : BytecodeRow),
      Layout.bytecodeIndex adm.widths (bits j) = k.val ∧
        Constraints.Run.StoresRow zicclsmConfiguration adm.pub k row)
    (admitted : Constraints.Run.CrossingLoadsAdmitted zicclsmConfiguration
      adm.occupancy.hasLoad bits adm.widths adm.pub) :
    ZicclsmRoutedColumns adm bits R := by
  intro j
  obtain ⟨bl, hl⟩ := countBit .load j
  obtain ⟨bs, hs⟩ := countBit .store j
  obtain ⟨D, hD⟩ := cycleHistory_exists incBit j
  obtain ⟨k, row, idx, st⟩ := stored j
  have col (c : Fin 448) := Constraints.Run.Routing.column (F := F128) bits adm.widths
    (crossingParityRecords j.val bl bs) (zicclsmCycleRows adm D) j adm.lowestAddress.toBitVec
    zicclsmConfiguration adm.occupancy.hasLoad Constraints.Run.recordIncrement_eq rfl
    (Constraints.Run.hot_of_embed bits adm.widths (fun _ _ => rfl) chunks j)
    ⟨k, row, idx, storesRow_withInitialRam st⟩ c (Or.inr fun h => admitted h j)
  refine ⟨Constraints.Run.laneBase (crossingParityRecords j.val bl bs) bits adm.widths
      (zicclsmCycleRows adm D) j,
    Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j ^^ (bl ^^ bs),
    (col 0).2 rfl, fun c _ => ?_⟩
  refine (zicclsmLaneWitness_cycle hl hs hD c).trans ((col c).1.trans ?_)
  rw [crossingCorrection_cycle]
  rfl

/-- A list sum of Boolean field elements is Boolean in characteristic two. -/
theorem list_sum_ofBool_exists (l : List F128) (h : ∀ x ∈ l, ∃ b, x = ofBool b) :
    ∃ b, l.sum = ofBool b := by
  induction l with
  | nil => exact ⟨false, by simp [ofBool]⟩
  | cons x l ih =>
    obtain ⟨b, hb⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨c, hc⟩ := h x (by simp)
    exact ⟨c ^^ b, by rw [List.sum_cons, hc, hb, ofBool_xor]⟩

/-- **The record counts of the decoded reading are Boolean**: each count is a sum of indicators
$[\sigma(g) = j]$, which is $0$ or $1$ in characteristic two. -/
theorem readingOf_count_bit (adm : ZicclsmAdmitted) (rows : StraddleRows) (family : Straddle.Family)
    (j : Fin (2 ^ adm.layout.logT)) : ∃ b, (adm.readingOf rows).count family j = ofBool b := by
  simp only [ZicclsmAdmitted.readingOf]
  split_ifs
  · simp only [KeyLink.countTable, KeyLink.pushWeight, VirtualOperands.RecordTable.push]
    refine sum_ofBool_exists _ _ fun g => ?_
    split_ifs
    · exact ⟨true, by simp [ofBool]⟩
    · exact ⟨false, by simp [ofBool]⟩
  · exact ⟨false, by simp [ofBool]⟩

/-- **The record increments of the decoded reading are Boolean**: each is a sum of increment
bits of the store rows at the cycle (`rowIncrement`). -/
theorem readingOf_increment_bit (adm : ZicclsmAdmitted) (rows : StraddleRows)
    (k : Fin (2 ^ adm.layout.logKRam)) (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    ∃ b, (adm.readingOf rows).increment k i j = ofBool b := by
  simp only [ZicclsmAdmitted.readingOf]
  split_ifs
  · refine list_sum_ofBool_exists _ fun x hx => ?_
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    unfold rowIncrement
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨false, by simp [ofBool]⟩
  · exact ⟨false, by simp [ofBool]⟩


/-- **Every cycle fetches a stored row**: at every cycle the bytecode chunks select a public row
`k` that stores some bytecode row under mask 2. `zicclsmCyclesStored_of_pre` proves it from the
input claims: the vanishing residual makes the fetched row valid
(`Constraints.Run.validSelection`), and a valid row of encoded public rows stores a bytecode row
(`Constraints.Run.storesRow_of_valid`). -/
def ZicclsmCyclesStored (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable) : Prop :=
  ∀ j, ∃ (k : Fin (2 ^ logKBytecode adm.widths)) (row : BytecodeRow),
    Layout.bytecodeIndex adm.widths (bits j) = k.val ∧
      Constraints.Run.StoresRow zicclsmConfiguration adm.pub k row

/-- The lane residual at cycle `j` reads only the routed witness at `j`. -/
theorem laneResidual_congr_cycle {T : ℕ} (θ : F128) {Z Z' : Fin 448 → Fin T → F128}
    {j : Fin T} (h : ∀ c, Z c j = Z' c j) (i : Fin 64) :
    Tables.laneResidual θ Z i j = Tables.laneResidual θ Z' i j := by
  simp only [Tables.laneResidual, Tables.laneA, Tables.laneB, Tables.laneC, Tables.laneSmallC, h]

/-- **Every cycle fetches a stored row** when the record counts and increments are Boolean, the
chunks are one-hot and the lane residual of the mask-2 routed witness vanishes: at cycle `j`
that witness is a configured routed witness (`zicclsmLaneWitness_cycle`), to which
`Constraints.Run.storedSelection` applies. -/
theorem zicclsmCyclesStored_of_lanes {bits : adm.layout.BitTable}
    {R : StraddleReading adm.layout}
    (countBit : ∀ family j, ∃ b, R.count family j = ofBool b)
    (incBit : ∀ k i j, ∃ b, R.increment k i j = ofBool b)
    (chunks : ChunksOneHot adm.widths (bitsField bits))
    (lanes : ∀ i j, Tables.laneResidual Encoding.theta (zicclsmLaneWitness adm bits R) i j = 0) :
    ZicclsmCyclesStored adm bits := by
  intro j
  obtain ⟨bl, hl⟩ := countBit .load j
  obtain ⟨bs, hs⟩ := countBit .store j
  obtain ⟨D, hD⟩ := cycleHistory_exists incBit j
  obtain ⟨k, row, idx, st⟩ := Constraints.Run.storedSelection
    (rowsEncoded_withInitialRam (M := fun k => adm.pub.initialRam k ^^^ BitVec.ofFnLE (D k))
      adm.encoded) bits (crossingParityRecords j.val bl bs) (zicclsmRoutes adm) j
    (Constraints.Run.hot_of_embed bits adm.widths (fun _ _ => rfl) chunks j)
    ((laneResidual_congr_cycle _ (zicclsmLaneWitness_cycle hl hs hD) 1).symm.trans (lanes 1 j))
  exact ⟨k, row, idx, storesRow_of_withInitialRam st⟩

/-- **The crossing bit is the parity of the record counts**: under the hypotheses of
`zicclsmCyclesStored_of_lanes`, if the load and store record counts at cycle `j` are the bits
`bl` and `bs`, the configured crossing bit at `j` is `bl ^^ bs`. Bit 4 of the packed lane row 4
is the routed column of control bit 3 (`Constraints.Run.packedCrossing`), which is the crossing
bit plus both record counts (`Constraints.Run.canonical_crossing_control`). -/
theorem crossingBit_eq_counts {bits : adm.layout.BitTable} {R : StraddleReading adm.layout}
    (countBit : ∀ family j, ∃ b, R.count family j = ofBool b)
    (incBit : ∀ k i j, ∃ b, R.increment k i j = ofBool b)
    (chunks : ChunksOneHot adm.widths (bitsField bits))
    (lanes : ∀ i j, Tables.laneResidual Encoding.theta (zicclsmLaneWitness adm bits R) i j = 0)
    (j : Fin (2 ^ adm.layout.logT)) {bl bs : Bool}
    (hl : R.count .load j = ofBool bl) (hs : R.count .store j = ofBool bs) :
    Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j = (bl ^^ bs) := by
  obtain ⟨D, hD⟩ := cycleHistory_exists incBit j
  obtain ⟨k, row, idx, st⟩ := zicclsmCyclesStored_of_lanes countBit incBit chunks lanes j
  have witness := zicclsmLaneWitness_cycle (bits := bits) hl hs hD
  have hot := Constraints.Run.hot_of_embed bits adm.widths (fun _ _ => rfl) chunks j
  have control := Constraints.Run.canonical_crossing_control zicclsmConfiguration (by decide)
    rfl F128 adm.widths (zicclsmCycleRows adm D) adm.lowestAddress.toBitVec
    adm.occupancy.hasLoad _ bits (crossingParityRecords j.val bl bs) j hot
    ⟨k, row, idx, storesRow_withInitialRam st⟩
  have bit (c : Fin 448) : Tables.IsBit (zicclsmLaneWitness adm bits R c j) := by
    rw [witness c]
    unfold zicclsmRoutes
    rw [Constraints.Run.Routing.witness_map bits adm.widths _ _ j _ zicclsmConfiguration _
      Constraints.Run.recordIncrement_eq]
    exact Tables.isBit_bitHom _
  have zero := control.symm.trans
    ((witness _).symm.trans (Constraints.Run.packedCrossing _ j bit (lanes 4 j)))
  rw [crossingCorrection_cycle] at zero
  generalize Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j = cb
    at zero ⊢
  cases cb <;> cases bl <;> cases bs <;> first | rfl | simp [ofBool] at zero

/-- Without the load family the load count of the decoded reading is zero. -/
theorem readingOf_count_load (adm : ZicclsmAdmitted) (rows : StraddleRows)
    (noLoad : adm.occupancy.hasLoad = false) (j : Fin (2 ^ adm.layout.logT)) :
    (adm.readingOf rows).count .load j = 0 := by
  have h : (adm.occupancy.records .load).isSome = false := noLoad
  simp only [ZicclsmAdmitted.readingOf, h, Bool.false_eq_true, ↓reduceIte]

/-- A store count of one at cycle `j` comes from a live record of the declared store family whose
cycle is `j`. -/
theorem readingOf_store_record (adm : ZicclsmAdmitted) (rows : StraddleRows)
    {j : Fin (2 ^ adm.layout.logT)} (h : (adm.readingOf rows).count .store j = 1) :
    ∃ m, adm.occupancy.records .store = some m ∧
      ∃ g < (adm.census .store).live, (rows .store g).cycle = j.val := by
  simp only [ZicclsmAdmitted.readingOf] at h
  split_ifs at h with hs
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
    simp only [KeyLink.countTable, KeyLink.pushWeight, VirtualOperands.RecordTable.push] at h
    obtain ⟨g, hg, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
    refine ⟨m, hm, g, Finset.mem_range.mp hg, ?_⟩
    by_contra hc
    exact ne (ite_eq_right hc)
  · exact absurd h zero_ne_one

/-- **Under Zicclsm the access kind fixes the store flag**: a row whose configured access kind is
`k` is a store row exactly when `k` is a store kind.
`crates/binary-jolt-arith/src/decode.rs::line` -/
theorem isStore_eq_stores_of_accessKind {cfg : Bytecode.Configuration} {row : BytecodeRow}
    {k : Bytecode.AccessKind} (lines : cfg.ZicclsmLines) (kind : row.accessKind cfg = some k) :
    k.isStore = Bytecode.stores row := by
  unfold Bytecode.BytecodeRow.accessKind at kind
  unfold Bytecode.stores
  cases hv : row.variant with
  | none => simp [hv] at kind
  | some v =>
    simp only [hv, Option.bind_some, Bytecode.Variant.lineFor_eq_withFlags cfg,
      lines.1, lines.2] at kind
    cases v <;> cases kind <;> rfl

variable {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable)

/-- **Every cycle fetches a stored row under the input claims of the Zicclsm PIOP.** -/
theorem zicclsmCyclesStored_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d) :
    ZicclsmCyclesStored adm (bitsOf d) :=
  zicclsmCyclesStored_of_lanes (readingOf_count_bit adm _) (readingOf_increment_bit adm _)
    pre.1.2.2.2.2.1 pre.1.1

/-- **Without the load family no cycle fetches a crossing load, under the input claims of the
Zicclsm PIOP.** The load count is zero, so at a crossing cycle the store count is one
(`crossingBit_eq_counts`): a live store record names the cycle, and the key link gives the
fetched row the record's access kind (`StraddleKeyLinkHolds`), a store kind. Rust skips the
Memory forms of crossing loads when the load family is absent
(`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane`, lines 461-474). -/
theorem crossingLoadsAdmitted_of_zicclsmPre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d) :
    Constraints.Run.CrossingLoadsAdmitted zicclsmConfiguration adm.occupancy.hasLoad (bitsOf d)
      adm.widths adm.pub := by
  intro noLoad j cross
  let rows := adm.straddleRowsOf view d
  obtain ⟨bl, hl⟩ := readingOf_count_bit adm rows .load j
  obtain ⟨bs, hs⟩ := readingOf_count_bit adm rows .store j
  have parity := crossingBit_eq_counts (readingOf_count_bit adm _) (readingOf_increment_bit adm _)
    pre.1.2.2.2.2.1 pre.1.1 j hl hs
  have bl0 : bl = false := by
    have h := (readingOf_count_load adm rows noLoad j).symm.trans hl
    cases bl
    · rfl
    · simp [ofBool] at h
  subst bl0
  rw [cross, Bool.false_xor] at parity
  rw [← parity] at hs
  obtain ⟨m, hm, g, glive, gcyc⟩ := readingOf_store_record adm rows hs
  obtain ⟨⟨h, i⟩, hu⟩ :=
    Option.isSome_iff_exists.mp (((adm.census .store).unrank_isSome_iff g).mpr glive)
  have hpair : Zicclsm.tablePair (adm.table .store (rows .store)) g =
      some (Straddle.Family.store.pair h) := by
    show ((adm.census .store).unrank g).map (fun p => Straddle.Family.store.pair p.1) = _
    rw [hu]
    rfl
  have hj : (rows .store g).cycle < 2 ^ adm.layout.logT := by rw [gcyc]; exact j.isLt
  obtain ⟨kind, -, -⟩ := pre.2.1.2.1 .store m hm g _ hpair hj
  rw [show (⟨(rows .store g).cycle, hj⟩ : Fin (2 ^ adm.layout.logT)) = j from Fin.ext gcyc]
    at kind
  have store := store_pairs_store _ (List.mem_iff_get.mpr ⟨h, rfl⟩)
  exact (isStore_eq_stores_of_accessKind zicclsmConfiguration_lines kind).symm.trans store

/-- **The mask-2 routing identity under the input claims of the Zicclsm PIOP.** The counts and
increments of the decoded reading are Boolean, one-hot chunks are a conjunct of
`ZicclsmNativePre`, every cycle fetches a stored row (`zicclsmCyclesStored_of_pre`), and without
the load family no cycle fetches a crossing load (`crossingLoadsAdmitted_of_zicclsmPre`). -/
theorem zicclsmRoutedColumns_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d) :
    ZicclsmRoutedColumns adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d)) :=
  zicclsmRoutedColumns_of_cycles (readingOf_count_bit adm _) (readingOf_increment_bit adm _)
    pre.1.2.2.2.2.1 (zicclsmCyclesStored_of_pre view bitsOf d pre)
    (crossingLoadsAdmitted_of_zicclsmPre view bitsOf d pre)

/-- **No native store change at a straddling cycle under the input claims of the Zicclsm
PIOP.** -/
theorem straddleCyclesQuiet_of_zicclsmPre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d) :
    StraddleCyclesQuiet adm (bitsOf d) :=
  straddleCyclesQuiet_of_routedColumns view bitsOf d pre
    (zicclsmRoutedColumns_of_pre view bitsOf d pre)

/-! ## No overlap and disjoint write cycles -/

variable (H : PortMemoryHooks O adm.layout.logKRam adm.layout.logT)

/-- **No overlap on the cube under the input claims of the Zicclsm PIOP**:
`portOverlapResidual_eq_zero_of_pre` with the straddling-cycle premise discharged by
`straddleCyclesQuiet_of_zicclsmPre`. What remains is that every port read falls on a record's
cycle (`PortReadsAtRecords`). -/
theorem portOverlapResidual_eq_zero_of_zicclsmPre (d : O.Data)
    (pre : ZicclsmPre adm view bitsOf d) (reads : PortReadsAtRecords adm view H d) :
    ∀ bit cycle, portOverlapResidual H (Tables.protectedMask adm.protectedWords)
      (Tables.store adm.widths (bitsField (bitsOf d)) adm.pub)
      (Tables.incTable (bitsField (bitsOf d))) d bit cycle = 0 :=
  portOverlapResidual_eq_zero_of_pre view H bitsOf d pre reads
    (straddleCyclesQuiet_of_zicclsmPre view bitsOf d pre)

/-- **The overlap `E(p)` is zero at every bit point** under the input claims of the Zicclsm
PIOP and `PortReadsAtRecords`: the coefficient of `γ_p γ_mem` that `memory.read` tests
(`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:72-90`). -/
theorem portOverlapValue_eq_zero_of_zicclsmPre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (reads : PortReadsAtRecords adm view H d) (p : Fin 6 → F128) :
    portOverlapValue H (Tables.protectedMask adm.protectedWords)
      (Tables.store adm.widths (bitsField (bitsOf d)) adm.pub)
      (Tables.incTable (bitsField (bitsOf d))) d p = 0 :=
  portOverlapValue_eq_zero_of_pre view H bitsOf d pre reads
    (straddleCyclesQuiet_of_zicclsmPre view bitsOf d pre) p

/-- **Native and port writes fall on disjoint cycles under the input claims of the Zicclsm
PIOP**: what remains is that every port write falls on a store record's cycle
(`PortWritesAtStores`). -/
theorem writeCyclesDisjoint_of_zicclsmPre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (writes : PortWritesAtStores adm view H d) :
    WriteCyclesDisjoint H (zicclsmProtectedResidual adm (bitsOf d)) d :=
  writeCyclesDisjoint_of_pre view H bitsOf d pre writes
    (straddleCyclesQuiet_of_zicclsmPre view bitsOf d pre)

/-- **The combined protection residual splits on the cube under the input claims of the Zicclsm
PIOP** and `PortWritesAtStores`. -/
theorem combinedProtection_splits_of_zicclsmPre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (writes : PortWritesAtStores adm view H d) :
    (∀ k (bit : Fin 64) (cycle : Fin (2 ^ adm.layout.logT)),
        combinedProtectionResidual H (zicclsmProtectedResidual adm (bitsOf d))
          (Tables.protectedMask adm.protectedWords) d (bits bit) (bits cycle) k = 0) ↔
      (∀ bit cycle, zicclsmProtectedResidual adm (bitsOf d) bit cycle = 0) ∧
        ∀ k bit cycle,
          Tables.protectedMask adm.protectedWords k * H.portWrites d k bit cycle = 0 :=
  combinedProtection_splits_of_pre view H bitsOf d pre writes
    (straddleCyclesQuiet_of_zicclsmPre view bitsOf d pre)

end BinaryJoltQed.Piop.Stages
