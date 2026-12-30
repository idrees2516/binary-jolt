import BinaryJoltQed.Piop.Stages.Zicclsm.StraddleQuiet
import BinaryJoltQed.Lane.Words
import BinaryJoltQed.Protocol.Constraints.Indices
import BinaryJoltQed.Protocol.Constraints.Lemmas
import BinaryJoltQed.Protocol.Constraints.RowEncoding
import BinaryJoltQed.Run.Sound.Transfer

/-!
# Straddling cycles change no RAM natively

At a cycle whose access kind and byte offset form a straddling pair, the native store makes no
change to RAM (`StraddleCyclesQuiet`). The two halves have different sources.

* **Loads.** The store flag `Store(j)` is the public store bit of the row that cycle `j`
  fetches. The bytecode chunks are one-hot (`ChunksOneHot`, a conjunct of `ZicclsmNativePre`),
  so the fetch selects one row; the public rows are encoded (`ZicclsmAdmitted.encoded`), so
  that row's store bit is `isStore` of its variant, which is false for every load kind. Rust
  clears the store flag of every load kind when it builds the public bytecode
  (`crates/binary-jolt-verifier/src/public/bytecode.rs:471-473`).
* **Stores.** The lane block `RamResidual = Store·Inc + StoreInc`
  (`crates/binary-jolt-arith/src/words/lane.rs:18`) has the empty store form at a straddling
  store under Zicclsm (`crates/binary-jolt-arith/src/decode.rs::store_form_for`), so the lane
  relation at that cycle forces the native increment `Inc` to zero. The record of the
  straddling store writes both words instead.

The store half needs the lane relation of every cycle as Boolean words
(`ZicclsmLaneRowsHold`). The first conjunct of `ZicclsmNativePre` states it as a field identity
of the mask-2 routed witness. The statements here take `ZicclsmLaneRowsHold` as the hypothesis
`lanes`. It holds under `ZicclsmPre`: `zicclsmLaneRowsHold_of_pre` (`Zicclsm/LaneRows.lean`)
derives it from that identity and the routing identity `ZicclsmRoutedColumns`, which
`zicclsmRoutedColumns_of_pre` (`Zicclsm/RoutedColumns.lean`) proves under `ZicclsmPre`.

## Main definitions

* `ZicclsmLaneRowsHold`: the lane relation of every cycle, under mask 2 (a hypothesis here,
  proved under `ZicclsmPre` downstream).

## Main statements

* `straddleCyclesQuiet_of_pre`: `StraddleCyclesQuiet` from `ZicclsmPre` and
  `ZicclsmLaneRowsHold`.
* `portOverlapResidual_eq_zero_of_lanes`, `portOverlapValue_eq_zero_of_lanes`,
  `writeCyclesDisjoint_of_lanes`, `combinedProtection_splits_of_lanes`: the results of
  `Zicclsm/StraddleQuiet.lean` with the straddling-cycle premise discharged from `lanes`.
  `Zicclsm/RoutedColumns.lean` restates them without `lanes`
  (`straddleCyclesQuiet_of_zicclsmPre` and the `_of_zicclsmPre` corollaries).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive (OracleBundle)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (OneHot PublicRows logKRam logKBytecode ofBool)
open BinaryJoltQed.Bytecode (AccessKind BaseWords BytecodeRow Configuration Variant stores
  storeFormForTable storeInc)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Straddle (Family)

/-! ## Finite facts about the mask-2 tables -/

/-- Mask 2 enables misaligned accesses and no expansion rows. -/
theorem zicclsmConfiguration_lines : zicclsmConfiguration.ZicclsmLines := ⟨rfl, rfl⟩

/-- No pair of the load family has a store kind. -/
theorem load_pairs_not_store : ∀ p ∈ Family.load.pairs, p.kind.isStore = false := by decide

/-- Every pair of the store family has a store kind. -/
theorem store_pairs_store : ∀ p ∈ Family.store.pairs, p.kind.isStore = true := by decide

/-- **A straddling store has the empty store form under mask 2**: at every pair of the store
family the configured store form is empty.
`crates/binary-jolt-arith/src/decode.rs::store_form_for` -/
theorem storeForm_store_pairs : ∀ p ∈ Family.store.pairs,
    ((storeFormForTable zicclsmConfiguration p.kind).getD p.offset []).isEmpty = true := by
  decide

/-- The row of variant `v` with every other field zero. -/
private def variantRow (v : Variant) : BytecodeRow :=
  ⟨false, none, none, some v, 0#64, 0#64, 0#64, 0#64, 0#8, 0#8, 0#8⟩

/-- **Under mask 2 a variant whose access kind is a store is a store variant**: every variant of
mask 2 whose configured line has a store access kind is one of `SB`, `SH`, `SW` and `SD`. -/
private theorem zicclsm_variants_store : zicclsmConfiguration.variants.all (fun v =>
    !(((v.lineFor zicclsmConfiguration).access.bind (·.kind)).any AccessKind.isStore) ||
      stores (variantRow v)) = true := by
  decide

/-- The codec's store flag is the store test of the line's access kind. -/
private theorem isStore_eq_any (cfg : Configuration) (v : Variant) :
    Configured.isStore cfg v =
      ((v.lineFor cfg).access.bind (·.kind)).any AccessKind.isStore := by
  unfold Configured.isStore
  rcases (v.lineFor cfg).access.bind (·.kind) with _ | k
  · rfl
  · cases k <;> rfl

/-! ## The fetched row -/

variable {T : ℕ}

/-- One-hot chunks over $\mathbb F_{2^{128}}$ make the bytecode chunks of every cycle one-hot as
bits. -/
theorem bytecodeChunks_oneHot (widths : Layout.ChunkWidths) (B : Fin T → Fin 256 → Bool)
    (hot : ChunksOneHot widths (fun j y => (ofBool (B j y) : F128))) (j : Fin T) :
    ∀ c ∈ Layout.bytecodeChunks widths, OneHot (B j) c.1 c.2 := by
  have all := Run.Sound.oneHot_of_chunksOneHot widths B (fun c j => by
    obtain ⟨v, hv⟩ := hot c j
    refine ⟨v, fun w => Run.Sound.bitHom_injective (F := F128) ?_⟩
    rw [← Tables.mirrorChunk_map, ← Tables.embed_eq_mapTable, Tables.map_indicator]
    exact hv w) j
  exact fun c hc => all c (List.mem_append_left _ (List.mem_append_left _ hc))

/-- **The variant of the fetched row**: at a cycle that fetches bytecode row `k`, the lane row's
variant is the configured variant at the selector that row `k` sets. -/
theorem laneRow_variant_of_fetch (cfg : Configuration) (B : Fin T → Fin 256 → Bool)
    (widths : Layout.ChunkWidths) (pub : PublicRows (logKRam widths) (logKBytecode widths))
    (j : Fin T) {k : Fin (2 ^ logKBytecode widths)}
    (fetch : ∀ f : Fin (2 ^ logKBytecode widths) → ZMod 2,
      Tables.fetch widths (fun j y => (ofBool (B j y) : ZMod 2)) f j = f k) :
    (Constraints.Run.laneRow cfg B widths pub j).variant =
      (selected fun q => (ofBool (pub.variant k q) : ZMod 2)).bind
        fun q => cfg.variants[q.val]? := by
  have sel : (fun q => Tables.variant widths (boolTable B) pub q j) =
      fun q => (ofBool (pub.variant k q) : ZMod 2) :=
    funext fun q => fetch fun k => ofBool (pub.variant k q)
  simp only [Constraints.Run.laneRow]
  rw [sel]

/-- The bits of `Inc` at a cycle are the bits of the decoded increment word. -/
theorem incTable_laneParts (B : Fin T → Fin 256 → Bool) (widths : Layout.ChunkWidths)
    (j : Fin T) (bit : Fin 64) :
    Tables.incTable (fun j y => (ofBool (B j y) : F128)) bit j =
      ofBool ((laneParts B widths j).inc.getLsbD bit.val) := by
  rw [laneParts, getLsbD_boolWord]
  exact Tables.column_ofBool B j _

/-! ## The lane relation premise -/

variable (adm : ZicclsmAdmitted)

/-- **The lane relation holds at every cycle under mask 2**: for some base words, the lane words
of cycle `j` (row fetched by `laneRow`, source parts read by `laneParts`) satisfy
`Lane.CycleRelation`. The statements of this file take it as a hypothesis. The first conjunct of
`ZicclsmNativePre` states the lane relation as the vanishing of the field rows of the mask-2
routed witness; `zicclsmLaneRowsHold_of_pre` (`Zicclsm/LaneRows.lean`) derives this predicate
from that conjunct and `ZicclsmRoutedColumns`, which `zicclsmRoutedColumns_of_pre`
(`Zicclsm/RoutedColumns.lean`) proves under `ZicclsmPre`. Rust computes the lane witness per
cycle from the decoded row (`crates/binary-jolt-arith/src/words/lane.rs::LaneWitness::compute`). -/
def ZicclsmLaneRowsHold (bits : adm.layout.BitTable) : Prop :=
  ∀ j : Fin (2 ^ adm.layout.logT), ∃ base : BaseWords,
    Lane.CycleRelation (Rv64i.Configured.laneWords zicclsmConfiguration
      adm.lowestAddress.toBitVec (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths
        adm.pub j) base (laneParts bits adm.widths j))

variable {adm}

/-- **A straddling store cycle has a zero native increment**: when the lane row of cycle `j` has
variant `v`, whose access kind is the kind of a store pair at the cycle's byte offset, the
lane relation's RAM residual reads `Inc = StoreInc = 0`. -/
theorem inc_eq_zero_of_straddling_store {bits : adm.layout.BitTable}
    (lanes : ZicclsmLaneRowsHold adm bits) {j : Fin (2 ^ adm.layout.logT)} {v : Variant}
    (hrow : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).variant =
      some v)
    (hmem : v ∈ zicclsmConfiguration.variants) {pair : Reduce.Ports.StraddlePair}
    (hpair : pair ∈ Family.store.pairs)
    (hkind : (v.lineFor zicclsmConfiguration).access.bind (·.kind) = some pair.kind)
    (offset : (laneParts bits adm.widths j).pos.toNat % 8 = pair.offset) :
    (laneParts bits adm.widths j).inc = 0 := by
  obtain ⟨base, lane⟩ := lanes j
  have rel := (Rv64i.Configured.laneWords_relation _ _ _ _ _
    (laneParts_pos_lt bits adm.widths j)).mp lane
  have store : stores (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j) =
      true := by
    have check := List.all_eq_true.mp zicclsm_variants_store v hmem
    rw [hkind, Option.any_some, store_pairs_store pair hpair] at check
    rw [stores, hrow]
    exact check
  have empty := List.isEmpty_iff.mp (storeForm_store_pairs pair hpair)
  unfold Rv64i.Configured.DecodedRelation at rel
  rw [hrow] at rel
  have update := rel.2.2.1
  simp only [store, ↓reduceIte] at update
  rw [update]
  simp only [BytecodeRow.outputs, hrow]
  rw [storeInc, hkind, Option.map_some, Option.getD_some]
  have pos : ((Bytecode.Sources.fromParts
      (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j) base
      (laneParts bits adm.widths j) adm.lowestAddress.toBitVec .Pos).toNat % 8) = pair.offset := by
    have lt : (laneParts bits adm.widths j).pos.toNat < 2 ^ 64 := by
      have := (laneParts bits adm.widths j).pos.isLt
      omega
    simp only [Bytecode.Sources.fromParts, BitVec.toNat_setWidth, Nat.mod_eq_of_lt lt]
    exact offset
  rw [pos, empty]
  rfl

/-! ## The straddling cycles -/

variable {O : OracleBundle} (view : TableView adm.layout O)
  (H : PortMemoryHooks O adm.layout.logKRam adm.layout.logT)

/-- **No native store change at a straddling cycle, from one-hot chunks and the lane
relation**: the load half from the fetched row's public store bit, the store half from the lane
relation's RAM residual. -/
theorem straddleCyclesQuiet_of_lanes {bits : adm.layout.BitTable}
    (hot : ChunksOneHot adm.widths (bitsField bits)) (lanes : ZicclsmLaneRowsHold adm bits) :
    StraddleCyclesQuiet adm bits := by
  intro family pair hpair j kind offset
  have hotB := bytecodeChunks_oneHot adm.widths bits hot j
  obtain ⟨bound, fetchF⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) adm.widths bits j hotB
  obtain ⟨_, fetchZ⟩ := bytecodeRowSelected_bytecodeIndex (R := ZMod 2) adm.widths bits j hotB
  have variant := laneRow_variant_of_fetch zicclsmConfiguration bits adm.widths adm.pub j fetchZ
  cases hvalid : adm.pub.valid ⟨_, bound⟩ with
  | false =>
    have off := (adm.encoded.invalid _ hvalid).1
    have none :
        selected (fun q => (ofBool (adm.pub.variant ⟨_, bound⟩ q) : ZMod 2)) = none := by
      simp only [off]
      decide
    rw [BytecodeRow.accessKind, variant, none, Option.bind_none, Option.bind_none] at kind
    exact absurd kind (by simp)
  | true =>
    obtain ⟨q, v, hv, hq, -, -, -, -, hstore, -⟩ := adm.encoded.kinds _ hvalid
    have sel :
        selected (fun q' => (ofBool (adm.pub.variant ⟨_, bound⟩ q') : ZMod 2)) = some q := by
      have : (fun q' => (ofBool (adm.pub.variant ⟨_, bound⟩ q') : ZMod 2)) =
          fun q' => if q' = q then 1 else 0 := by
        funext q'
        rw [hq q']
        by_cases h : q' = q <;> simp [h, ofBool]
      rw [this, selected_indicator]
    have hrow : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).variant =
        some v := by
      rw [variant, sel, Option.bind_some]
      exact hv
    have hkind : (v.lineFor zicclsmConfiguration).access.bind (·.kind) = some pair.kind := by
      rw [BytecodeRow.accessKind, hrow, Option.bind_some] at kind
      exact kind
    refine ⟨fun hload => ?_, fun hstoreFam bit => ?_⟩
    · subst hload
      rw [Tables.store]
      unfold bitsField
      rw [fetchF, hstore, isStore_eq_any, hkind, Option.any_some,
        load_pairs_not_store pair hpair]
      rfl
    · subst hstoreFam
      have hmem : v ∈ zicclsmConfiguration.variants := List.mem_of_getElem? hv
      unfold bitsField
      rw [incTable_laneParts bits adm.widths j bit,
        inc_eq_zero_of_straddling_store lanes hrow hmem hpair hkind offset]
      simp [ofBool]

variable (bitsOf : O.Data → adm.layout.BitTable)

/-- **No native store change at a straddling cycle under the input claims of the Zicclsm
PIOP**: one-hot chunks are a conjunct of `ZicclsmNativePre`; the lane relation as Boolean
words is the hypothesis `lanes`, which `straddleCyclesQuiet_of_zicclsmPre` discharges. -/
theorem straddleCyclesQuiet_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (lanes : ZicclsmLaneRowsHold adm (bitsOf d)) : StraddleCyclesQuiet adm (bitsOf d) :=
  straddleCyclesQuiet_of_lanes pre.1.2.2.2.2.1 lanes

/-! ## No overlap and disjoint write cycles -/

/-- **No overlap on the cube under the input claims of the Zicclsm PIOP**:
`portOverlapResidual_eq_zero_of_pre` with the straddling-cycle premise discharged by
`straddleCyclesQuiet_of_pre`. What remains is that every port read falls on a record's cycle
(`PortReadsAtRecords`) and the lane relation as Boolean words (`ZicclsmLaneRowsHold`). -/
theorem portOverlapResidual_eq_zero_of_lanes (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (reads : PortReadsAtRecords adm view H d) (lanes : ZicclsmLaneRowsHold adm (bitsOf d)) :
    ∀ bit cycle, portOverlapResidual H (Tables.protectedMask adm.protectedWords)
      (Tables.store adm.widths (bitsField (bitsOf d)) adm.pub)
      (Tables.incTable (bitsField (bitsOf d))) d bit cycle = 0 :=
  portOverlapResidual_eq_zero_of_pre view H bitsOf d pre reads
    (straddleCyclesQuiet_of_pre view bitsOf d pre lanes)

/-- **The overlap `E(p)` is zero at every bit point** under the input claims of the Zicclsm
PIOP, `PortReadsAtRecords` and `ZicclsmLaneRowsHold`: the coefficient of `γ_p γ_mem` that
`memory.read` tests (`port_output`,
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:72-90`). -/
theorem portOverlapValue_eq_zero_of_lanes (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (reads : PortReadsAtRecords adm view H d) (lanes : ZicclsmLaneRowsHold adm (bitsOf d))
    (p : Fin 6 → F128) :
    portOverlapValue H (Tables.protectedMask adm.protectedWords)
      (Tables.store adm.widths (bitsField (bitsOf d)) adm.pub)
      (Tables.incTable (bitsField (bitsOf d))) d p = 0 :=
  portOverlapValue_eq_zero_of_pre view H bitsOf d pre reads
    (straddleCyclesQuiet_of_pre view bitsOf d pre lanes) p

/-- **Native and port writes fall on disjoint cycles under the input claims of the Zicclsm
PIOP**: `writeCyclesDisjoint_of_pre` with the straddling-cycle premise discharged. What remains
is that every port write falls on a store record's cycle (`PortWritesAtStores`) and
`ZicclsmLaneRowsHold`. -/
theorem writeCyclesDisjoint_of_lanes (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (writes : PortWritesAtStores adm view H d) (lanes : ZicclsmLaneRowsHold adm (bitsOf d)) :
    WriteCyclesDisjoint H (zicclsmProtectedResidual adm (bitsOf d)) d :=
  writeCyclesDisjoint_of_pre view H bitsOf d pre writes
    (straddleCyclesQuiet_of_pre view bitsOf d pre lanes)

/-- **The combined protection residual splits on the cube under the input claims of the Zicclsm
PIOP**: `combinedProtection_splits_of_pre` with the straddling-cycle premise discharged. -/
theorem combinedProtection_splits_of_lanes (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (writes : PortWritesAtStores adm view H d) (lanes : ZicclsmLaneRowsHold adm (bitsOf d)) :
    (∀ k (bit : Fin 64) (cycle : Fin (2 ^ adm.layout.logT)),
        combinedProtectionResidual H (zicclsmProtectedResidual adm (bitsOf d))
          (Tables.protectedMask adm.protectedWords) d (bits bit) (bits cycle) k = 0) ↔
      (∀ bit cycle, zicclsmProtectedResidual adm (bitsOf d) bit cycle = 0) ∧
        ∀ k bit cycle,
          Tables.protectedMask adm.protectedWords k * H.portWrites d k bit cycle = 0 :=
  combinedProtection_splits_of_pre view H bitsOf d pre writes
    (straddleCyclesQuiet_of_pre view bitsOf d pre lanes)

end BinaryJoltQed.Piop.Stages
