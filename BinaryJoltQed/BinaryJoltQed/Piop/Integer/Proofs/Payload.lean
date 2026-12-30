import BinaryJoltQed.Piop.Integer.PayloadStatements
import BinaryJoltQed.Piop.Integer.Proofs.DecoderPairs
import BinaryJoltQed.Piop.Integer.Proofs.Endpoint.Values
import BinaryJoltQed.Piop.Integer.Records.Proofs.Records
import BinaryJoltQed.Piop.Integer.Records.Proofs.Security

/-!
# Proofs for the auxiliary opening and the configured sparse prologue

## Main definitions

The propositions are in `Piop/Integer/PayloadStatements.lean`.

## Main results

* `physical_capacity`: `PhysicalCapacity`.
* `payload_projects`: `PayloadProjects`.
* `opening_reconstructs`: `OpeningReconstructs`.
* `auxiliary_host_endpoint`: `AuxiliaryHostEndpoint`.
* `configured_routing`: `ConfiguredRouting`.
* `prologue_input_exact`: `PrologueInputExact`.
* `configured_prologue_complete`: `ConfiguredPrologueComplete`.
* `configured_prologue_sound`: `ConfiguredPrologueSound`.
* `configured_prologue_knowledge_sound`: `ConfiguredPrologueKnowledgeSound`.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive Interaction OracleComp Hosted Records Verifier.Transcript

variable {logBits : ℕ} (levels : ExponentSchedule logBits)

open StageProof (tableOffset_succ tableOffset_mono tableOffset_prefix_le packTables_eq_true_iff
  tableOffset_add_le_payloadSize tablesOf_packTables)

/-- The tables fit the priced capacity and the physical commitment. -/
theorem physical_capacity : PhysicalCapacity := by
  intro logBits levels live
  have dimension : levels.payloadVariables = max 9 (Planner.auxiliaryLog levels) := by
    unfold ExponentSchedule.payloadVariables
    omega
  refine ⟨dimension, ?_, ?_⟩
  · unfold Planner.auxiliaryLog
    split
    · exact le_trans (Nat.le_add_right _ _) (tableOffset_prefix_le levels _ live le_rfl)
    · rw [show levels.nonterminalCount = 1 by omega, tableOffset_succ]
      simp [tableOffset]
  · rw [ExponentSchedule.payloadSize, ite_eq_right live.ne', dimension]
    exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)

/-- Projection recovers every honest table. -/
theorem payload_projects : PayloadProjects := by
  intro logBits levels tables
  refine ⟨tablesOf_packTables levels tables, ?_⟩
  intro pos tail
  rw [← Bool.not_eq_true, packTables_eq_true_iff]
  rintro ⟨level, i, eq, _⟩
  have sep := tableOffset_mono levels (show level.val + 1 ≤ _ from level.isLt)
  rw [tableOffset_succ] at sep
  omega

/-- A low-first index splits the equality weight at the boundary between two fields
(`Records.LayoutProof.cubeWeight_split` with the fields in the other order). -/
private theorem weight_split {R : Type} [CommRing R] {n lo hi : ℕ}
    (size : n = lo + hi) (point : Fin n → R) (high low : ℕ) (bound : low < 2 ^ lo) :
    cubeWeight point (2 ^ lo * high + low) =
      cubeWeight (subPoint point 0 lo) low * cubeWeight (subPoint point lo hi) high := by
  subst n
  rw [Nat.add_comm (2 ^ lo * high) low,
    Records.LayoutProof.cubeWeight_split point (Nat.le_add_right lo hi) bound high,
    Nat.add_sub_cancel_left]

/-- Low-first interpolation over partial evaluations is the full multilinear extension. -/
theorem interpolate_partials {R : Type} [CommRing R] {n lo hi : ℕ}
    (size : n = lo + hi) (point : Fin n → R) (table : ℕ → R) :
    multilinearAt (subPoint point 0 lo) (fun low =>
      multilinearAt (subPoint point lo hi) fun high => table (low.val + 2 ^ lo * high.val)) =
    multilinearAt point (fun i => table i.val) := by
  let split : Fin (2 ^ hi) × Fin (2 ^ lo) ≃ Fin (2 ^ n) :=
    finProdFinEquiv.trans (finCongr (by rw [size, pow_add, Nat.mul_comm]))
  unfold multilinearAt
  rw [← split.sum_comp, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun high _ => Finset.sum_congr rfl fun low _ => ?_
  have factor := weight_split size point high low low.isLt
  rw [Nat.add_comm _ low.val] at factor
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * table (low.val + 2 ^ lo * high.val))
    factor.symm)

/-- Interpolating the 128 partials gives the opening of the whole payload. -/
theorem opening_reconstructs : OpeningReconstructs := by
  intro logBits levels payload point
  have size : levels.payloadVariables = 7 + (levels.payloadVariables - 7) := by
    unfold ExponentSchedule.payloadVariables
    omega
  exact interpolate_partials size point (fun i => bitValue (levels.payloadBit payload i))

/-- A comparison and a decoder cannot contribute two members for the same block. -/
private theorem flag_count (shape : SparseShape) :
    (omittedSigns shape).length = (sparseBlocks shape).length + shape.auxiliary.toList.length := by
  unfold omittedSigns sparseBlocks
  rw [List.length_append, List.length_map]
  congr 1
  induction shape.blocks with
  | nil => rfl
  | cons block rest ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    cases decoder : SparseShape.hasDecoder block.opcode with
    | false =>
      cases comparison : SparseShape.hasComparison block.opcode <;> simp [Nat.add_comm]
    | true =>
      have remainder : block.opcode.shape = .rem := beq_iff_eq.mp decoder
      have absent : SparseShape.hasComparison block.opcode = false := by
        unfold SparseShape.hasComparison MOpcode.integerClass
        rw [remainder]
        rfl
      simp [absent, Nat.add_comm]

/-- With a live commitment the last wire member is the unmodified auxiliary member. -/
private theorem last_wire (shape : SparseShape) (input : PrologueInput shape)
    (sources : SparseSources shape) (draws : Fin shape.drawCount → F128)
    (aux : AuxiliaryGeometry) (live : shape.auxiliary = some aux)
    (aligned : (omittedSigns shape).length = (shape.sparseMembers input sources draws).length) :
    ∃ weights gamma values, (List.zipWith wireMember (omittedSigns shape)
      (shape.sparseMembers input sources draws))[(sparseBlocks shape).length]? =
      some (auxiliaryMember ⟨aux.variableCount, aux.claimCount, weights⟩
        sources.auxiliaryTable gamma values) := by
  have count := flag_count shape
  simp only [live, Option.toList_some, List.length_singleton] at count
  unfold SparseShape.sparseMembers at aligned ⊢
  split at aligned
  · rename_i h
    simp [live] at h
  · rename_i other h
    obtain rfl := Option.some.inj (h.symm.trans live)
    unfold omittedSigns at aligned count ⊢
    simp only [h, Option.toList_some, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton, Nat.add_right_cancel_iff] at count aligned
    simp only [h, Option.toList_some, List.map_cons, List.map_nil]
    rw [List.zipWith_append aligned, ← count, List.getElem?_append_right (by simp [aligned])]
    simp only [List.length_zipWith, aligned, min_self, Nat.sub_self]
    exact ⟨_, _, _, rfl⟩

/-- Rejoining the eight column coordinates and the remaining rows recovers the host point. -/
private theorem pending_iff (payload : levels.Payload)
    (point : Fin levels.payloadVariables → F128) (partials : Fin 128 → F128) :
    (pendingAuxiliary levels point partials).Holds payload ↔
      partials = levels.openingPartials payload point := by
  unfold PendingAuxiliary.Holds pendingAuxiliary
  dsimp only
  apply iff_of_eq
  congr 2
  funext i
  simp only [subPoint]
  split_ifs <;> first | omega | congr 1; ext; dsimp; omega

/-- The output count transports each reported value to the corresponding partial. -/
private theorem member_report {total : ℕ} (point : Fin total → F128) (payload : levels.Payload)
    (member : HostedMemberData) (aux : AuxiliaryShape)
    (size : aux.variableCount = levels.payloadVariables)
    (gamma values : Fin aux.claimCount → F128)
    (same : member = auxiliaryMember aux (packedAuxiliary levels payload) gamma values) :
    member.variableCount = levels.payloadVariables ∧ (∀ i, member.degrees i = 2) ∧
    ∃ count : member.endpointCount = 128, ∀ report : Fin member.endpointCount → F128,
      (pendingAuxiliary levels (tailPoint levels.payloadVariables point)
        (fun low => report (Fin.cast count.symm low))).Holds payload ↔
        report = member.endpoints (tailPoint member.variableCount point) := by
  subst member
  refine ⟨size, fun _ => rfl, rfl, fun report => ?_⟩
  rw [pending_iff]
  cases aux with
  | mk n c w =>
    dsimp only at size
    subst n
    rfl

/-- The auxiliary member yields exactly the pending opening. -/
theorem auxiliary_host_endpoint : AuxiliaryHostEndpoint := by
  intro stage split data draws batch native output
  dsimp only
  intro represents
  let shape := stage.sparseShape split
  obtain ⟨aligned, wire⟩ := represents.2 data
  have length := congrArg List.length wire
  rw [List.length_ofFn, List.length_zipWith, ← aligned, min_self, flag_count] at length
  by_cases empty : stage.levels.nonterminalCount = 0
  · have absent : shape.auxiliary = none := by simp [shape, IntegerStage.sparseShape, empty]
    rw [show (stage.sparseShape split).auxiliary = none from absent] at length
    simp only [Option.toList_none, List.length_nil, Nat.add_zero] at length
    simp [IntegerStage.pendingOpening, empty, length]
  · have live : ∃ aux, shape.auxiliary = some aux ∧
        aux.variableCount = stage.levels.payloadVariables := by
      simp [shape, IntegerStage.sparseShape, empty]
    obtain ⟨aux, found, size⟩ := live
    rw [show (stage.sparseShape split).auxiliary = some aux from found] at length
    simp only [Option.toList_some, List.length_singleton] at length
    have bound : (sparseBlocks shape).length < batch.shapes.length := length.le
    let i : Fin batch.shapes.length := ⟨_, bound⟩
    obtain ⟨weights, gamma, values, last⟩ := last_wire shape _ _ draws aux found aligned
    rw [wire, List.getElem?_eq_getElem (by simpa using bound), List.getElem_ofFn,
      Option.some.injEq] at last
    obtain ⟨window, degrees, count, holds⟩ :=
      member_report stage.levels output.1 data.2 _ ⟨aux.variableCount, aux.claimCount, weights⟩
        size gamma values last
    have outputs : (batch.shapes.get i).outputCount = 128 := count
    unfold IntegerStage.pendingOpening
    dsimp only
    rw [dite_eq_left bound, dite_eq_left outputs]
    exact ⟨iff_of_false (by simp) empty, fun _ =>
      ⟨i, _, rfl, length, window, degrees, rfl, holds _⟩⟩

/-! ### Decoder routing -/

/-- The sparse verifier enumerates each reserved opcode once in catalogue order.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::m_blocks` -/
private theorem block_order (plan : ConfiguredLayout) :
    plan.layout.classBlocks.map Block.opcode =
      (MOpcode.all.filter fun op => decide (plan.layout.capacities op ≠ 0)) := by
  simp [MLayout.classBlocks, Function.comp_def]

variable (stage : IntegerStage) (split : stage.Split)

/-- The filtered catalogue has one claim for each decoder index, in order. -/
private theorem indexed_pairs :
    List.Forall₂ (fun claim (index : Fin (stage.sparseShape split).decoderPieces.length) =>
      Decoders.DecoderPair stage claim ((stage.sparseInput split).piece index,
        (stage.sparseInput split).decoderValues index))
      (stage.claims split).decoder
      (List.finRange (stage.sparseShape split).decoderPieces.length) := by
  have paired := Decoders.decoder_pairs stage split
  rw [List.forall₂_iff_get]
  refine ⟨by simp [IntegerStage.sparseShape, paired.length_eq], ?_⟩
  intro i left right
  have bound : i < (stage.decoderEntries split).length := paired.length_eq ▸ left
  have pair := paired.get left bound
  simp only [List.get_eq_getElem, List.getElem_finRange, PrologueInput.piece,
    IntegerStage.sparseInput, IntegerStage.sparseShape, Fin.getElem_fin, Fin.val_cast, List.getElem_map,
    List.getElem?_eq_getElem bound, Option.map_some, Option.getD_some]
  exact pair

/-- The auxiliary claim count agrees with the split, including the absent case. -/
private theorem auxiliary_count :
    (stage.sparseShape split).auxiliaryClaims = stage.levels.nonterminalCount := by
  by_cases empty : stage.levels.nonterminalCount = 0 <;>
    simp [SparseShape.auxiliaryClaims, IntegerStage.sparseShape, empty]

/-- A live auxiliary member has one claim per nonterminal level. -/
private theorem live_aux (aux : AuxiliaryGeometry)
    (found : (stage.sparseShape split).auxiliary = some aux) :
    stage.levels.nonterminalCount ≠ 0 ∧
    aux = ⟨stage.levels.payloadVariables, stage.levels.nonterminalCount⟩ := by
  simp only [IntegerStage.sparseShape] at found
  split at found
  · contradiction
  · exact ⟨by assumption, (Option.some.inj found).symm⟩

/-- Every split determines a valid routing.
`crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs::DecoderWeights::contract_at` -/
theorem configured_routing : ConfiguredRouting := by
  intro stage split
  have pairs := indexed_pairs stage split
  refine ⟨⟨?_, rfl, pairs.imp (fun _ _ pair => pair.2), ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨(block_order stage.plan).symm ▸
        ((show MOpcode.all.Nodup by decide).filter _), ?_, ?_⟩
    · intro piece mem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
      have bound : i < (List.finRange (stage.sparseShape split).decoderPieces.length).length := by
        simpa using hi
      have pair := pairs.get (by rw [pairs.length_eq]; exact bound) bound
      simp only [List.get_eq_getElem, List.getElem_finRange, PrologueInput.piece,
        Fin.getElem_fin] at pair
      obtain ⟨block, present, same, _⟩ := pair.2.2.2.2
      exact ⟨pair.1, block, present, same⟩
    · intro aux found
      obtain ⟨_, rfl⟩ := live_aux stage split aux found
      unfold auxiliaryPartialBits
      exact le_trans (by decide : 7 ≤ 8) (Nat.le_add_right _ _)
  · simp [IntegerStage.sparseShape]
  · intro aux found
    obtain ⟨nonempty, rfl⟩ := live_aux stage split aux found
    obtain ⟨_, priced, physical⟩ := physical_capacity stage.levels (Nat.pos_of_ne_zero nonempty)
    rw [ExponentSchedule.payloadSize, ite_eq_right nonempty] at physical
    exact ⟨rfl, priced.trans physical⟩
  · apply List.ext_getElem
    · simp [auxiliary_count]
    · intro i left right
      have live : i < stage.levels.nonterminalCount := by simpa using right
      simp only [List.getElem_ofFn, IntegerStage.sparseInput, dite_eq_left live]; rfl
  · apply List.ext_getElem
    · simp [auxiliary_count]
    · intro i left right
      have live : i < stage.levels.nonterminalCount := by simpa using right
      simp only [List.getElem_ofFn, IntegerStage.sparseInput, dite_eq_left live]
  · intro claim mem
    simp only [IntegerStage.claims, LeafBinding.claims, splitDecoder, normalizeEndpoints,
      List.mem_append, List.mem_filter, List.mem_ofFn] at mem
    rcases mem with ((⟨⟨piece, rfl⟩, _⟩ | ⟨⟨⟨piece, rfl⟩, _⟩, _⟩) |
      ⟨⟨⟨piece, rfl⟩, _⟩, _⟩) <;> exact ⟨piece, rfl, rfl⟩

/-! ### The intermediate language -/

/-- Zero extension of a translated weight preserves its pairing with the projected table. -/
private theorem packed_sum (payload : levels.Payload) (level : Fin levels.nonterminalCount)
    (claim : AuxiliaryClaim levels level) :
    (∑ s ∈ Finset.range (2 ^ levels.payloadVariables),
      packedWeight levels level claim s * packedAuxiliary levels payload s) =
      ∑ i, claim.weight i * bitValue (levels.tablesOf payload level i) := by
  let place := fun i : Fin (2 ^ levels.logBits (level.val + 1)) => tableOffset levels level + i.val
  have fits := tableOffset_add_le_payloadSize levels level
  rw [ExponentSchedule.payloadSize, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt level.isLt))]
    at fits
  have subset : Finset.univ.image place ⊆ Finset.range (2 ^ levels.payloadVariables) := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_range.mpr ((Nat.add_lt_add_left i.isLt _).trans_le fits)
  rw [← Finset.sum_subset subset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [place, packedWeight, packedAuxiliary, ExponentSchedule.tablesOf, i.isLt]
  · exact fun i _ j _ eq => Fin.ext (Nat.add_left_cancel eq)
  · intro s _ outside
    unfold packedWeight
    dsimp only
    split
    · rename_i inside
      exact False.elim (outside (Finset.mem_image.mpr
        ⟨⟨_, inside.2⟩, Finset.mem_univ _, Nat.add_sub_of_le inside.1⟩))
    · exact zero_mul _

variable (data : stage.extended.Data)

/-- The sparse record checks extend the live checks by exactly the honest dummy slots.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry` -/
private theorem checks_iff :
    (∀ index block, (stage.sparseShape split).blocks[index]? = some block →
      ∀ i < 2 ^ block.logCapacity, SparseChecksHold block.opcode
        ((stage.sourcesForSparse (stage.sparseShape split) data).records index i)) ↔
    ∀ op i, i < stage.plan.layout.counts op →
      SparseChecksHold op (stage.plan.recordsOf (stage.witness data.1) op i) := by
  simp only [IntegerStage.sourcesForSparse, ConfiguredLayout.sparseSources,
    SparseSources.records, IntegerStage.sparseShape]
  constructor
  · intro checks op i live
    have all : op ∈ MOpcode.all := by rcases op with o | o <;> cases o <;> decide
    have le := stage.plan.admitted.live_le op
    have present : op ∈ stage.plan.layout.classBlocks.map Block.opcode := (block_order stage.plan).symm ▸
      (List.mem_filter.mpr ⟨all, decide_eq_true (by omega)⟩)
    obtain ⟨block, mem, rfl⟩ := List.mem_map.mp present
    obtain ⟨records, fits⟩ := Endpoints.dimensions stage.plan block mem
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp mem
    simpa only [found, records, ite_eq_left live] using
      checks index block found i (live.trans_le (records ▸ fits))
  · intro checks index block found i _
    have records := (Endpoints.dimensions stage.plan block (List.mem_of_getElem? found)).1
    simp only [found, records]
    split
    · exact checks _ _ (by assumption)
    · exact (dummyRecord_checks _).2.2.2.2

/-- The paired claim holds precisely when its unique block's decoder projection holds. -/
private theorem decoder_iff :
    let shape := stage.sparseShape split
    let input := stage.sparseInput split
    let sources := stage.sourcesForSparse shape data
    (∀ claim ∈ (stage.claims split).decoder, claim.Holds (stage.bits data.1)) ↔
    ∀ j : Fin shape.decoderPieces.length,
      ∃ index block, shape.blocks[index]? = some block ∧
        block.opcode = shape.decoderPieces[j].opcode ∧ SparseShape.hasDecoder block.opcode ∧
        input.decoderValues j =
          decoderProjection block.opcode block.logCapacity (sources.records index)
            (input.piece j) := by
  intro shape input sources
  have pairs := indexed_pairs stage split
  have len : (stage.claims split).decoder.length = shape.decoderPieces.length :=
    pairs.length_eq.trans List.length_finRange
  have records (index : ℕ) (block : Block) (found : shape.blocks[index]? = some block) :
      sources.records index = recordAt stage.plan.layout.counts
        (stage.plan.recordsOf (stage.witness data.1)) block.opcode := by
    funext i
    have count := (Endpoints.dimensions stage.plan block (List.mem_of_getElem? found)).1
    simp only [SparseSources.records, found, count, recordAt, sources, IntegerStage.sourcesForSparse,
      ConfiguredLayout.sparseSources]
  rw [List.forall_mem_iff_getElem]
  have atIndex (i : ℕ) (hi : i < (stage.claims split).decoder.length) :
      Decoders.DecoderPair stage (stage.claims split).decoder[i]
        (input.piece ⟨i, len ▸ hi⟩, input.decoderValues ⟨i, len ▸ hi⟩) := by
    have pair := pairs.get hi (by rw [← pairs.length_eq]; exact hi)
    simp only [List.get_eq_getElem, List.getElem_finRange] at pair
    exact pair
  constructor
  · intro claims j
    have bound : j.val < (stage.claims split).decoder.length := len.symm ▸ j.isLt
    obtain ⟨dec, _, value, _, block, mem, opcode, project⟩ := atIndex j bound
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp mem
    refine ⟨index, block, found, opcode, opcode.symm ▸ dec, ?_⟩
    rw [records index block found]
    exact value.symm.trans ((claims _ bound).trans (project _))
  · intro relations i hi
    obtain ⟨_, _, value, _, block, mem, opcode, project⟩ := atIndex i hi
    obtain ⟨index, other, found, same, _, eval⟩ := relations ⟨i, len ▸ hi⟩
    have unique := (configured_routing stage split).1.valid.1
    have eq : block = other := List.inj_on_of_nodup_map unique mem
      (List.mem_of_getElem? found) (opcode.trans same.symm)
    subst other
    rw [records index block found] at eval
    exact value.trans (eval.trans (project _).symm)

/-- The auxiliary sparse equations use all and only the live level claims. -/
private theorem auxiliary_iff :
    let shape := stage.sparseShape split
    (∀ aux : AuxiliaryGeometry, ∀ found : shape.auxiliary = some aux, ∀ c : Fin aux.claimCount,
      have count : shape.auxiliaryClaims = aux.claimCount := by
        simp [SparseShape.auxiliaryClaims, found]
      (stage.sparseInput split).auxiliaryValues (Fin.cast count.symm c) =
        ∑ s ∈ Finset.range (2 ^ aux.variableCount),
          (stage.sparseInput split).auxiliaryWeight (Fin.cast count.symm c) s *
            (stage.sourcesForSparse shape data).auxiliaryTable s) ↔
    ∀ level, ((stage.claims split).normalized.auxiliary level).HoldsOnTable
      (stage.levels.tablesOf data.2 level) := by
  intro shape
  constructor
  · intro equations level
    have nonempty := Nat.ne_of_gt (Nat.zero_lt_of_lt level.isLt)
    let aux : AuxiliaryGeometry := ⟨stage.levels.payloadVariables, stage.levels.nonterminalCount⟩
    have found : shape.auxiliary = some aux := by
      simp only [shape, IntegerStage.sparseShape, ite_eq_right nonempty, aux]
    have eq := equations aux found level
    simp only [IntegerStage.sparseInput, Fin.val_cast, dite_eq_left level.isLt] at eq
    exact eq.trans (packed_sum stage.levels data.2 level _)
  · intro claims aux found c
    obtain ⟨_, rfl⟩ := live_aux stage split aux found
    simp only [IntegerStage.sparseInput, Fin.val_cast, dite_eq_left c.isLt]
    exact (claims c).trans (packed_sum stage.levels data.2 c _).symm

/-- The two stages use the same intermediate language. -/
theorem prologue_input_exact : PrologueInputExact := by
  intro stage split earlier data
  unfold IntegerStage.beforePrologue IntegerStage.outputLanguage IntegerStage.remaining
  simp only [Set.mem_ofPred_eq, LogicalClaims.Holds, SparseShape.SparseRelationsHold,
    SparseShape.RecordChecksHold, checks_iff, ← decoder_iff, auxiliary_iff]
  exact ⟨fun ⟨⟨carry, checks⟩, dec, native, advice, aux⟩ =>
    ⟨⟨carry, native, advice⟩, checks, dec, aux⟩,
    fun ⟨⟨carry, native, advice⟩, checks, dec, aux⟩ =>
      ⟨⟨carry, checks⟩, dec, native, advice, aux⟩⟩

/-- The optional sparse challenge leaves the earlier claims and the fixed split unchanged. -/
private def projectedLanguage (stage : IntegerStage) (split : stage.Split) :
    Set (SparseOutput stage.Stage (stage.sparseShape split).drawCount × stage.extended.Data) :=
  {output | (stage.prologueOutput split output.1, output.2) ∈ stage.afterPrologue split}

/-- The earlier claims are independent of the challenge. A false sparse relation
therefore has the same loss as in the standalone prologue. -/
private theorem configured_test (stage : IntegerStage) (split : stage.Split)
    (earlier : stage.Stage) (data : stage.extended.Data) :
    DrawProof.Test (stage.sparseShape split).prologueLoss
      ((earlier, data) ∈ stage.beforePrologue split)
      (fun draws => (updateOutput earlier (stage.sparseShape split).drawCount draws, data) ∈
        projectedLanguage stage split) := by
  have test := DrawProof.relations _ (stage.sparseInput split)
    (stage.sourcesForSparse (stage.sparseShape split) data) (configured_routing stage split).1.valid
  refine ((DrawProof.Test.fixed (stage.remaining split earlier data)).and test).congr
    (prologue_input_exact stage split earlier data) ?_
  intro draws
  have recover (count : ℕ) (values : Fin count → SparseField) :
      stageOf (Stage := stage.Stage) count (updateOutput earlier count values) = earlier ∧
      drawsOf (Stage := stage.Stage) count (updateOutput earlier count values) = values := by
    cases count with
    | zero => exact ⟨rfl, Subsingleton.elim _ _⟩
    | succ => exact ⟨rfl, rfl⟩
  simp only [projectedLanguage, IntegerStage.prologueOutput, IntegerStage.afterPrologue,
    Set.mem_ofPred_eq, (recover _ draws).1, (recover _ draws).2, true_and]

/-- The configured prologue preserves all true claims. -/
theorem configured_prologue_complete : ConfiguredPrologueComplete := by
  rintro stage split ⟨earlier, data⟩ ⟨⟩ valid obs possible
  have complete := DrawProof.complete (bundle := stage.extended)
    (L := stage.beforePrologue split) (K := projectedLanguage stage split)
    (fun s o => (configured_test stage split s o).1)
  simp only [Choreo.jointRun, IntegerStage.prologue, Choreo.jointRunAux_mapStmt,
    _root_.support_map] at possible
  obtain ⟨run, possible, rfl⟩ := possible
  obtain ⟨accepted, claims⟩ := complete (earlier, data) () valid run possible
  refine ⟨?_, claims⟩
  dsimp only
  rw [accepted]
  rfl

/-- Round-by-round soundness uses only the sparse draw error. -/
theorem configured_prologue_sound : ConfiguredPrologueSound := by
  intro stage split
  have sound := DrawProof.sound (bundle := stage.extended)
    (L := stage.beforePrologue split) (K := projectedLanguage stage split)
    (configured_test stage split)
  rw [Choreo.rbrSoundness_iff_uniformDraw]
  rw [OracleVerifier.rbrSoundnessUsing_iff] at sound ⊢
  obtain ⟨state, bound⟩ := sound
  refine ⟨{
    toFun := state.toFun
    emptyTranscript := state.emptyTranscript
    proverMove := state.proverMove
    fullTranscript := ?_ }, bound⟩
  rintro path history ⟨earlier, data⟩ before accepted
  apply state.fullTranscript path history (earlier, data) before
  rw [Choreo.oracleVerifier_validAcceptance_iff] at accepted ⊢
  unfold IntegerStage.prologue at accepted
  erw [Choreo.eval_mapStmt] at accepted
  exact accepted

/-- Knowledge soundness preserves the same claims with the same error. -/
theorem configured_prologue_knowledge_sound : ConfiguredPrologueKnowledgeSound := by
  intro stage split
  exact Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing (configured_prologue_sound stage split)

end BinaryJoltQed.Piop.Integer
