import BinaryJoltQed.Piop.Integer.Defs.DecoderEntries
import BinaryJoltQed.Piop.Integer.Proofs.Stage
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Geometry

/-!
# The front's decoder claims and its decoder pieces

The integer front ends with a split of its leaf claim. Its quotient and gap claims are the decoder
claims, and `IntegerStage.decoderEntries` compiles the same catalogue sources into decoder pieces
with weights on the local records. This file proves that the two lists pair up in order and that
each claim's functional on the logical bits is the projection of its piece on the records of the
class block of its opcode (`Decoders.decoder_pairs`). It is the decoder part of the sparse routing
of the front, and it imports no stage beyond the integer front.

## Main definitions

* `Decoders.DecoderPair`: a decoder claim and the decoder piece it is paired with.
* `Decoders.sourceSumHom`: the live-read functional as an additive map on bit tables.

## Main statements

* `Decoders.decoder_pairs`: the decoder claims pair with the decoder entries.
* `Decoders.sourceSum_mul`: a coefficient moves inside the live-read functional.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Decoders

open Interactive Hosted Records Verifier.Transcript

/-- A decoder read can only occur in the quotient or gap view of a signed remainder. -/
private theorem decoder_read (op : MOpcode) (column : List (RecordSource × ℕ))
    (hc : column ∈ columnReads op) (term : RecordSource × ℕ) (ht : term ∈ column)
    (decoder : term.1.kind.IsDecoder) :
    SparseShape.hasDecoder op ∧ term.2 < op.width := by
  obtain ⟨view, present, hv⟩ := List.mem_flatMap.mp hc
  obtain ⟨bit, hb, rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at hb
  have viewKind : view = .quotient ∨ view = .gapWithZero := by
    have source : term.1 = .quotient ∨ term.1 = .gap := by
      cases h : term.1 with
      | word field => cases field <;> rw [h] at decoder <;> contradiction
      | flag field => rw [h] at decoder; contradiction
      | quotient => exact .inl rfl
      | gap => exact .inr rfl
    cases view <;> simp [RecordSource.viewReads] at ht <;> grind
  constructor
  · unfold MOpcode.integerClass at present
    unfold SparseShape.hasDecoder
    cases h : op.shape <;> first
      | rfl
      | rw [h] at present
        simp [Shape.integerClass] at present
        grind
  · rcases viewKind with rfl | rfl <;> simp [ViewKind.bitWidth] at hb <;>
      simp [RecordSource.viewReads] at ht <;> grind

/-- Both placement traversals take catalogue entries from actual block columns.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes` -/
private theorem catalogue_block (stage : IntegerStage) (source : Fin stage.sources.pieceCount)
    (decoder : (stage.catalogue.entry source).2.kind.IsDecoder) :
    SparseShape.hasDecoder (stage.catalogue.entry source).1 ∧
    ∃ b ∈ stage.plan.layout.classBlocks, b.opcode = (stage.catalogue.entry source).1 := by
  have member : stage.catalogue.entry source ∈ sourceOrder stage.plan.layout := by
    rw [← stage.catalogue.order]
    exact List.mem_ofFn.mpr ⟨source, rfl⟩
  generalize stage.catalogue.entry source = entry at member decoder ⊢
  have fromBlock (b : Block) (mem : b ∈ stage.plan.layout.blocks) (start count : ℕ)
      (reads : entry ∈ (((columnReads b.opcode).drop start).take count).flatten.map
        (fun term => (b.opcode, term.1))) :
      SparseShape.hasDecoder entry.1 ∧
        ∃ block ∈ stage.plan.layout.classBlocks, block.opcode = entry.1 := by
    obtain ⟨term, ht, rfl⟩ := List.mem_map.mp reads
    obtain ⟨column, hc, ht⟩ := List.mem_flatten.mp ht
    have col := List.mem_of_mem_drop (List.mem_of_mem_take hc)
    exact ⟨(decoder_read _ _ col _ ht decoder).1, List.mem_map.mp
      ((LayoutProof.class_opcodes stage.plan.admitted.placed _).mp (List.mem_map_of_mem mem))⟩
  simp only [sourceOrder, List.mem_reverse, List.mem_dedup] at member
  split at member
  · obtain ⟨b, mem, reads⟩ := List.mem_flatMap.mp member
    exact fromBlock b mem _ _ reads
  · obtain ⟨rect, _, reads⟩ := List.mem_flatMap.mp member
    split at reads
    · contradiction
    · rename_i b h
      exact fromBlock b (List.mem_of_getElem? h) _ _ reads

/-- A class block has room for the live records of its opcode. -/
private theorem live_le_capacity (plan : ConfiguredLayout) (block : Block)
    (mem : block ∈ plan.layout.classBlocks) {op : MOpcode} (opcode : block.opcode = op) :
    plan.layout.counts op ≤ 2 ^ block.logCapacity := by
  obtain ⟨op', _, rfl⟩ := List.mem_map.mp mem
  subst opcode
  exact (plan.admitted.live_le op').trans (Nat.le_pow_clog (by decide) _)

variable (plan : ConfiguredLayout) (weight : Fin (2 ^ plan.system.logBits) → F128)
    (entry : MOpcode × RecordSource)

/-- The live-read functional `sourceSum` as an additive map on bit tables: a sum of tables reads
as the sum of their reads. -/
noncomputable def sourceSumHom :
    (ℕ → ℕ → ℕ → F128) →+ F128 where
  toFun := sourceSum plan weight entry
  map_zero' := by
    unfold sourceSum
    apply Finset.sum_eq_zero
    intro slot _
    split <;> simp
  map_add' x y := by
    unfold sourceSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun slot _ => ?_
    cases plan.layout.slotRecord slot with
    | none => simp
    | some pair =>
      obtain ⟨op, index⟩ := pair
      simp only [Pi.add_apply, ite_add_zero, List.sum_map_add, mul_add]

/-- A coefficient can be multiplied into every read before summing. -/
theorem sourceSum_mul (read : ℕ → ℕ → ℕ → F128) (v : F128) :
    sourceSum plan weight entry read * v =
      sourceSumHom plan weight entry (fun s i b => read s i b * v) := by
  change _ = sourceSum plan weight entry (fun s i b => read s i b * v)
  unfold sourceSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun slot _ => ?_
  cases plan.layout.slotRecord slot with
  | none => simp
  | some pair =>
    obtain ⟨op, index⟩ := pair
    simp only [ite_mul, zero_mul, ← List.sum_map_mul_right, mul_assoc]

/-- The full decoder window agrees with the live projection at every occupied rank.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs::original` -/
private theorem decoder_live (i t : ℕ) (live : i < plan.layout.counts entry.1) :
    decoderWeightAt plan weight entry i t =
      sourceSum plan weight entry (fun _ index bit => if index = i ∧ bit = t then 1 else 0) := by
  unfold decoderWeightAt sourceSum
  refine Finset.sum_congr rfl fun slot _ => ?_
  cases plan.layout.slotRecord slot with
  | none => rfl
  | some pair =>
    obtain ⟨op, rank⟩ := pair
    by_cases same : op = entry.1
    · subst op
      by_cases active : rank < plan.layout.counts entry.1
      · simp only [active, and_self, ↓reduceIte]
      · have ne : rank ≠ i := by omega
        simp [active, ne]
    · simp [same]

/-- Summing the decoder indicators selects the original local index and bit of each read.
The dummy values vanish even when the corresponding weight is nonzero.
`crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs::DecoderWeights::contract_at` -/
private theorem decoder_sum (block : Block) (mem : block ∈ plan.layout.classBlocks)
    (opcode : block.opcode = entry.1) (decoder : entry.2.kind.IsDecoder)
    (value original : ℕ → ℕ → F128)
    (agree : ∀ i, i < plan.layout.counts entry.1 → ∀ t, value i t = original i t)
    (dummy : ∀ i, ¬ i < plan.layout.counts entry.1 → ∀ t, value i t = 0) :
    (∑ i ∈ Finset.range (2 ^ block.logCapacity), ∑ t ∈ Finset.range block.opcode.width,
      decoderWeightAt plan weight entry i t * value i t) =
      sourceSum plan weight entry (fun _ i t => original i t) := by
  trans ∑ i ∈ Finset.range (2 ^ block.logCapacity), ∑ t ∈ Finset.range block.opcode.width,
    sourceSum plan weight entry (fun _ index bit => if index = i ∧ bit = t then 1 else 0) *
      value i t
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases active : i < plan.layout.counts entry.1
    · rw [decoder_live plan weight entry i t active]
    · rw [dummy i active, mul_zero, mul_zero]
  simp only [sourceSum_mul, ← map_sum]
  change sourceSum _ _ _ _ = _
  unfold sourceSum
  refine Finset.sum_congr rfl fun slot _ => ?_
  cases plan.layout.slotRecord slot with
  | none => rfl
  | some pair =>
    obtain ⟨op, i⟩ := pair
    by_cases active : op = entry.1 ∧ i < plan.layout.counts op
    · obtain ⟨rfl, live⟩ := active
      simp only [live, and_self, ↓reduceIte]
      apply congrArg List.sum
      refine List.map_congr_left fun col hc => congrArg (_ * ·) ?_
      apply congrArg List.sum
      refine List.map_congr_left fun term ht => ?_
      by_cases same : term.1 = entry.2
      · have member : col.1 ∈ columnReads entry.1 := by
          rw [(List.mem_zipIdx hc).2.2]
          exact List.getElem_mem _
        have bit := (decoder_read _ _ member _ ht (same.symm ▸ decoder)).2
        have index := live.trans_le (live_le_capacity plan block mem opcode)
        simp [same, Finset.sum_apply, ite_mul, ite_and, opcode, bit, index, agree i live]
      · simp [same]
    · simp [active]

variable (stage : IntegerStage) (split : stage.Split)

/-- The decoder entry paired with a claim has its source, split value and linear functional.
`crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs::DecoderWeights::contract_at` -/
def DecoderPair (claim : LogicalClaim stage.plan.system.logBits)
    (pair : DecoderPiece × F128) : Prop :=
  SparseShape.hasDecoder pair.1.opcode ∧
  (∃ source : Fin stage.sources.pieceCount, claim.piece = source.val ∧
    (stage.catalogue.entry source).1 = pair.1.opcode) ∧
  claim.value = pair.2 ∧
  claim.kind = (match pair.1.part with | .quotient => .quotient | .gap => .gap) ∧
  ∃ block ∈ stage.plan.layout.classBlocks, block.opcode = pair.1.opcode ∧
    ∀ records, (∑ bit, claim.weight bit * bitValue (stage.plan.bitsOf records bit)) =
      decoderProjection block.opcode block.logCapacity
        (recordAt stage.plan.layout.counts records block.opcode) pair.1

/-- **The front's decoder claims are its decoder entries' projections.** Filtering the split for
its quotient and gap claims and compiling the decoder pieces select the same catalogue sources in
the same order, and each claim's linear functional on the logical bits equals the paired entry's
projection of the records of its class block, with the public dummy past the live count, on every
record assignment.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind`,
`crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs::DecoderWeights::contract_at` -/
theorem decoder_pairs :
    List.Forall₂ (DecoderPair stage) (stage.claims split).decoder
      (stage.decoderEntries split) := by
  simp only [IntegerStage.claims, LeafBinding.claims, splitDecoder, List.ofFn_eq_map,
    IntegerStage.decoderEntries]
  generalize List.finRange stage.sources.pieceCount = pieces
  induction pieces with
  | nil => exact .nil
  | cons source rest ih =>
    rw [List.map_cons, List.filter_cons, List.filterMap_cons]
    have kind := stage.catalogue.kind source
    by_cases decoder : (stage.catalogue.entry source).2.kind.IsDecoder = true
    · obtain ⟨valid, block, mem, opcode⟩ := catalogue_block stage source decoder
      simp only [kind, decoder, ↓reduceIte]
      have project (records : MOpcode → ℕ → MRecord) := primitive_source_value stage records
        (stage.originalWeight split) source
      have evaluate := decoder_sum stage.plan (stage.originalWeight split)
        (stage.catalogue.entry source) block mem opcode decoder
      cases part : (stage.catalogue.entry source).2 with
      | word word => cases word <;> rw [part] at decoder <;> contradiction
      | flag flag => rw [part] at decoder; contradiction
      | quotient | gap =>
        refine .cons ⟨valid, ⟨source, rfl, rfl⟩, rfl, ?_, block, mem, opcode, ?_⟩ ih
        · rfl
        · intro records
          refine (project records).trans ?_
          unfold decoderProjection
          symm
          refine evaluate _ _ ?_ ?_
          · intro i live t
            rw [opcode, recordAt, ite_eq_left live, part]
            rfl
          · intro i padded t
            have rem : (stage.catalogue.entry source).1.shape = .rem := by
              simpa [SparseShape.hasDecoder] using valid
            simp [opcode, recordAt, padded, dummyRecord, rem, splitPacked, truncate, boolField]
    · cases part : (stage.catalogue.entry source).2 <;>
        simp only [kind, decoder] <;>
        first | exact ih | rw [part] at decoder; exact False.elim (decoder rfl)

end BinaryJoltQed.Piop.Integer.Decoders
