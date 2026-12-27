import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Reading
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.CommittedFront
import BinaryJoltQed.Piop.Integer.Records.Proofs.PrologueTests
import BinaryJoltQed.Piop.Integer.Records.Proofs.SourceOrder
import BinaryJoltQed.Piop.Integer.Records.Proofs.VerifiedDigits

/-!
# The packed records of the reserved reader on a reading

The reserved reader tests the packed records of the sheets. A reading of the sheets reads its
records through the pointers and the trace. On a live record the two agree when the chunks are
one-hot, the pointer digits are one-hot and class membership holds. Padding is public on both
sides. Hence the integer equations and the sparse record checks move from the packed records to
the reading.

## Main results

* `reading_record`: a reading with the packed advice words reads the packed live records.
* `arithmetic_of_packed`: the integer equations on the packed bits give `Arithmetic`.
* `sparse_of_packed`: the record checks on the packed records give `Sparse`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Interactive Interaction Verifier.Transcript
open Integer Integer.Bridge Integer.Records Protocol Protocol.Tables
open CrossingRegistration CrossingRegistration.IntegerHost
open Obligations (ChunksHold)
open private MachineProofs.packed_native from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.CommittedFront

section Packing

variable {plan : ConfiguredLayout} {packing : plan.Packing} {O : OracleBundle}
    {view : BridgeView O} {read : O.Data → packing.placement.Witness}
    (same : packing.placement.SameCommitment read view) (admitted : packing.placement.Admitted)
    (w : ArithmeticWitness view) (data : O.Data)
    (hot : view.pointer.OneHot view.live data)
    (positions : PositionSelected (fieldTable (view.trace data)))
    (selected : BytecodeSelected view data) (member : MembershipHolds view data)
    (advice : ∀ op i, i < plan.layout.counts op →
      w.advice data op i = packing.placement.advice (read data) op i)

include same admitted hot positions selected member advice

/-- **A reading with the packed advice words reads the packed live records.** The pointer
certificate selects the cycle of each live record. The words and flags there are those of the
packed decoder. The advice words agree by assumption.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerCertificate::new` -/
theorem reading_record (op : MOpcode) (i : ℕ) (live : i < plan.layout.counts op) :
    w.live data op i = (packedPlan packing).recordsOf (read data) op i :=
  MachineProofs.live_record_of_reading same admitted w data hot positions selected member advice
    op i live

/-- **A reading with the packed advice words has the packed logical vector.** Live records
agree by `reading_record`. Padding and guard bits are public.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem reading_vector :
    plan.layout.logicalVector (w.live data) = (packedPlan packing).witnessBits (read data) :=
  MachineProofs.logical_vector_of_reading same admitted w data hot positions selected member
    advice

/-- **The integer equations move from the packed bits to the reading.** The reading has the
packed layout and reads the packed logical vector.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem reading_arithmetic (layout : w.layout = plan.layout)
    (equations : IntegerEquationsHold (packedPlan packing).system
      ((packedPlan packing).witnessBits (read data))) :
    IntegerEquationsHold (w.layout.toIntegerSystem (mLayout_residualBounded _ w.admitted))
      (w.layout.logicalVector (w.live data)) := by
  have vector := reading_vector same admitted w data hot positions selected member advice
  generalize w.live data = records at vector ⊢
  obtain ⟨_, _, _, _, _, _, _⟩ := w
  subst layout
  rw [vector]
  exact equations

/-- **The record checks move from the packed records to the reading.** Both shapes have
the class blocks of the layout. Both sources read the same live records of each block, and the
padding records are public.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw` -/
theorem reading_checks {packed reading : SparseShape}
    (packedBlocks : packed.blocks = plan.layout.classBlocks)
    (readingBlocks : reading.blocks = plan.layout.classBlocks) (table : ℕ → SparseField)
    (checks : packed.RecordChecksHold ((packedPlan packing).sparseSources (read data) packed table))
    (sources : SparseSources reading) (live : sources.live = w.live data) :
    reading.RecordChecksHold sources := by
  intro index block found slot bound
  have other : packed.blocks[index]? = some block := by
    rw [packedBlocks, ← readingBlocks]
    exact found
  have records : sources.records index slot =
      ((packedPlan packing).sparseSources (read data) packed table).records index slot := by
    unfold SparseSources.records
    rw [found, other]
    dsimp only
    split
    · rename_i below
      have mem : block ∈ plan.layout.classBlocks := readingBlocks ▸ List.mem_of_getElem? found
      obtain ⟨op, _, rfl⟩ := List.mem_map.mp mem
      rw [live]
      exact reading_record same admitted w data hot positions selected member advice op slot below
    · rfl
  rw [records]
  exact checks index block other slot bound

end Packing

/-- The one-hot chunks of a sheet move along equal trace lengths and widths. -/
private theorem chunks_reindex {a : Verifier.Admitted} {t : ℕ}
    {widths : Protocol.Layout.ChunkWidths}
    (time : t = a.logT) (same : widths = a.widths) (sheet : Fin (2 ^ t) → Fin 256 → Bool)
    (hot : ChunksOneHot widths fun j c => (Protocol.Tables.ofBool (sheet j c) : F128)) :
    ChunksOneHot a.widths
      (fieldTable (admitted := a) fun j => sheet (Fin.cast (congrArg (2 ^ ·) time.symm) j)) := by
  subst t widths
  exact hot

section Reader

variable {s : Spec.Epoch1.Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ)
    (i : Spec.Epoch1.Instance s)
    (sheets : s.Sheets)

/-- **One-hot chunks select the position and bytecode row.** An agreeing reading supplies the
packed advice words. These are three premises of `reading_record`. The caller still supplies
the pointer digits and the class membership.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem reader_premises (chunks : ChunksHold i sheets) (r : ReaderReading on cursor π i sheets) :
    let k := PublicVerifier.input on i cursor
    PositionSelected (fieldTable ((readerBridge on cursor i π).trace r.1.data)) ∧
      BytecodeSelected (readerBridge on cursor i π) r.1.data ∧
      ∀ op j, j < k.u.layout.layout.counts op → r.1.witness.advice r.1.data op j =
        k.u.packing.placement.advice
          ((SparseReport.selected k.u k.v k.a).queries.original.f r.1.data) op j := by
  intro k
  have trace := reader_trace on cursor π i sheets r r.1.data r.2.1
  have hot : ChunksOneHot (readerBridge on cursor i π).admitted.widths
      (fieldTable ((readerBridge on cursor i π).trace r.1.data)) := by
    rw [trace]
    exact chunks_reindex (a := (readerBridge on cursor i π).admitted) r.1.logT.symm r.1.widths.symm
      (sheets ⟨0, Nat.two_pow_pos _⟩) chunks
  refine ⟨(selected_chunks _ _ hot).1, (selected_chunks _ _ hot).2, ?_⟩
  intro op j live
  refine (r.2.2.2.2 op j).trans ?_
  rw [r.2.1]
  change ((packedPlan k.u.packing).recordsOf (k.read sheets) op j).advice = _
  rw [MachineProofs.packed_native k.u.packing _ op j live]
  rfl

variable {cursor} {π} {i} {sheets}

/-- **The packed integer equations give the integer equations of a reading.** The premises
are the one-hot chunks, the pointer digits and class membership.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem arithmetic_of_packed (chunks : ChunksHold i sheets) (r : ReaderReading on cursor π i sheets)
    (pointers : r.1.Pointers) (member : r.1.Membership)
    (equations : let k := PublicVerifier.input on i cursor
      IntegerEquationsHold (packedPlan k.u.packing).system
        ((packedPlan k.u.packing).witnessBits (k.read sheets))) :
    r.1.Arithmetic := by
  let k := PublicVerifier.input on i cursor
  obtain ⟨positions, selected, advice⟩ := reader_premises on cursor π i sheets chunks r
  exact reading_arithmetic k.host.commitment (k.u.admitted k.v) r.1.witness r.1.data pointers
    positions selected member advice r.2.2.1 (by rw [r.2.1]; exact equations)

/-- **The packed record checks give the sparse relations of a reading.** The checks may use
any shape with the class blocks of the layout. The premises are the one-hot chunks, the
pointer digits and class membership.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw` -/
theorem sparse_of_packed (chunks : ChunksHold i sheets) (r : ReaderReading on cursor π i sheets)
    (pointers : r.1.Pointers) (member : r.1.Membership) {shape : SparseShape}
    (blocks : shape.blocks = (PublicVerifier.input on i cursor).u.layout.layout.classBlocks)
    (table : ℕ → SparseField)
    (checks : let k := PublicVerifier.input on i cursor
      shape.RecordChecksHold
        ((packedPlan k.u.packing).sparseSources (k.read sheets) shape table)) :
    r.1.Sparse := by
  let k := PublicVerifier.input on i cursor
  obtain ⟨positions, selected, advice⟩ := reader_premises on cursor π i sheets chunks r
  have owners : ∀ d ∈ r.1.witness.sparse.decoderPieces,
      SparseShape.hasDecoder d.opcode ∧
        ∃ b ∈ r.1.witness.sparse.blocks, b.opcode = d.opcode := by
    rw [r.2.2.2.1]
    exact fun _ piece => LeafProof.decoder_owner k.sparse piece
  exact SparseShape.relations_of_checks owners (reading_checks k.host.commitment (k.u.admitted k.v)
    r.1.witness r.1.data pointers positions selected member advice blocks
    (r.1.witness.blocks.trans (congrArg MLayout.classBlocks r.2.2.1)) table
    (by rw [r.2.1]; exact checks) _ rfl)

end Reader

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
