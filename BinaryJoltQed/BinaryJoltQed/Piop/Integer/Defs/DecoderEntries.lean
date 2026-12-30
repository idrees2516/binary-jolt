import BinaryJoltQed.Piop.Integer.Defs.Leaves
import BinaryJoltQed.Piop.Integer.Defs.Stage

/-!
# The decoder pieces of the front's split

The quotient and gap pieces of the front's split are the decoder pieces that the sparse prologue
reads. Each carries its weight on the local records of its opcode, collected from the leaf weight
on the logical bits.

## Main definitions

* `decoderWeightAt`: the weight of a catalogue source on the local record bits.
* `IntegerStage.decoderEntries`: the decoder pieces of a split, in split order.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer

open Interactive Hosted Records Verifier.Transcript

/-- Decoder weights cover all ranks of a P1 span. A shared tile contributes only its
occupied slots. The dummy record has zero quotient and gap bits.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs::original`,
`crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs::DecoderWeights::contract_at` -/
def decoderWeightAt (plan : ConfiguredLayout) (weight : Fin (2 ^ plan.system.logBits) → F128)
    (entry : MOpcode × RecordSource) (index bit : ℕ) : F128 :=
  ∑ slot : Fin (2 ^ plan.layout.logSlots),
    match plan.layout.slotRecord slot with
    | none => 0
    | some (opcode, rank) =>
      if opcode = entry.1 then
        (((columnReads opcode).zipIdx).map fun column =>
          columnWeight plan weight slot column.2 *
            (column.1.map fun term =>
              if term.1 = entry.2 then
                if rank = index ∧ term.2 = bit then 1 else 0
              else 0).sum).sum
      else 0

namespace IntegerStage

variable (stage : IntegerStage) (split : stage.Split)

/-- Project the quotient and gap weights onto local record indices in split order.
The projection includes the full decoder window on each reserved span.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind` -/
def decoderEntries : List (DecoderPiece × F128) :=
  (List.finRange stage.sources.pieceCount).filterMap fun piece =>
    let entry := stage.catalogue.entry piece
    let weight := decoderWeightAt stage.plan (stage.originalWeight split) entry
    match entry.2 with
    | .quotient => some (⟨entry.1, .quotient, weight⟩, split.values.1 piece)
    | .gap => some (⟨entry.1, .gap, weight⟩, split.values.1 piece)
    | .word _ | .flag _ => none

end IntegerStage

end BinaryJoltQed.Piop.Integer
