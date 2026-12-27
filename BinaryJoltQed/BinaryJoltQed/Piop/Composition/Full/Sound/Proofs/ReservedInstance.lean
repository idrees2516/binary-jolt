import BinaryJoltQed.Piop.Composition.Full.Sound.Proofs.BlockChain
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Obligations

/-!
# The reserved certificates of epoch 1 form a block chain

The epoch-1 soundness proof on the M reservation combines certificates by hand
(`ReservedExtraction.block_and` and `ReservedExtraction.block_mono`). This module checks that
those certificates are claim certificates in the sense of `Sound/BlockChain.lean`. The reserved
combination then follows from the chain theorem.

## Main results

* `reserved_block_iff` identifies `ReservedExtraction.Block` with `ClaimCertificate`.
* `reserved_block_and` derives the reserved combination from the chain theorem.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Epoch1.ReservedExtraction (reservedRate)
open Spec.Epoch1 (Shape Instance)

variable {s : Shape} {on : s.placement.integer ≠ none} {cursor : Integer.LaneCursor}
  {π : ℕ → ℕ} {ρ : Epoch1.UnreservedVerifier.Route}

/-- **A reserved certificate is a claim certificate.** `ReservedExtraction.Block` is
`ClaimCertificate` for the reserved reader at the reserved price. Its claims read only the
sheets, the second component of the committed data.

The verifier family is the reserved reader `reservedRemaining` on each instance, with the
prime sampler at the lane cursor `cursor`. The error table is `reservedRate`, the reserved row
of the compressed ledger at each challenge.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem reserved_block_iff {claim : Instance s → s.Sheets → Prop} :
    Epoch1.ReservedExtraction.Block on cursor π ρ claim ↔
      ClaimCertificate (Epoch1.PublicVerifier.reservedRemaining on cursor π ρ) (reservedRate on)
        fun i d => claim i d.2 :=
  Iff.rfl

/-- **The reserved combination follows from the chain theorem.** This is the statement of
`ReservedExtraction.block_and`. The proof builds a chain of two blocks with premise `True` and
applies `BlockChain.certify`.

So the reserved assembly in `ReservedExtraction.identities_of_blocks` is a block chain. Its
tiers order the blocks, and each premise follows from lower tiers. -/
theorem reserved_block_and {first second : Instance s → s.Sheets → Prop}
    (hf : Epoch1.ReservedExtraction.Block on cursor π ρ first)
    (hs : Epoch1.ReservedExtraction.Block on cursor π ρ second) :
    Epoch1.ReservedExtraction.Block on cursor π ρ fun i sheets =>
      first i sheets ∧ second i sheets := by
  rw [reserved_block_iff] at hf hs ⊢
  let one := Block.unconditional _ hf
  let two := Block.unconditional _ hs
  have chain : BlockChain [one, two] :=
    .snoc (blocks := [one]) two (.snoc (blocks := []) one .nil fun _ _ _ => True.intro)
      fun _ _ _ => True.intro
  exact chain.certify fun i d all => ⟨all one (by simp), all two (by simp)⟩

end BinaryJoltQed.Piop.Composition.Full
