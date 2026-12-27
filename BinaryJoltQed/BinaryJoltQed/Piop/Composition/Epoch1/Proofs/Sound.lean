import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Path.Unreserved
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Extraction
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Native
import BinaryJoltQed.Piop.Composition.Epoch1.Statements

/-!
# Knowledge soundness of the epoch-1 PIOP on both branches

The placement of a shape selects one of two branches before any message. On each branch a
certificate for `SheetExtraction.identitiesRelation` gives round-by-round soundness of the
verifier after the sheet message. `SheetExtraction.extract_run` then extracts a halting Sail
run from the sheet message. Both branches use the node errors `binaryJoltNodeError s`.

* Without an M reservation, `CrossingObligations.localIdentities` is the certificate. It is
  stated on the local wire of one instance. This module moves it to the public wire. There
  `PathBound.nodeError_of_off` identifies its price with `binaryJoltNodeError s`.
* With an M reservation, the one-hot chunk certificate and the six certificates of the
  reserved reader combine through
  `ReservedExtraction.identities_of_blocks`. `ReservedExtraction.reserved_knowledge_sound`
  gives the result.

## Main results

* `unreserved_checked`: the certificate without a reservation, on the public wire.
* `unreserved_knowledge_sound`: knowledge soundness without a reservation.
* `reservedIdentities`: the certificate with a reservation, at the public defaults.
* `rbrKnowledgeSoundAt`: knowledge soundness of `binaryJoltReduction s cursor` at every shape
  and lane cursor.
* `rbrKnowledgeSound`: the same, in the form of `Epoch1.BinaryJoltRbrKnowledgeSoundAt`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.Soundness

open scoped ENNReal
open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance HaltingSailRun)
open Constraints.Run.Epoch1 (stepsOfSheets)
open Commitment (Bundle)
open CrossingRegistration
open CrossingRegistration.AdmittedShape (Auxiliary)
open Router.Slots (Checked)
open SheetExtraction (selectedRows)
open UnreservedVerifier (Route zeroRoute)
local notation "identitiesRelation" => SheetExtraction.identitiesRelation
open private PublicVerifier.branch_eval from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment
open private PublicVerifier.branch_off from
  BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier

variable {s : Shape}

section Unreserved

variable (off : s.placement.integer = none) (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : Route)

/-- Without an M reservation the remaining verifier evaluates the verifier of the branch
without M on the moved transcript. -/
theorem remaining_off_eval (i : Instance s) (data : (Bundle s).Data)
    (t : OracleTranscript (PublicVerifier.rest s)) :
    (PublicVerifier.remaining cursor π ρ i).eval data t =
      (UnreservedVerifier.remaining off ρ i).eval data
        (GroupedSlots.pull (PublicVerifier.rest_off off) t) :=
  PublicVerifier.branch_eval (PublicVerifier.branch_off off) cursor π ρ i data t

include off in
-- CHECK: crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body
/-- **The certificate without an M reservation, on the public wire.** For every instance and
sheet datum, the remaining verifier certifies `identitiesRelation`.

Read `Checked` as a round-by-round soundness tree for one input. The node errors are the lookup
of the cut ledger `(RowBlocks.selected s).compressed` along the public wire. The proof moves
`CrossingObligations.localIdentities` from the wire of the branch without M. The auxiliary
inputs of that certificate do not change its price. The proof uses zero.
The premise `off` selects the branch without an M table.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem unreserved_checked (i : Instance s) (d : (Bundle s).Data) :
    Checked (PublicVerifier.remaining cursor π ρ i) d (identitiesRelation i d.2) (fun _ _ => True)
      (PathBudget.atNode (PublicVerifier.restUniform s).uniform
        (RowBlocks.selected s).compressed) := by
  have moved := ExtractionRate.checked_transport (PublicVerifier.rest_off off)
    (PublicVerifier.restUniform s) _ (PublicVerifier.remaining cursor π ρ i)
    (UnreservedVerifier.remaining off ρ i) d (fun t => remaining_off_eval off cursor π ρ i d t)
    (ExtractionRate.checked_remaining off ρ ⟨⟨0, 0⟩, 0, []⟩ i d
      (CrossingObligations.localIdentities off ⟨⟨0, 0⟩, 0, []⟩ i d))
  have rate : BudgetSlots.along (PublicVerifier.rest_off off) (CompressedBudget.publicRate s) =
      PathBudget.atNode (PublicVerifier.restUniform s).uniform
        (RowBlocks.selected s).compressed :=
    ReservedExtraction.along_atNode _ _ _ _
  rw [rate] at moved
  exact moved

include off in
/-- Without an M reservation the remaining verifier is round-by-round sound for
`identitiesRelation`, priced by the cut ledger along the public wire. -/
theorem unreserved_remaining_sound :
    (Choreo.oracleVerifier (PublicVerifier.remaining (s := s) cursor π ρ)).rbrSoundness
      {input | identitiesRelation input.1 input.2.2} Set.univ
      (PathBudget.atNode (PublicVerifier.restUniform s).uniform
        (RowBlocks.selected s).compressed) := by
  rw [Choreo.rbrSoundness_iff_uniformDraw]
  refine Router.Slots.Checked.sound (s := PublicVerifier.remaining cursor π ρ) ?_
  intro i d
  exact unreserved_checked off cursor π ρ i d

include off in
-- CHECK: crates/binary-jolt-verifier/src/verifier/entry.rs::verify
/-- **Knowledge soundness without an M reservation.** Take a shape with no M reservation. At
every M pointer `π` and crossing route `ρ`, the whole verifier is round-by-round knowledge
sound for halting Sail runs. The node errors are `binaryJoltNodeError s`.

Read the extractor as in `ExtractionRate.extract_run`: it decodes a step count from the sheet
message. The premise `off` selects the branch without an M table.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem unreserved_knowledge_sound :
    (Choreo.oracleVerifier (PublicVerifier.run (s := s) cursor π ρ)).rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True)
      (binaryJoltNodeError s) := by
  obtain ⟨state, bounded, _⟩ :
      ∃ state : (Choreo.oracleVerifier
          (PublicVerifier.run (s := s) cursor π ρ)).KnowledgeStateFunction
          (fun input steps => HaltingSailRun input.1 steps) (fun _ _ _ (_ : Unit) => True),
        state.LocallyBounded ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩
          (binaryJoltNodeError s) ∧
        ∀ input tr, state.extractAlong input tr () =
          some (stepsOfSheets input.1.frame input.1.source (selectedRows input.1) tr.1) := by
    rw [PathBound.nodeError_of_off off]
    exact SheetExtraction.extract_run (PublicVerifier.remaining cursor π ρ)
      (PathBudget.atNode (PublicVerifier.restUniform s).uniform
        (RowBlocks.selected s).compressed)
      (unreserved_remaining_sound off cursor π ρ)
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded]
  exact ⟨state, bounded⟩

end Unreserved

-- CHECK: crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer
/-- **The certificate with an M reservation.** At every lane cursor of the prime phase and at
the public defaults, the reserved reader certifies `identitiesRelation` at `reservedRate`.

The one-hot chunk certificate and the six certificates of the reserved reader combine through
`ReservedExtraction.identities_of_blocks`. The premise `primeCount` bounds the probability of
a bad prime in the BitZ front. The premise `on` selects the reserved branch.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem reservedIdentities (primeCount : Integer.PublishedPrimeCountBound)
    (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) :
    ReservedExtraction.ReservedIdentities on cursor (fun _ => 0) zeroRoute :=
  ReservedExtraction.identities_of_blocks
    (ReservedExtraction.reading_nonempty on cursor fun _ => 0)
    (ReservedNative.reductionBlock on) (ReservedExtraction.pointer_block on cursor)
    (ReservedExtraction.parity_block on cursor) (ReservedExtraction.membership_block on cursor)
    (ReservedExtraction.sparse_block on cursor)
    (ReservedExtraction.arithmetic_block on cursor primeCount)
    (ReservedExtraction.native_block on cursor)

-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
/-- **Knowledge soundness at every shape and lane cursor.** At every lane cursor of the prime
phase, the verifier of `binaryJoltReduction s cursor` is round-by-round knowledge sound for
halting Sail runs, with node errors `binaryJoltNodeError s`. The node errors do not depend on
the cursor, which sets only the work meter of Rust's prime sampler.

The verifier runs at the zero M pointer and the zero crossing route. The proof splits on the
placement. Without an M table, `unreserved_knowledge_sound` applies. With one,
`ReservedExtraction.reserved_knowledge_sound` applies to `reservedIdentities`. The premise
`primeCount` is the published lower bound on the number of primes in each sampling interval.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem rbrKnowledgeSoundAt (primeCount : Integer.PublishedPrimeCountBound) (s : Shape)
    (cursor : Integer.LaneCursor) :
    (binaryJoltReduction s cursor).verifier.rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True)
      (binaryJoltNodeError s) := by
  rw [binaryJoltReduction_verifier]
  by_cases off : s.placement.integer = none
  · exact unreserved_knowledge_sound off cursor (fun _ => 0) zeroRoute
  · exact ReservedExtraction.reserved_knowledge_sound off cursor (fun _ => 0) zeroRoute
      (reservedIdentities primeCount off cursor)

/-- **Knowledge soundness at every shape.** `rbrKnowledgeSoundAt` at every lane cursor.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem rbrKnowledgeSound (primeCount : Integer.PublishedPrimeCountBound) (s : Shape) :
    Epoch1.BinaryJoltRbrKnowledgeSoundAt s := by
  rw [Epoch1.BinaryJoltRbrKnowledgeSoundAt]
  exact fun cursor => rbrKnowledgeSoundAt primeCount s cursor

end BinaryJoltQed.Piop.Composition.Epoch1.Soundness
