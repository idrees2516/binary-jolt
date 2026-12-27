import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Front.Checked
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Sparse.Block

/-!
# The reserved arithmetic block

The reserved reader runs the BitZ front first. The front tests the integer equations of the
packed records. If they fail, the output claims of the front fail, unless a bad challenge
occurs. The sparse draw, the joint outer batch and the reports after it then reject false
output claims, with the same exception. Each conditional error is at most its reserved row.
So the reader rejects packed records that break the integer equations, unless a bad challenge
occurs.

A reading satisfies these equations when it reads the packed bits. One-hot chunks, one-hot
pointer digits and class membership make its record bits equal the packed bits.

## Main results

* `arithmetic_carries`: the selected run tests the packed integer equations.
* `arithmetic_checked`: the reserved reader tests the integer equations of every reading.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontBlock

open Interactive Interaction Verifier Hosted Integer Integer.Bridge Integer.Records
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary)
open Router.Slots (Checked)
open PathBudget (atNode)
open Spec.Epoch1 (Instance)
open Obligations (ChunksHold)

section Generic

variable {s : Spec.Epoch1.Shape} {i : Instance s} (k : PackedInput.Input i)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The selected run tests the packed integer equations.** The front tests them. The run
after the exponent split rejects false front claims. Any claim that follows from the packed
equations is then tested too. -/
theorem arithmetic_carries (primeCount : PublishedPrimeCountBound) {π : ℕ → ℕ}
    (route : UnreservedVerifier.Route) (w : s.Sheets) (chunks : ChunksHold i w)
    (bitsOf : ∀ e, (reader).queries.original.f e = k.read w → SparseEndpoints.RecordBitsAgree k w e)
    {claim : Prop} (of_equations : IntegerEquationsHold (packedPlan k.u.packing).system
      ((packedPlan k.u.packing).witnessBits (k.read w)) → claim) :
    let m := SparseReport.moves k.host
    @Checked (stage).bundle .empty Unit m.spec ⟨m.uniform⟩
      (SparseReport.run k.host π route k.seed) (k.read w) claim (fun _ _ => True)
      (atNode m.uniform (reservedNodes s)) := by
  intro m
  let a : Auxiliary := ⟨⟨0, 0⟩, 0, []⟩
  let rest := SparseReport.splitMoves setup (k.u.sparse k.a.levels)
  let _ : Choreo.HasUniformChallenges ((reader).moves.followedBy rest).spec :=
    ⟨((reader).moves.followedBy rest).uniform⟩
  refine (SparseDraw.bind_checked (reader).moves rest (reader).first
    (SparseReport.afterSplit setup conf π route k.seed (k.u.pinned k.v k.a)) (k.read w) _
    (fun result e => (result, (reader).queries.extend e) ∈ (stage).outputLanguage)
    (reservedNodes s) (front_nodes_cut k a rest.spec)
    (FrontChecked.front_checked k primeCount (k.read w)) ?_).weaken
    (fun held => of_equations held.2) (fun _ _ h => h)
  intro tr
  have original : (reader).queries.original.f ((reader).first.eval (k.read w) tr).2.2 =
      k.read w :=
    SparseReport.first_original (input := k.u) (valid := k.v) (arithmetic := k.a)
      (k.read w) tr
  let _ : Choreo.HasUniformChallenges rest.spec := ⟨rest.uniform⟩
  exact (SparseBlock.sparse_report k a route w chunks _ (bitsOf _ original) original _).weaken
    (fun held => ⟨held.1.1, held.2⟩) (fun _ _ h => h)

end Generic

/-- **The reserved reader tests the integer equations.** Take one-hot chunks, and readings
with one-hot pointer digits and class membership. The reader rejects unless every reading
satisfies the integer equations. The premise `primeCount` bounds the probability of a bad
sampled prime.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem arithmetic_checked {s : Spec.Epoch1.Shape} (primeCount : PublishedPrimeCountBound)
    (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (ChunksHold i d.2 → (∀ r : ReaderReading on cursor π i d.2, r.1.Pointers) →
        (∀ r : ReaderReading on cursor π i d.2, r.1.Membership) →
        ∀ r : ReaderReading on cursor π i d.2, r.1.Arithmetic) (fun _ _ => True)
      (reservedRate on) := by
  by_cases chunks : ChunksHold i d.2
  · by_cases hot : ∀ r : ReaderReading on cursor π i d.2, r.1.Pointers
    · by_cases member : ∀ r : ReaderReading on cursor π i d.2, r.1.Membership
      · refine public_reserved_checked on cursor π ρ i d _ ?_
        exact arithmetic_carries (PublicVerifier.input on i cursor) primeCount (π := π) ρ d.2 chunks
          (SparseEndpoints.record_bits_of chunks hot member)
          fun equations _ _ _ r => arithmetic_of_packed on chunks r (hot r) (member r) equations
      · exact (membership_checked on cursor π ρ i d).weaken
          (fun held => (member (held chunks)).elim) (fun _ _ ok => ok)
    · exact (pointer_parity_checked on cursor π ρ i d).weaken
        (fun held => (hot fun r => (held r).1).elim) (fun _ _ ok => ok)
  · exact (pointer_parity_checked on cursor π ρ i d).weaken (fun _ held => (chunks held).elim)
      (fun _ _ ok => ok)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontBlock
