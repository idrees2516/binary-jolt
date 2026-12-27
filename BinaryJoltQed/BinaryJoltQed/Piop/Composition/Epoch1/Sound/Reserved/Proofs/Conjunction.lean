import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# Conjunctions of checked certificates

Two certificates on one script combine into one certificate for both input facts.
A fixed fact that does not depend on the transcript passes from input to output.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Interactive Interaction
open Router.Slots (Checked Errors)

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {post : A → M.Data → Prop}
    {err : Errors p}

/-- Two certificates on one script prove a conjunction. The second may assume the first fact. -/
theorem checked_and {first second : Prop} (one : Checked s d first post err)
    (two : first → Checked s d second post err) :
    Checked s d (first ∧ second) post err := by
  by_cases h : first
  · exact (two h).weaken (fun hs => ⟨h, hs⟩) (fun _ _ ok => ok)
  · exact one.weaken (fun hf => (h hf).elim) (fun _ _ ok => ok)

/-- A fixed fact passes from the input test to the output test of a certificate. -/
theorem checked_with_fixed {state : Prop} (S : Prop) (cert : Checked s d state post err) :
    Checked s d (state ∧ S) (fun out data => post out data ∧ S) err := by
  by_cases h : S
  · exact cert.weaken (fun hs => ⟨hs, h⟩) (fun _ _ ok => ok.1)
  · exact Checked.impossible fun _ ok => h ok.2

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
