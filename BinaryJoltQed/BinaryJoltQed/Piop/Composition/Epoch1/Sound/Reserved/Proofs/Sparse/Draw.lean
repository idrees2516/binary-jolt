import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Prefix
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoverageJoin
import BinaryJoltQed.Piop.Integer.Records.Proofs.DrawTests

/-!
# Checked sparse draws

A sparse draw tests any statement with a Schwartz–Zippel test of the draws. If the statement
is false, a nonzero polynomial of bounded degree vanishes on every accepted draw. A certificate
with smaller errors gives one with larger errors. A checked script before a checked
continuation gives one checked run.

## Main results

* `checked_raise`: a certificate remains valid at larger errors.
* `draw_checked`: the sparse draw tests the statement of a Schwartz–Zippel test.
* `bind_checked`: a checked script and a checked continuation give a checked run.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseDraw

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Integer.Records CrossingRegistration CrossingRegistration.IntegerHost
open Router.Slots (Checked Errors)
open PathBudget (atNode)

/-- A tree remains valid at larger errors. -/
private theorem raise_tree {p : OracleProtocolSpec} {state : Prop}
    {accept : OracleTranscript p → Prop} {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (tree : RBRSoundnessTree oracleRoles p state accept draw err) :
    ∀ err' : ChallengeNode oracleRoles p → ℝ≥0∞, (∀ c, err c ≤ err' c) →
      Nonempty (RBRSoundnessTree oracleRoles p state accept draw err') := by
  induction tree with
  | done h => exact fun _ _ => ⟨.done h⟩
  | proverMove hs next hm k ih =>
    exact fun e le => ⟨.proverMove hs next hm fun x =>
      Classical.choice (ih x (errChild oracleRoles e x) fun _ => le _)⟩
  | challenge hr next hb k ih =>
    exact fun e le => ⟨.challenge hr next (fun h => (hb h).trans (le _)) fun x =>
      Classical.choice (ih x (errChild oracleRoles e x) fun _ => le _)⟩

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p]

/-- **A certificate remains valid at larger errors.** -/
theorem checked_raise {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {state : Prop}
    {post : A → M.Data → Prop} {err err' : Errors p} (cert : Checked s d state post err)
    (le : ∀ c, err c ≤ err' c) : Checked s d state post err' := by
  obtain ⟨tree⟩ := cert
  exact raise_tree tree err' le

/-- The draws of an output are the draws that produced it. -/
private theorem draws_update {Stage : Type} (earlier : Stage) (n : ℕ)
    (values : Fin n → SparseField) : drawsOf n (updateOutput earlier n values) = values := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ => rfl

/-- **The sparse draw tests the statement of a Schwartz–Zippel test.** Let the statement be
false. An accepted draw is then a zero of a nonzero polynomial of degree at most `loss`. Each
challenge that costs at least `loss / 2^128` covers this probability.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` -/
theorem draw_checked {Stage : Type} {n m : ℕ} (count : n = m)
    (same : sparseDrawProtocolSpec n = sparseDrawProtocolSpec m) (earlier : Stage)
    (e : O.Data) {loss : ℕ} {P : Prop} {Q : (Fin n → SparseField) → Prop}
    (test : DrawProof.Test loss P Q) (err : Errors (sparseDrawProtocolSpec m))
    (price : ∀ c, (loss : ℝ≥0∞) / 2 ^ 128 ≤ err c) :
    Checked (CoverageJoin.align same (sparseDraw Stage O n earlier)) e P
      (fun y _ => Q (drawsOf n y)) err := by
  subst count
  have sound := DrawProof.sound (Stage := Stage) (bundle := O) (n := n) (d := loss)
    (L := {x | x.2 = e → P}) (K := {y | y.2 = e → Q (drawsOf n y.1)}) (by
      intro s o
      by_cases at_e : o = e
      · subst at_e
        refine test.congr ⟨fun h => h rfl, fun h _ => h⟩ fun x => ?_
        simp [draws_update]
      · refine (DrawProof.Test.fixed True).congr ⟨fun _ => trivial, fun _ h => (at_e h).elim⟩
          fun _ => ⟨fun _ => trivial, fun _ h => (at_e h).elim⟩)
  exact checked_raise (Checked.of_sound sound (a := earlier) (d := e) (fun h => h rfl)
    (fun _ held _ => held)) price

variable {B C : OracleBundle}

/-- **A checked script and a checked continuation give a checked run.** The continuation runs
on the datum and value of each transcript of the script. Its state is the script's output test.
The continuation is charged the nodes after the script's count. -/
theorem bind_checked {X : Type} (a b : Moves) (first : Script B C X a.spec)
    (next : X → Script C .empty Unit b.spec) (d : B.Data) (state : Prop)
    (mid : X → C.Data → Prop) (ns : List Ledger.Epoch1.Node) {n : ℕ}
    (cut : PathBudget.ChallengeSplit a.spec b.spec n)
    (start : @Checked B C X a.spec ⟨a.uniform⟩ first d state mid (atNode a.uniform ns))
    (later : ∀ tr, let r := first.eval d tr
      @Checked C .empty Unit b.spec ⟨b.uniform⟩ (next r.2.1) r.2.2 (mid r.2.1 r.2.2)
        (fun _ _ => True) (atNode b.uniform (ns.drop n))) :
    @Checked B .empty Unit (a.followedBy b).spec ⟨(a.followedBy b).uniform⟩ (first.bind next)
      d state (fun _ _ => True) (atNode (a.followedBy b).uniform ns) := by
  let ua : Choreo.HasUniformChallenges a.spec := ⟨a.uniform⟩
  let ub : Choreo.HasUniformChallenges b.spec := ⟨b.uniform⟩
  have cert := Checked.bind_evaluated (s := first) (k := next) (post := fun _ _ => True)
    (cost := atNode b.uniform (ns.drop n)) start (fun tr _ => later tr)
  erw [ReservedExtraction.Prefix.atNode_append_eq cut a.uniform b.uniform (a.followedBy b).uniform ns]
  exact CrossingRegistration.rbrTree_change_sampler (p := a.spec.append fun _ => b.spec)
    (u := @Choreo.HasUniformChallenges.append a.spec (fun _ => b.spec) ua (fun _ => ub))
    (v := ⟨(a.followedBy b).uniform⟩) cert

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseDraw
