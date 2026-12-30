import BinaryJoltQed.Piop.Stages.Keeps

/-!
# A stage whose output claims are rewritten

A stage often ends with output claims of a shape that the next stage does not read directly: the
prologue of `spartan.outer` ends with nested pairs of claims and draws, which the batch reads as
one record. `Stage.mapOut` runs a stage, outputs `g y` of its output claims `y`, and states its
input and output claims afresh as `Pre` and `Post`. It draws and checks nothing more than the
stage, so its error is the stage's.

The new claims must say the same as the old ones: `Pre x d ↔ s.Pre x d` and
`s.Post y d ↔ Post (g y) d` (`Stage.Cert.mapOut`). With only `s.Post y d → Post (g y) d` the
stage need not be sound: with `Post = True` it would end with true output claims from false input
claims.

## Main definitions

* `Stage.mapOut`: the stage `s`, followed by the `output` line `g y`, with the claims `Pre`, `Post`.
* `Stage.mapOutTranscript`: its transcript, the stage's transcript.

## Main statements

* `Stage.eval_mapOut`: the verifier makes the checks of `s` and outputs `g` of its output.
* `Stage.Cert.mapOut`: it is certified when `s` is and the claims say the same.
* `Stage.Keeps.mapOut`: it passes on what `s` passes on, read through `g`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal

variable {O : OracleBundle} {In Out Out' K : Type}

/-- **The stage `s` with its output rewritten by `g`**: the verifier runs `s` on the input claims
`x` and outputs `g y` of its output claims `y`; the input claims are `Pre` and the output claims
`Post`, and the error is that of `s`. -/
def Stage.mapOut (s : Stage O In Out) (g : Out → Out') (Pre : In → O.Data → Prop)
    (Post : Out' → O.Data → Prop) : Stage O In Out' where
  spec := s.specThenOutput
  script x := (s.script x).bind fun y => outputLine (g y)
  Pre := Pre
  Post := Post
  err := s.errThenOutput
  errBound := s.errBound

/-- **The transcript of `s.mapOut g Pre Post`**: the transcript `tr` of `s`. -/
def Stage.mapOutTranscript (s : Stage O In Out) {g : Out → Out'} {Pre : In → O.Data → Prop}
    {Post : Out' → O.Data → Prop} (tr : OracleTranscript s.spec) :
    OracleTranscript (s.mapOut g Pre Post).spec :=
  Generic.Transcript.append _ (fun _ => _) tr ⟨⟩

/-- **The verifier of `s.mapOut g Pre Post`**: on the transcript `tr` of `s` it makes the checks
of `s`, outputs `g` of the output claims of `s`, and leaves the committed data as `s` does. -/
theorem Stage.eval_mapOut (s : Stage O In Out) (g : Out → Out') (Pre : In → O.Data → Prop)
    (Post : Out' → O.Data → Prop) (x : In) (d : O.Data) (tr : OracleTranscript s.spec) :
    ((s.mapOut g Pre Post).script x).eval d (s.mapOutTranscript tr) =
      let r := (s.script x).eval d tr
      (r.1, g r.2.1, r.2.2) := by
  change (((s.script x).bind fun y => outputLine (g y)).eval d (s.mapOutTranscript tr)) = _
  erw [Choreo.eval_bind]
  exact Prod.ext (List.append_nil _) rfl

/-- **`s.mapOut g Pre Post` is certified** when `s` is, `Pre` says what the input claims of `s`
say, and the output claims of `s` at `y` hold exactly when `Post` holds at `g y`. -/
theorem Stage.Cert.mapOut {s : Stage O In Out} (c : s.Cert) {g : Out → Out'}
    {Pre : In → O.Data → Prop} {Post : Out' → O.Data → Prop}
    (pre : ∀ x d, Pre x d ↔ s.Pre x d) (post : ∀ y d, s.Post y d ↔ Post (g y) d) :
    (s.mapOut g Pre Post).Cert := by
  refine Stage.Cert.of_inputs ?_ ?_ ?_ ?_
  · exact fun x d => eval_bind_keeps (c.keeps x d) fun _ _ => rfl
  · intro x d h
    exact c.bindComplete ((pre x d).mp h) fun y out =>
      completeAt_output ⟨rfl, (post y d).mp out⟩
  · intro x d
    refine c.bindScope (frame := True) (fun h => (pre x d).mpr h.1) fun y => ?_
    exact (soundAt_output id).weaken (fun h => ⟨(post y d).mpr h, trivial⟩) fun _ _ h => h
  · exact c.sum_errThenOutput_le

/-- **`s.mapOut g Pre Post` passes on what `s` passes on**, read through `g`. -/
theorem Stage.Keeps.mapOut {s : Stage O In Out} {f : In → K} {g : Out → Out'} {k : Out' → K}
    (h : s.Keeps f (k ∘ g)) (Pre : In → O.Data → Prop) (Post : Out' → O.Data → Prop) :
    (s.mapOut g Pre Post).Keeps f k := by
  intro x d tr
  change k (((s.script x).bind fun y => outputLine (g y)).eval d tr).2.1 = f x
  rw [← Generic.Transcript.append_split _ (fun _ => _) tr, Choreo.eval_bind]
  exact h x d _

end BinaryJoltQed.Piop.Stages
