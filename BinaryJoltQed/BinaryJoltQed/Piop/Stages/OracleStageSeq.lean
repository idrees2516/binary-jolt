import BinaryJoltQed.Piop.Stages.OracleStage

/-!
# Oracle stages in sequence

`OStage.seq s₁ s₂ input` runs the oracle stage `s₁` and then `s₂` on `input y` of the output
claims `y` of `s₁`, across the committed data `O₁ → O₂ → O₃`. Its certificate
(`OStage.Cert.seq`) takes two one-way links where `Stage.Cert.seq` takes one equivalence:
completeness goes forward, from the completeness claims `s₁.CompletePost` to `s₂.CompletePre`,
and soundness goes backward, from the soundness claims `s₂.Pre` to `s₁.Post`. When `s₁` commits
an oracle (`commitOracleStage`), the forward link passes the fact that the oracle is honest to
the stage that reads it, and the backward link asks nothing about the oracle, so that stage must
be sound whatever the prover committed.

A claim about the earlier data passes through an oracle stage beside it (`OStage.beside`), since
`keep` of the output data is the input data, and a sequence may assume such a claim
(`OStage.assuming`, `OStage.Cert.seq_assuming`), as for stages in `Piop/Stages/Beside.lean`.

## Main definitions

* `OStage.seq`: two oracle stages in sequence.
* `OStage.beside`: an oracle stage with a claim about its input data added to its input and output
  claims.
* `OStage.assuming`: an oracle stage with a claim about its input data added to its input claims.

## Main statements

* `OStage.Cert.seq`: two certified oracle stages in sequence are certified, with the soundness
  errors and the completeness errors added.
* `OStage.Cert.beside`: a certified oracle stage is certified beside any claim about its input
  data.
* `OStage.Cert.seq_assuming`: two certified oracle stages in sequence are certified under a claim
  about the input data.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal

variable {O₁ O₂ O₃ : OracleBundle} {In Mid Mid' Out : Type}

/-- **Two oracle stages in sequence**: `s₁` runs on the input claims `x`, and `s₂` on `input y`
of its output claims `y`. The input claims are those of `s₁` and the output claims those of `s₂`,
for soundness and for completeness. `keep` recovers the input data through both stages. Each
challenge is charged by the stage that draws it, and an honest run fails only if one of the two
stages fails, so both errors add. -/
def OStage.seq (s₁ : OStage O₁ O₂ In Mid) (s₂ : OStage O₂ O₃ Mid' Out) (input : Mid → Mid') :
    OStage O₁ O₃ In Out where
  spec := s₁.spec.append fun _ => s₂.spec
  script x := (s₁.script x).bind fun y => s₂.script (input y)
  keep := s₁.keep ∘ s₂.keep
  Pre := s₁.Pre
  Post := s₂.Post
  CompletePre := s₁.CompletePre
  CompletePost := s₂.CompletePost
  err := combineDraw (m := fun _ => ℝ≥0∞) oracleRoles s₁.spec (fun _ => s₂.spec) s₁.err
    fun _ => s₂.err
  errBound := s₁.errBound + s₂.errBound
  cErrBound := s₁.cErrBound + s₂.cErrBound

/-- **Two certified oracle stages in sequence are certified.** For completeness, an honest run of
`s₁` from true completeness claims ends, except with probability `s₁.cErrBound`, in completeness
claims that give those of `s₂` (`linkComplete`), from which `s₂` fails with probability at most
`s₂.cErrBound`. For soundness, from false input claims an accepting run of `s₁` ends with true
output claims only through a bad challenge; otherwise its output claims are false, so the input
claims of `s₂` are false (`linkSound`, read backward), and an accepting run of `s₂` ends with true
output claims only through a bad challenge of its own. -/
theorem OStage.Cert.seq {s₁ : OStage O₁ O₂ In Mid} {s₂ : OStage O₂ O₃ Mid' Out}
    {input : Mid → Mid'} (c₁ : s₁.Cert) (c₂ : s₂.Cert)
    (linkComplete : ∀ y e, s₁.CompletePost y e → s₂.CompletePre (input y) e)
    (linkSound : ∀ y e, s₂.Pre (input y) e → s₁.Post y e) :
    (s₁.seq s₂ input).Cert where
  keeps x d tr := by
    change s₁.keep (s₂.keep (((s₁.script x).bind fun y => s₂.script (input y)).eval d tr).2.2) = d
    rw [← Generic.Transcript.append_split s₁.spec (fun _ => s₂.spec) tr, Choreo.eval_bind]
    dsimp only
    rw [c₂.keeps, c₁.keeps]
  complete x d pre := CompleteErrAt.bind (c₁.complete x d pre) fun y e h =>
    (c₂.complete (input y) e (linkComplete y e h.2)).mono le_rfl fun _ _ h' =>
      ⟨(congrArg s₁.keep h'.1).trans h.1, h'.2⟩
  sound x d := SoundAt.bind_of_accepts (c₁.sound x d) fun _ _ =>
    (c₂.sound _ _).weaken (linkSound _ _) fun _ _ h => h
  bound path := (sum_challengeNodesOn_combineDraw _ _ _ _ path).le.trans
    (add_le_add (c₁.bound _) (c₂.bound _))

/-- **An oracle stage beside a claim about its input data**: the stage `s`, with the claim `Inv`
of the input data added to its input claims, and the same claim of `keep` of the output data
added to its output claims, for soundness and for completeness. -/
def OStage.beside {O₁ O₂ : OracleBundle} (s : OStage O₁ O₂ In Out) (Inv : O₁.Data → Prop) :
    OStage O₁ O₂ In Out where
  spec := s.spec
  script := s.script
  keep := s.keep
  Pre x d := s.Pre x d ∧ Inv d
  Post y e := s.Post y e ∧ Inv (s.keep e)
  CompletePre x d := s.CompletePre x d ∧ Inv d
  CompletePost y e := s.CompletePost y e ∧ Inv (s.keep e)
  err := s.err
  errBound := s.errBound
  cErrBound := s.cErrBound

/-- **A certified oracle stage is certified beside any claim about its input data**: every run
extends the input data, which `keep` recovers, so a true claim stays true for completeness, and a
false claim stays false, so that no run ends with it true. -/
theorem OStage.Cert.beside {s : OStage O₁ O₂ In Out} (c : s.Cert) (Inv : O₁.Data → Prop) :
    (s.beside Inv).Cert where
  keeps := c.keeps
  complete x d pre := (c.complete x d pre.1).mono le_rfl fun _ _ h =>
    ⟨h.1, h.2, h.1 ▸ pre.2⟩
  sound x d := by
    by_cases held : Inv d
    · exact (c.sound x d).weaken (fun h => ⟨h, held⟩) fun _ _ h => h.1
    · refine SoundAt.impossible fun tr h => held ?_
      rw [← c.keeps x d tr]
      exact h.2
  bound := c.bound

/-- **An oracle stage under a claim about its input data**: the stage `s`, with the claim `Inv`
of the input data added to its input claims, for soundness and for completeness. The script, the
output claims and the errors are those of `s`. -/
def OStage.assuming {O₁ O₂ : OracleBundle} (s : OStage O₁ O₂ In Out) (Inv : O₁.Data → Prop) :
    OStage O₁ O₂ In Out where
  spec := s.spec
  script := s.script
  keep := s.keep
  Pre x d := s.Pre x d ∧ Inv d
  Post := s.Post
  CompletePre x d := s.CompletePre x d ∧ Inv d
  CompletePost := s.CompletePost
  err := s.err
  errBound := s.errBound
  cErrBound := s.cErrBound

/-- **Two certified oracle stages in sequence under a claim about the input data are certified**
when the first stage's completeness claims and the claim, at the recovered input data, give the
second stage's completeness claims, and the second stage's input claims give back the first
stage's output claims and the claim. It is `Stage.Cert.seq_assuming` across oracle stages: a false
claim stays false through `s₁`, which keeps the input data, so the second stage starts from false
input claims. -/
theorem OStage.Cert.seq_assuming {s₁ : OStage O₁ O₂ In Mid} {s₂ : OStage O₂ O₃ Mid' Out}
    {input : Mid → Mid'} {Inv : O₁.Data → Prop} (c₁ : s₁.Cert) (c₂ : s₂.Cert)
    (forward : ∀ y e, s₁.CompletePost y e → Inv (s₁.keep e) → s₂.CompletePre (input y) e)
    (backward : ∀ y e, s₂.Pre (input y) e → s₁.Post y e ∧ Inv (s₁.keep e)) :
    ((s₁.seq s₂ input).assuming Inv).Cert :=
  (c₁.beside Inv).seq (input := input) c₂ (fun y e h => forward y e h.1 h.2) backward

end BinaryJoltQed.Piop.Stages
