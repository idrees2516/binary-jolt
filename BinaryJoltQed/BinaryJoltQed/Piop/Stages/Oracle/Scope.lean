import BinaryJoltQed.Piop.Stages.OracleStage

/-!
# The scope of a block of oracle stages

A `protocol` block may run oracle stages (`OStage`) as well as stages, and each `run` line may read
any claim named earlier in the block. This file gives the steps of `Scope.lean` for a `run` line
of an oracle stage, so that a block whose first lines commit an oracle or may fail an honest run
is proved one line at a time, as a block of stages is. The front of the integer extension is such
a block: its prime prefix fails an honest run with a small probability, and the prover then sends
the auxiliary partial sums, which extend the committed data
(`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204`, `commit_stream`).

An oracle stage differs from a stage in two ways, and the steps differ accordingly.

* The output data `e` extends the input data `d`, and `keep e = d` (`OStage.Cert.keeps`). The rest
  of the block runs on `e`, so each step gives the rest the equation `keep e = d`. The *frame*,
  the claims in scope that the stage does not read, is a fact about the input data `d`, which no
  stage changes; the rest reads it back through `keep`.
* An honest run may fail. Completeness is `CompleteErrAt` with an error, and the errors of the
  lines add (`OStage.Cert.bindComplete`). After the last oracle stage, the rest of the block is
  made of stages, which never fail an honest run: `OStage.Cert.bindCompleteAt` hands the
  completeness of that rest (`CompleteAt`, proved with `Stage.Cert.bindComplete`) over at error
  zero.

## Main definitions

* `OStage.errThen`, `OStage.specThenOutput`, `OStage.errThenOutput`: the errors of an oracle stage
  followed by the rest of a block or by the block's `output` line.

## Main statements

* `OStage.uniformThen`: the challenges of an oracle stage followed by the rest are uniform.
* `OStage.Cert.bindScope`, `OStage.Cert.passScope`: soundness of a `run` line of an oracle stage
  followed by the rest of the block.
* `OStage.Cert.bindComplete`, `OStage.Cert.bindCompleteAt`: completeness of such a line, followed
  by a rest that may fail, or by a rest of stages that never fails.
* `OStage.Cert.sum_errThen_le`, `OStage.Cert.sum_errThenOutput_le`: the errors along a block add.
* `OStage.Cert.keep_eval_bind`, `eval_ostage_bind`: the output data and the checks of a line
  followed by the rest.
* `OStage.Cert.of_inputs`: a certificate from each input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal

variable {O₁ O₂ N : OracleBundle} {In Out B : Type} {q : OracleProtocolSpec}

/-! ## The errors of a block -/

/-- **The challenges of an oracle stage followed by the rest of a block are uniform** when those
of the rest are, as for a stage (`Stage.uniformThen`). -/
instance (priority := high) OStage.uniformThen (s : OStage O₁ O₂ In Out) (q : OracleProtocolSpec)
    [h : Choreo.HasUniformChallenges q] :
    Choreo.HasUniformChallenges (s.spec.append fun _ => q) :=
  ⟨s.uniform.uniform.append fun _ => h.uniform⟩

/-- **The errors of a block** that runs the oracle stage `s` and then the rest of the block,
whose errors are `rest`: each challenge is charged by the part that draws it. -/
def OStage.errThen (s : OStage O₁ O₂ In Out) (rest : ChallengeNode oracleRoles q → ℝ≥0∞) :
    ChallengeNode oracleRoles (s.spec.append fun _ => q) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles s.spec (fun _ => q) s.err fun _ => rest

/-- **The errors along a block add up.** Along every path, the errors of `s` followed by a rest
whose errors sum to at most `bound` sum to at most `s.errBound + bound`. -/
theorem OStage.Cert.sum_errThen_le {s : OStage O₁ O₂ In Out} (c : s.Cert)
    {rest : ChallengeNode oracleRoles q → ℝ≥0∞} {bound : ℝ≥0∞}
    (h : ∀ path, ∑ x ∈ challengeNodesOn oracleRoles q path, rest x ≤ bound) (path) :
    ∑ x ∈ challengeNodesOn oracleRoles (s.spec.append fun _ => q) path, s.errThen rest x ≤
      s.errBound + bound :=
  (sum_challengeNodesOn_combineDraw _ _ _ _ path).le.trans (add_le_add (c.bound _) (h _))

/-- **The messages and challenges of a last oracle stage**, followed by the block's `output`
line, which adds none. -/
abbrev OStage.specThenOutput (s : OStage O₁ O₂ In Out) : OracleProtocolSpec :=
  s.spec.append fun _ => OracleProtocolSpec.done

/-- **The errors of a last oracle stage** followed by the block's `output` line, which charges
nothing. -/
def OStage.errThenOutput (s : OStage O₁ O₂ In Out) :
    ChallengeNode oracleRoles s.specThenOutput → ℝ≥0∞ :=
  s.errThen fun _ => 0

/-- **The errors along a last oracle stage and the `output` line** sum to at most the stage's
bound. -/
theorem OStage.Cert.sum_errThenOutput_le {s : OStage O₁ O₂ In Out} (c : s.Cert) (path) :
    ∑ x ∈ challengeNodesOn oracleRoles s.specThenOutput path, s.errThenOutput x ≤ s.errBound :=
  (c.sum_errThen_le (bound := 0) (fun _ => by simp) path).trans_eq (add_zero _)

/-! ## The steps of a block -/

/-- **Soundness of a `run` line of an oracle stage followed by the rest of the block.** The
oracle stage `s` runs on the input claims `x` at the committed data `d`, and `frame` stands for
the claims in scope that `s` does not read. Suppose that the claims before the line, `pre`, follow
from the input claims of `s` together with the frame. Suppose that the rest `k` of the block is
sound at every output `y` of `s` and every output data `e` that extends `d` (`s.keep e = d`), from
the output claims of `s` together with the frame. Then the line followed by the rest is sound from
`pre`, at the errors of `s` and then of the rest.

The reason is that of `Stage.Cert.bindScope`: from false `pre`, either the input claims of `s` are
false, and `s` makes its output claims true only through a bad challenge, or the frame is false,
and it stays false, since it is a fact about `d`, which every run of `s` extends. A cheating
prover chooses the new part of `e`, so the rest must be sound at every such `e`. -/
theorem OStage.Cert.bindScope [Choreo.HasUniformChallenges q] {s : OStage O₁ O₂ In Out}
    (cs : s.Cert) {x : In} {d : O₁.Data} {pre frame : Prop}
    {k : Out → Choreo .oracle (.base O₂) N Unit Unit B q} {post : B → N.Data → Prop}
    {cost : ChallengeNode oracleRoles q → ℝ≥0∞} (hPre : s.Pre x d ∧ frame → pre)
    (hk : ∀ y e, s.keep e = d → SoundAt (k y) e (s.Post y e ∧ frame) post cost) :
    SoundAt ((s.script x).bind k) d pre post (s.errThen cost) := by
  have first : SoundAt (s.script x) d (s.Pre x d ∧ frame) (fun y e => s.Post y e ∧ frame)
      s.err := by
    by_cases held : frame
    · exact (cs.sound x d).weaken (fun h => ⟨h, held⟩) fun _ _ h => h.1
    · exact SoundAt.impossible fun _ h => held h.2
  exact (SoundAt.bind_of_accepts first fun tr _ => hk _ _ (cs.keeps x d tr)).weaken hPre
    fun _ _ h => h

/-- **A fact that the oracle stage does not read passes it.** If the rest `k` of the block is
sound from `frame` at every output of the oracle stage `s` and every output data that extends
`d`, then `s` followed by the rest is sound from `frame`, at the errors of `s` and then of the
rest. A false frame stays false while `s` runs, so the proof never uses the errors of `s`. -/
theorem OStage.Cert.passScope [Choreo.HasUniformChallenges q] {s : OStage O₁ O₂ In Out}
    (cs : s.Cert) {x : In} {d : O₁.Data} {frame : Prop}
    {k : Out → Choreo .oracle (.base O₂) N Unit Unit B q} {post : B → N.Data → Prop}
    {cost : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hk : ∀ y e, s.keep e = d → SoundAt (k y) e frame post cost) :
    SoundAt ((s.script x).bind k) d frame post (s.errThen cost) := by
  have first : SoundAt (s.script x) d frame (fun _ _ => frame) s.err := by
    by_cases held : frame
    · exact SoundAt.of_holds held
    · exact SoundAt.impossible fun _ h => held h
  exact SoundAt.bind_of_accepts first fun tr _ => hk _ _ (cs.keeps x d tr)

/-- **Completeness of a `run` line of an oracle stage followed by the rest of the block.** If
the completeness claims of the oracle stage `s` hold at `d`, and the rest `k` of the block fails
an honest run with probability at most `ε` from every output `y` and output data `e` that extends
`d` with true completeness claims `s.CompletePost y e`, then the line followed by the rest fails
an honest run with probability at most `s.cErrBound + ε`. The completeness claims may say that a
committed oracle holds its honest value; the claims in scope that `s` does not read stay
hypotheses of the proof of `hk`. -/
theorem OStage.Cert.bindComplete [Choreo.HasUniformChallenges q] {s : OStage O₁ O₂ In Out}
    (cs : s.Cert) {x : In} {d : O₁.Data} {k : Out → Choreo .oracle (.base O₂) N Unit Unit B q}
    {post : B → N.Data → Prop} {ε : ℝ≥0∞} (pre : s.CompletePre x d)
    (hk : ∀ y e, s.keep e = d → s.CompletePost y e → CompleteErrAt (k y) e post ε) :
    CompleteErrAt ((s.script x).bind k) d post (s.cErrBound + ε) :=
  CompleteErrAt.bind (cs.complete x d pre) fun y e h => hk y e h.1 h.2

/-- **Completeness of the last oracle stage followed by stages.** As `OStage.Cert.bindComplete`,
when the rest `k` never fails an honest run (`CompleteAt`): the line followed by the rest fails
with probability at most `s.cErrBound`. The rest of the block is then proved with the steps for
stages, `Stage.Cert.bindComplete` and `completeAt_output`, on the extended data. -/
theorem OStage.Cert.bindCompleteAt [Choreo.HasUniformChallenges q] {s : OStage O₁ O₂ In Out}
    (cs : s.Cert) {x : In} {d : O₁.Data} {k : Out → Choreo .oracle (.base O₂) N Unit Unit B q}
    {post : B → N.Data → Prop} (pre : s.CompletePre x d)
    (hk : ∀ y e, s.keep e = d → s.CompletePost y e → CompleteAt (k y) e post) :
    CompleteErrAt ((s.script x).bind k) d post s.cErrBound :=
  (cs.bindComplete pre fun y e same h => (hk y e same h).toErrAt).mono (add_zero _).le
    fun _ _ h => h

/-! ## The output and the checks of a block -/

/-- **A block of oracle stages extends the committed data**: if every run of the rest `k`
extends the data it was given, which `keepRest` recovers, then every run of `s` followed by `k`
extends the data `d` it was given, which `s.keep ∘ keepRest` recovers. -/
theorem OStage.Cert.keep_eval_bind {s : OStage O₁ O₂ In Out} (cs : s.Cert)
    {k : Out → Choreo .oracle (.base O₂) N Unit Unit B q} {keepRest : N.Data → O₂.Data}
    (hk : ∀ y e tr, keepRest ((k y).eval e tr).2.2 = e) (x : In) (d : O₁.Data)
    (tr : OracleTranscript (s.spec.append fun _ => q)) :
    s.keep (keepRest (((s.script x).bind k).eval d tr).2.2) = d := by
  rw [← Generic.Transcript.append_split s.spec (fun _ => q) tr, Choreo.eval_bind]
  dsimp only
  rw [hk, cs.keeps]

/-- **The checks of a `run` line of an oracle stage followed by the rest of a block**: on the
transcripts `tr₁` of the oracle stage `s` and `tr` of the rest `k`, the checks of `s`, then those
of `k` at the output claims and output data of `s`; the rest's output and data come out. Unlike
`Stage.Cert.eval_bind`, the rest runs on the output data of `s`, which extends `d`. -/
theorem eval_ostage_bind {s : OStage O₁ O₂ In Out}
    (k : Out → Choreo .oracle (.base O₂) N Unit Unit B q) (x : In) (d : O₁.Data)
    (tr₁ : OracleTranscript s.spec) (tr : OracleTranscript q) :
    ((s.script x).bind k).eval d (Generic.Transcript.append _ (fun _ => _) tr₁ tr) =
      (((s.script x).eval d tr₁).1 ++
          ((k ((s.script x).eval d tr₁).2.1).eval ((s.script x).eval d tr₁).2.2 tr).1,
        ((k ((s.script x).eval d tr₁).2.1).eval ((s.script x).eval d tr₁).2.2 tr).2) := by
  erw [Choreo.eval_bind]

/-- **A certificate from each input**: an oracle stage that extends the data on every run, fails
an honest run from true completeness claims with probability at most `cErrBound`, is sound at
each input with the error `err`, and whose errors sum to at most `errBound` along every path is
certified. These are the four facts that the steps of a block give, one per input. -/
theorem OStage.Cert.of_inputs {s : OStage O₁ O₂ In Out}
    (keeps : ∀ x d tr, s.keep ((s.script x).eval d tr).2.2 = d)
    (complete : ∀ x d, s.CompletePre x d →
      CompleteErrAt (s.script x) d (fun y e => s.keep e = d ∧ s.CompletePost y e) s.cErrBound)
    (sound : ∀ x d, SoundAt (s.script x) d (s.Pre x d) s.Post s.err)
    (bound : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles s.spec path, s.err c ≤ s.errBound) :
    s.Cert :=
  ⟨keeps, complete, sound, bound⟩

end BinaryJoltQed.Piop.Stages
