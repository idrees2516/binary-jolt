import BinaryJoltQed.Piop.Stages.Batch

/-!
# Two stages in sequence

Most blocks of the protocol run two stages, the second on the output claims of the first: a
draw of challenges and then a batch of Sum-checks, or two batches. `Stage.seq s₁ s₂ input` is
that block as a stage. The second stage reads `input y` of the output claims `y` of the first,
which is `y` itself or a record that reads the same claims under other names. The premise `link`
of `Stage.Cert.seq` says that the claims under the new names are true exactly when the old ones
are. It holds by definition in `memory.value` and is a lemma about multilinear polynomials in
`Examples/EvalThenEval.lean`. In Rust,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (lines 28-267) runs
`memory.read` and the stages after it on one transcript channel, and passes the output `read` of
`memory.read` to `memory.value` (lines 45-54 and 86-103); `memory.image`, the advice reduction and
the continuation requests run between them (lines 55-79). Inside one stage, the draw followed by
the batch in `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream`
(lines 305-314) is the same pattern.

```
protocol
  input x
  run y ← fun _ => s₁.script x
  run z, oracles o ← fun _ => s₂.script (input y)
  output z, oracles o
```

A stage file defines its stage as `Stage.seq s₁ s₂ input`, writes its own block in this form and
proves by `rfl` that the block is the script of the stage; its checks theorem then follows from
`Stage.eval_seq` (or, for a draw followed by a batch, `eval_drawStage_seq`), and its certificate
is `Stage.Cert.seq`.

## Main definitions

* `Stage.seq`: two stages in sequence, as a stage.
* `Stage.seqTranscript`: its transcript, from the transcripts of the two stages.

## Main statements

* `Stage.eval_seq`: the verifier's checks are those of the first stage and then of the second,
  and its output claims are the second stage's.
* `Stage.Cert.seq`: the sequence of two certified stages is certified when the first stage's
  output claims hold exactly when the second stage's input claims do.
* `Stage.Cert.seq_with_pre`: the same when the second stage's input claims give the first stage's
  output claims, and follow from them together with the first stage's input claims.
* `eval_runThenRun`: the checks of two certified stages whose block outputs a function of both
  outputs.
* `eval_fourRuns`: the checks of a block of four stages, each on the output of the one before.
* `eval_drawStage_seq`: the verifier's checks of a draw followed by a batch.

## Implementation notes

`Stage.Cert.seq` asks for the link of the two stages in both directions. Completeness needs
`s₁.Post y d → s₂.Pre (input y) d`. Soundness needs the converse: from false input claims of the
block, the first stage ends with false output claims except through a bad challenge, and those
must give false input claims of the second stage. With the forward direction alone the sequence
need not be sound: if `s₁` passes its input claims `P` on and `s₂` has the input claims `True`
and output claims `True`, the block ends with true output claims from false `P`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle} {In Mid Mid' Out : Type}

/-- **Two stages in sequence**: the stage `s₁` runs on the input claims `x`, and `s₂` on
`input y` of its output claims `y`. The input claims are those of `s₁`, the output claims those
of `s₂`. Each challenge is charged by the stage that draws it, so the total error is
`s₁.errBound + s₂.errBound`. -/
def Stage.seq (s₁ : Stage O In Mid) (s₂ : Stage O Mid' Out) (input : Mid → Mid') :
    Stage O In Out where
  spec := s₁.spec.append fun _ => s₂.specThenOutput
  script :=
    protocol
      input x
      run y ← fun _ => s₁.script x
      run z, oracles o ← fun _ => s₂.script (input y)
      output z, oracles o
  Pre := s₁.Pre
  Post := s₂.Post
  err := s₁.errThen s₂.errThenOutput
  errBound := s₁.errBound + s₂.errBound

/-- **The transcript of two stages in sequence**: the first stage's transcript `tr₁`, then the
second's `tr₂`. -/
def Stage.seqTranscript (s₁ : Stage O In Mid) (s₂ : Stage O Mid' Out) {input : Mid → Mid'}
    (tr₁ : OracleTranscript s₁.spec) (tr₂ : OracleTranscript s₂.spec) :
    OracleTranscript (s₁.seq s₂ input).spec :=
  Generic.Transcript.append _ (fun _ => _) tr₁ (Generic.Transcript.append _ (fun _ => _) tr₂ ⟨⟩)

/-- **The verifier's checks of two stages in sequence**: on the transcript `tr₁` of the first
stage and `tr₂` of the second, the checks of the first stage and then those of the second, run
on the first stage's output claims; the output claims and the committed data are the second
stage's. -/
theorem Stage.eval_seq (s₁ : Stage O In Mid) (s₂ : Stage O Mid' Out) (input : Mid → Mid')
    (x : In) (d : O.Data) (tr₁ : OracleTranscript s₁.spec) (tr₂ : OracleTranscript s₂.spec) :
    ((s₁.seq s₂ input).script x).eval d (s₁.seqTranscript s₂ tr₁ tr₂) =
      let first := (s₁.script x).eval d tr₁
      let y := first.2.1
      let d₁ := first.2.2
      let second := (s₂.script (input y)).eval d₁ tr₂
      (first.1 ++ second.1, second.2.1, second.2.2) := by
  change (((s₁.script x).bind fun y => (s₂.script (input y)).bind fun z => outputLine z).eval d
    (s₁.seqTranscript s₂ tr₁ tr₂)) = _
  erw [Choreo.eval_bind]
  dsimp only
  erw [Choreo.eval_bind]
  exact Prod.ext (congrArg (_ ++ ·) (List.append_nil _)) rfl

/-- **Two certified stages in sequence are certified** when the output claims of the first hold
exactly when the input claims that the second reads from them do. From true input claims every
honest run of the first stage ends with true output claims, so the second starts from true input
claims. From false input claims, an accepting run of the first stage ends with true output claims
only through a bad challenge, and otherwise the second stage starts from false input claims and
an accepting run of it ends with true output claims only through a bad challenge of its own. -/
theorem Stage.Cert.seq {s₁ : Stage O In Mid} {s₂ : Stage O Mid' Out} {input : Mid → Mid'}
    (c₁ : s₁.Cert) (c₂ : s₂.Cert) (link : ∀ y d, s₁.Post y d ↔ s₂.Pre (input y) d) :
    (s₁.seq s₂ input).Cert := by
  refine Stage.Cert.of_inputs ?_ ?_ ?_ ?_
  · exact fun x d => eval_bind_keeps (c₁.keeps x d) fun _ =>
      eval_bind_keeps (c₂.keeps _ d) fun _ _ => rfl
  · intro x d pre
    refine c₁.bindComplete pre fun y post => ?_
    exact CompleteAt.bind (c₂.completeAt ((link y d).mp post)) fun _ _ reduced =>
      completeAt_output reduced
  · intro x d
    refine c₁.bindScope (frame := True) (fun h => h.1) fun y => ?_
    exact (SoundAt.bind_of_accepts (c₂.soundAt (input y) d) fun _ _ => soundAt_output id).weaken
      (fun h => ⟨(link y d).mpr h, trivial⟩) fun _ _ h => h
  · exact c₁.sum_errThen_le c₂.sum_errThenOutput_le

/-- **Two certified stages in sequence are certified when the second stage tests the extra part of
its input claims itself.** The link of `Stage.Cert.seq` is split in two. Forward: true input claims
of the first stage and its true output claims give the second stage's input claims; completeness
uses only this. Backward: the second stage's input claims give the first stage's output claims;
soundness uses only this, so the errors are those of `Stage.Cert.seq`. The second stage's input
claims may thus claim more than the first stage outputs, provided that the extra part follows from
the block's input claims and the second stage tests it: an accepting run of the second stage from
claims whose extra part is false ends with true output claims only through a bad challenge of its
own. In Rust no stage before `memory.read` tests the claim that the straddle increments of a cycle
do not overlap its native write; `memory.read` tests it as the coefficient of `γ_p · γ_mem` in its
RAM read equation (`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:72-90`). -/
theorem Stage.Cert.seq_with_pre {s₁ : Stage O In Mid} {s₂ : Stage O Mid' Out} {input : Mid → Mid'}
    (c₁ : s₁.Cert) (c₂ : s₂.Cert)
    (forward : ∀ x y d, s₁.Pre x d → s₁.Post y d → s₂.Pre (input y) d)
    (backward : ∀ y d, s₂.Pre (input y) d → s₁.Post y d) :
    (s₁.seq s₂ input).Cert := by
  refine Stage.Cert.of_inputs ?_ ?_ ?_ ?_
  · exact fun x d => eval_bind_keeps (c₁.keeps x d) fun _ =>
      eval_bind_keeps (c₂.keeps _ d) fun _ _ => rfl
  · intro x d pre
    refine c₁.bindComplete pre fun y post => ?_
    exact CompleteAt.bind (c₂.completeAt (forward x y d pre post)) fun _ _ reduced =>
      completeAt_output reduced
  · intro x d
    refine c₁.bindScope (frame := True) (fun h => h.1) fun y => ?_
    exact (SoundAt.bind_of_accepts (c₂.soundAt (input y) d) fun _ _ => soundAt_output id).weaken
      (fun h => ⟨backward y d h, trivial⟩) fun _ _ h => h
  · exact c₁.sum_errThen_le c₂.sum_errThenOutput_le

/-- **The checks of two `run` lines and an `output` line**: on the transcripts `tr₁` of `s₁` and
`tr₂` of `s₂`, the checks of `s₁` and then those of `s₂` on `input y` of the output `y` of `s₁`;
the output is `out y z` of the two outputs, and the data is kept. Use it in place of
`Stage.eval_seq` when the block's `output` line returns something other than the second stage's
output claims, such as a record of both stages' outputs; it needs both stages certified because
it uses that each stage keeps the committed data. -/
theorem eval_runThenRun {B : Type} {s₁ : Stage O In Mid}
    {s₂ : Stage O Mid' Out} (c₁ : s₁.Cert) (c₂ : s₂.Cert) (input : Mid → Mid')
    (out : Mid → Out → B) (x : In) (d : O.Data) (tr₁ : OracleTranscript s₁.spec)
    (tr₂ : OracleTranscript s₂.spec) :
    (((s₁.script x).bind fun y => (s₂.script (input y)).bind fun z => outputLine (out y z)).eval d
        (Generic.Transcript.append _ (fun _ => _) tr₁
          (Generic.Transcript.append _ (fun _ => _) tr₂ ⟨⟩))) =
      let first := (s₁.script x).eval d tr₁
      let second := (s₂.script (input first.2.1)).eval d tr₂
      (first.1 ++ second.1, out first.2.1 second.2.1, d) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [c₁.keeps x d tr₁]
  erw [Choreo.eval_bind]
  dsimp only
  rw [c₂.keeps _ d tr₂]
  exact Prod.ext (congrArg (_ ++ ·) (List.append_nil _)) rfl

/-! ## Four stages in one block -/

/-- **The checks of four `run` lines and an `output` line**: in the block that runs `s₁` on `x`,
each next stage on the output of the one before, and outputs the last stage's output, the
transcript is the four stages' transcripts in order. When on those transcripts the stages make
the checks `c₁`, …, `c₄`, keep the committed data `d` and output `y₁`, `y₂`, `y₃` and `z`, the
block makes the four lists of checks in order, outputs `z` and keeps `d`. A block built from
four stages, such as the opening with a deferred family, gets its checks theorem from this and
the four stages' checks. -/
theorem eval_fourRuns {A B C D E : Type} {s₁ : Stage O A B} {s₂ : Stage O B C}
    {s₃ : Stage O C D} {s₄ : Stage O D E} {x : A} {d : O.Data} {tr₁ : OracleTranscript s₁.spec}
    {tr₂ : OracleTranscript s₂.spec} {tr₃ : OracleTranscript s₃.spec}
    {tr₄ : OracleTranscript s₄.spec} {c₁ c₂ c₃ c₄ : List Choreo.VerifierCheck} {y₁ : B} {y₂ : C}
    {y₃ : D} {z : E} (e₁ : (s₁.script x).eval d tr₁ = (c₁, y₁, d))
    (e₂ : (s₂.script y₁).eval d tr₂ = (c₂, y₂, d)) (e₃ : (s₃.script y₂).eval d tr₃ = (c₃, y₃, d))
    (e₄ : (s₄.script y₃).eval d tr₄ = (c₄, z, d)) :
    (((s₁.script x).bind fun y => (s₂.script y).bind fun m => (s₃.script m).bind fun c =>
        (s₄.script c).bind fun u => outputLine u).eval d
        (Generic.Transcript.append _ (fun _ => _) tr₁ (Generic.Transcript.append _ (fun _ => _)
          tr₂ (Generic.Transcript.append _ (fun _ => _) tr₃
            (Generic.Transcript.append _ (fun _ => _) tr₄ ⟨⟩))))) =
      (c₁ ++ (c₂ ++ (c₃ ++ c₄)), z, d) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [e₁]
  erw [Choreo.eval_bind]
  dsimp only
  rw [e₂]
  erw [Choreo.eval_bind]
  dsimp only
  rw [e₃]
  erw [Choreo.eval_bind]
  dsimp only
  rw [e₄]
  exact Prod.ext (congrArg (c₁ ++ ·) (congrArg (c₂ ++ ·) (congrArg (c₃ ++ ·)
    (List.append_nil c₄)))) rfl

/-! ## A draw followed by a batch -/

/-- **The verifier's checks of a draw followed by a batch**, in transcript order. The verifier
draws `c` (`drawStage`), and the batch `B` runs on `y = input ⟨x, c⟩`: it draws the coefficients
`β`, makes the round checks from the combined claim `∑_m β_m v_m` on the decoded rounds (each
round polynomial with its coefficient of `X` recovered from the round's target, `Batch.decode`),
which give the batch point `r` and the final value `v'`, reads the sent values, and makes the
terminal check. It outputs the batch's output claims at the points of `r` and keeps the committed
data. -/
theorem eval_drawStage_seq {In' : Type} {C : Type} [SampleableType C] {Pre : In → O.Data → Prop}
    {Post : WithValue In C → O.Data → Prop} {ε : ℝ≥0∞} (B : Batch O In' Out)
    (input : WithValue In C → In') (x : In) (d : O.Data) (c : C) (β : B.Member → F128)
    (rounds : OracleTranscript B.roundsSpec) (sent : B.SentOut) :
    (((drawStage C Pre Post ε).seq B.stage input).script x).eval d
        ((drawStage C Pre Post ε).seqTranscript B.stage ⟨c, ⟨⟩⟩ (B.transcript β rounds sent)) =
      let y := input ⟨x, c⟩
      let claim := B.combinedClaim y β
      let tr := B.decode claim rounds
      let r := B.point tr
      let v' := B.finalValue claim tr
      (B.roundChecks claim tr ++ [⟨"terminal", decide (B.Terminal y r β v' sent)⟩],
        B.makeOutput y (B.points y r) β sent (B.residual y r β v' sent), d) := by
  erw [Stage.eval_seq]
  erw [show ((drawStage C Pre Post ε).script x).eval d ⟨c, ⟨⟩⟩ = ([], ⟨x, c⟩, d) from rfl]
  dsimp only
  erw [Batch.eval_stage]
  exact Prod.ext (List.nil_append _) rfl

end BinaryJoltQed.Piop.Stages
