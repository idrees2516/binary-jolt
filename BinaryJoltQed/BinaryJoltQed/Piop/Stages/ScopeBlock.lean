import BinaryJoltQed.Piop.Stages.Scope
import BinaryJoltQed.Piop.Stages.Seq

/-!
# The data and the checks along a block of stages

A `protocol` block of `n` stages has three facts besides soundness and completeness: it keeps the
committed data, its errors along every path add up, and the verifier's checks are those of the
stages in order. This file gives the steps that make the first and the last of these one line per
`run` line, so that the proof of a long block grows linearly with the number of lines and
never unfolds a stage.

* `Stage.Cert.keeps_bind`: a `run` line keeps the data when the rest of the block does. A block
  of `n` stages keeps the data by `n` nested steps, the last one at the `output` line (`rfl`).
* `Stage.Cert.eval_bind`: a `run` line evaluates to the checks of its stage, then those of the
  rest of the block at the stage's output. With the step of the last line
  (`Stage.Cert.eval_bind_output`), the checks of a block are `l₁ ++ (l₂ ++ (… ++ lₙ))`, each
  `lᵢ` the evaluation of a stage: the form of an `eval_` theorem that lists the stages' checks.
* `eval_run_of`, `eval_output_of`: the same two steps when the stage's evaluation is already
  written out, as `(c, y, d)`. An `eval_` theorem that writes every check as a formula, as ArkLib's
  `eval_spartan` does, nests one `eval_run_of` per `run` line, each fed with that stage's own
  `eval_` lemma, and ends with `eval_output_of`, so no rewrite walks the checks of earlier lines.
* `Stage.eval_seq_keeps`: the same for two stages composed with `Stage.seq` rather than written
  as two `run` lines.

The errors add up by `Stage.Cert.sum_errThen_le`, one step per `run` line, and
`Stage.Cert.sum_errThenOutput_le` at the last.

## Main statements

* `Stage.Cert.keeps_bind`: a `run` line followed by a rest that keeps the data keeps it.
* `Stage.Cert.eval_bind`: the checks of a `run` line followed by the rest of a block.
* `Stage.Cert.eval_bind_output`: the checks and the output of the last `run` line and the
  `output` line.
* `eval_run_of`: the checks `c ++ c'` of a `run` line whose stage evaluates to `(c, y, d)`,
  followed by a rest that evaluates to `(c', z)` at `y`.
* `eval_output_of`: the checks `c`, the output `y` and the data `d` of the last `run` line and
  the `output` line, when the stage evaluates to `(c, y, d)`.
* `Stage.eval_seq_keeps`: the checks of two stages in sequence when the first keeps the data.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp

variable {O : OracleBundle} {In Out B : Type} {q : OracleProtocolSpec}

/-- **A `run` line keeps the committed data when the rest of the block does.** A certified stage
keeps the data on every transcript (`Stage.Cert.keeps`), so the rest `k` runs on the data `d`
the block was given. -/
theorem Stage.Cert.keeps_bind {s : Stage O In Out} (cs : s.Cert) {x : In} {d : O.Data}
    {k : Out → Choreo .oracle (.base O) O Unit Unit B q}
    (hk : ∀ y tr, ((k y).eval d tr).2.2 = d) (tr : OracleTranscript (s.spec.append fun _ => q)) :
    (((s.script x).bind k).eval d tr).2.2 = d :=
  eval_bind_keeps (cs.keeps x d) hk tr

/-- **The checks of the last `run` line and the `output` line**: on the transcript `tr₁` of the
last stage `s`, the checks and the output claims of `s`, and the data the block was given. The
`output` line makes no check, and `s` keeps the data. -/
theorem Stage.Cert.eval_bind_output {s : Stage O In Out} (cs : s.Cert) (x : In) (d : O.Data)
    (tr₁ : OracleTranscript s.spec) :
    ((s.script x).bind fun u => outputLine u).eval d
        (Generic.Transcript.append _ (fun _ => _) tr₁ ⟨⟩) =
      (((s.script x).eval d tr₁).1, ((s.script x).eval d tr₁).2.1, d) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [cs.keeps x d tr₁]
  exact Prod.ext (List.append_nil _) rfl

/-- **The checks of a `run` line followed by the rest of a block**: on the transcripts `tr₁` of
the stage `s` and `tr` of the rest `k`, the checks of `s`, then those of `k` at the output of
`s`; the rest's output and data come out. The stage keeps the committed data, so the rest runs on
the data it was given. -/
theorem Stage.Cert.eval_bind {s : Stage O In Out} (cs : s.Cert)
    (k : Out → Choreo .oracle (.base O) O Unit Unit B q) (x : In) (d : O.Data)
    (tr₁ : OracleTranscript s.spec) (tr : OracleTranscript q) :
    ((s.script x).bind k).eval d (Generic.Transcript.append _ (fun _ => _) tr₁ tr) =
      (((s.script x).eval d tr₁).1 ++ ((k ((s.script x).eval d tr₁).2.1).eval d tr).1,
        ((k ((s.script x).eval d tr₁).2.1).eval d tr).2) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [cs.keeps x d tr₁]

/-- **A `run` line whose stage evaluates to `(c, y, d)`, followed by a rest that evaluates to
`(c', z)` at `y`**: the checks `c ++ c'` and the rest's output and data. This is
`Stage.Cert.eval_bind` with both evaluations already written out, so that a block's checks are
proved by nesting one step per `run` line. -/
theorem eval_run_of {s : Stage O In Out} {k : Out → Choreo .oracle (.base O) O Unit Unit B q}
    {x : In} {d : O.Data} {tr₁ : OracleTranscript s.spec} {tr : OracleTranscript q} {c c'}
    {y : Out} {z} (h : (s.script x).eval d tr₁ = (c, y, d)) (hk : (k y).eval d tr = (c', z)) :
    ((s.script x).bind k).eval d (Generic.Transcript.append _ (fun _ => _) tr₁ tr) =
      (c ++ c', z) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [h]
  dsimp only
  rw [hk]

/-- **The last `run` line and the `output` line, when the stage evaluates to `(c, y, d)`**: the
checks `c`, the output `y` and the data `d`. The `output` line makes no check. -/
theorem eval_output_of {s : Stage O In Out} {x : In} {d : O.Data} {tr₁ : OracleTranscript s.spec}
    {c} {y : Out} (h : (s.script x).eval d tr₁ = (c, y, d)) :
    ((s.script x).bind fun u => outputLine u).eval d
        (Generic.Transcript.append _ (fun _ => _) tr₁ ⟨⟩) = (c, y, d) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [h]
  exact Prod.ext (List.append_nil c) rfl

/-- **The checks of two stages in sequence when the first keeps the committed data**: those of
`Stage.eval_seq`, with the second stage run on the data `d` the block was given. -/
theorem Stage.eval_seq_keeps {Mid Mid' : Type} {s₁ : Stage O In Mid} (c₁ : s₁.Cert)
    (s₂ : Stage O Mid' Out) (input : Mid → Mid') (x : In) (d : O.Data)
    (tr₁ : OracleTranscript s₁.spec) (tr₂ : OracleTranscript s₂.spec) :
    ((s₁.seq s₂ input).script x).eval d (s₁.seqTranscript s₂ tr₁ tr₂) =
      (((s₁.script x).eval d tr₁).1 ++
          ((s₂.script (input ((s₁.script x).eval d tr₁).2.1)).eval d tr₂).1,
        ((s₂.script (input ((s₁.script x).eval d tr₁).2.1)).eval d tr₂).2.1,
        ((s₂.script (input ((s₁.script x).eval d tr₁).2.1)).eval d tr₂).2.2) := by
  rw [Stage.eval_seq]
  dsimp only
  rw [c₁.keeps]

end BinaryJoltQed.Piop.Stages
