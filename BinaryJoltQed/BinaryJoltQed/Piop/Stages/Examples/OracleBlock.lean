import BinaryJoltQed.Piop.Stages.Oracle.Scope
import BinaryJoltQed.Piop.Stages.Scope
import BinaryJoltQed.Piop.Stages.Examples.CommitThenRead

/-!
# Example: a flat block of two oracle stages and a stage

This file is an example of the form of a protocol whose first lines are oracle stages, not a part
of Binary Jolt's verifier. It has the shape of the front of the integer extension, whose prover
commits an auxiliary oracle (`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204`,
`commit_stream`) that later lines read, followed by stages over the extended data. Let `Inv` be a
claim about the committed data, and let the honest prover commit `honest ρ d : X` at the input
claim `ρ`.

```
protocol
  input ρ
  run ρ₁ ← fun _ => (auxCommit X Inv honest).script ρ         -- O → O.sum aux
  run ρ₂ ← fun _ => (readStage X Inv honest test).script ρ₁   -- checks test ρ₁ aux
  run r, oracles o ← fun _ => (drawChallenge _).script ()     -- a stage over O.sum aux
  output (ρ₂, r), oracles o
```

The first line changes the committed data from `O` to `O.sum aux`, the second is an oracle stage
whose completeness claims say that `aux` is honest, and the third is a stage. The certificate
(`oracleBlockStage_cert`) is proved one line at a time with the steps of `Oracle/Scope.lean`
for the two oracle stages and of `Scope.lean` for the stage, without `OStage.seq`: soundness by
`OStage.Cert.bindScope` twice and `Stage.Cert.bindScope`, completeness by
`OStage.Cert.bindComplete`, then `OStage.Cert.bindCompleteAt` into the stage, which never fails
an honest run.

## Main definitions

* `auxCommit`: the commitment of `aux`.
* `oracleBlockSpec`, `oracleBlockTranscript`: the messages and challenges of the block, and its
  transcript from the transcripts of the three lines.
* `oracleBlock`: the block, one `protocol` script; `oracleBlockStage`: the block as an oracle
  stage.

## Main statements

* `oracleBlock_eq_bind`: the block is its three lines and the `output` line, by `rfl`.
* `eval_oracleBlock`: the verifier's checks are those of the three lines, in order.
* `oracleBlockStage_cert`: the block is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle} (X : Type) (Inv : O.Data → Prop) (honest : F128 → O.Data → X)
  (test : F128 → X → Bool)

/-- **The commitment of `aux`**: the prover commits `aux`, honestly `honest ρ d`, and `Inv` of the
earlier data passes on, for soundness and for completeness. -/
abbrev auxCommit : OStage O (O.sum (auxBundle X)) F128 F128 :=
  commitOracleStage X OracleInterface.instDefault honest (fun _ d => Inv d) fun _ d => Inv d

/-- The messages and challenges of the block: the commitment, the check of `aux` (none), the draw
and the `output` line. -/
abbrev oracleBlockSpec : OracleProtocolSpec :=
  (auxCommit X Inv honest).spec.append fun _ =>
    (readStage X Inv honest test).spec.append fun _ =>
      (drawChallenge (O.sum (auxBundle X))).specThenOutput

/-- **The block**: the commitment of `aux`, the check `test ρ aux`, and a draw `r` over the
extended data. It outputs `ρ` and `r`. -/
def oracleBlock : Choreo.OracleScript F128 O (F128 × F128) (O.sum (auxBundle X))
    (oracleBlockSpec X Inv honest test) Unit Unit :=
  protocol
    input ρ
    run ρ₁ ← fun _ => (auxCommit X Inv honest).script ρ
    run ρ₂ ← fun _ => (readStage X Inv honest test).script ρ₁
    run r, oracles o ← fun _ => (drawChallenge (O.sum (auxBundle X))).script ()
    output (ρ₂, r), oracles o

/-- **The block as an oracle stage**, from `Inv` of the committed data to `Inv` of the earlier
data and the test of `aux`. Each challenge is charged by the line that draws it, and an honest run
fails only if one of the two oracle stages fails. -/
def oracleBlockStage : OStage O (O.sum (auxBundle X)) F128 (F128 × F128) where
  spec := oracleBlockSpec X Inv honest test
  script := oracleBlock X Inv honest test
  keep := Prod.fst
  Pre _ d := Inv d
  Post y e := Inv e.1 ∧ test y.1 e.2 = true
  err := (auxCommit X Inv honest).errThen <| (readStage X Inv honest test).errThen
    (drawChallenge (O.sum (auxBundle X))).errThenOutput
  errBound := (auxCommit X Inv honest).errBound + (readStage X Inv honest test).errBound +
    (drawChallenge (O.sum (auxBundle X))).errBound
  cErrBound := (auxCommit X Inv honest).cErrBound + (readStage X Inv honest test).cErrBound

/-- **The block is three `run` lines and the output line**, by definition. -/
theorem oracleBlock_eq_bind (ρ : F128) :
    oracleBlock X Inv honest test ρ =
      ((auxCommit X Inv honest).script ρ).bind fun ρ₁ =>
        ((readStage X Inv honest test).script ρ₁).bind fun ρ₂ =>
          ((drawChallenge (O.sum (auxBundle X))).script ()).bind fun r => outputLine (ρ₂, r) :=
  rfl

/-- **The transcript of the block**: the transcripts of the commitment (`trCommit`), of the check
(`trRead`) and of the draw (`trDraw`), in order. -/
def oracleBlockTranscript (trCommit : OracleTranscript (auxCommit X Inv honest).spec)
    (trRead : OracleTranscript (readStage X Inv honest test).spec)
    (trDraw : OracleTranscript (drawChallenge (O.sum (auxBundle X))).spec) :
    OracleTranscript (oracleBlockSpec X Inv honest test) :=
  Generic.Transcript.append _ (fun _ => _) trCommit <|
    Generic.Transcript.append _ (fun _ => _) trRead <|
      Generic.Transcript.append _ (fun _ => _) trDraw ⟨⟩

/-- **The verifier's checks**, in transcript order: those of the commitment (none), of the check
of `aux` on the extended data that the commitment outputs, and of the draw (none). The draw keeps
the data that the check outputs, and the block outputs it. -/
theorem eval_oracleBlock (ρ : F128) (d : O.Data)
    (trCommit : OracleTranscript (auxCommit X Inv honest).spec)
    (trRead : OracleTranscript (readStage X Inv honest test).spec)
    (trDraw : OracleTranscript (drawChallenge (O.sum (auxBundle X))).spec) :
    (oracleBlock X Inv honest test ρ).eval d
        (oracleBlockTranscript X Inv honest test trCommit trRead trDraw) =
      let commit := ((auxCommit X Inv honest).script ρ).eval d trCommit
      let read := ((readStage X Inv honest test).script commit.2.1).eval commit.2.2 trRead
      let draw := ((drawChallenge (O.sum (auxBundle X))).script ()).eval read.2.2 trDraw
      (commit.1 ++ (read.1 ++ draw.1), (read.2.1, draw.2.1), read.2.2) := by
  rw [oracleBlock_eq_bind, oracleBlockTranscript, eval_ostage_bind, eval_ostage_bind]
  erw [Choreo.eval_bind]
  exact Prod.ext (congrArg (_ ++ ·) (congrArg (_ ++ ·) (List.append_nil _)))
    (Prod.ext rfl (drawChallenge_cert.keeps () _ trDraw))

/-- **The block is certified** when the honest oracle passes the test. Soundness: `Inv` passes
the commitment, the check reads it at the extended data and adds the test, and the draw passes
both in its frame. Completeness: the commitment leaves `aux` honest, which the check needs, and
the draw needs nothing; the errors of the commitment and of the check add, and the draw adds
none. -/
theorem oracleBlockStage_cert (passes : ∀ ρ d, test ρ (honest ρ d) = true) :
    (oracleBlockStage X Inv honest test).Cert := by
  have commit := commitOracleStage_cert X OracleInterface.instDefault honest (fun _ d => Inv d)
    fun _ d => Inv d
  have read := readStage_cert X Inv honest test passes
  have draw := drawChallenge_cert (O := O.sum (auxBundle X))
  have block (ρ : F128) : (oracleBlockStage X Inv honest test).script ρ = _ :=
    oracleBlock_eq_bind X Inv honest test ρ
  refine OStage.Cert.of_inputs (fun ρ d tr => ?_) (fun ρ d pre => ?_) (fun ρ d => ?_)
    fun path => ?_
  · rw [block]
    exact commit.keep_eval_bind (keepRest := id) (fun _ e tr => eval_bind_keeps (read.keeps _ e)
      (fun _ => eval_bind_keeps (draw.keeps () e) fun _ _ => rfl) tr) ρ d tr
  · rw [block]
    refine commit.bindComplete pre fun ρ₁ e keep₁ post₁ => ?_
    refine read.bindCompleteAt post₁ fun ρ₂ e' keep₂ post₂ => ?_
    refine draw.bindComplete trivial fun r _ => ?_
    subst keep₂
    exact completeAt_output ⟨keep₁, post₂⟩
  · rw [block]
    refine commit.bindScope (frame := True) (fun h => h.1) fun ρ₁ e _ => ?_
    refine read.bindScope (frame := True) id fun ρ₂ e' _ => ?_
    exact draw.bindScope (frame := (readStage X Inv honest test).Post ρ₂ e')
      (fun h => ⟨h.2, trivial⟩) fun r => soundAt_output fun h => ⟨trivial, h⟩
  · exact (commit.sum_errThen_le (read.sum_errThen_le draw.sum_errThenOutput_le) path).trans_eq
      (add_assoc _ _ _).symm

end BinaryJoltQed.Piop.Stages.Examples
