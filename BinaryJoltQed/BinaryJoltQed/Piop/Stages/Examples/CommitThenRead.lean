import BinaryJoltQed.Piop.Stages.OracleStageSeq
import BinaryJoltQed.Piop.Stages.Examples.DrawThenSumcheck

/-!
# Example: a draw, a commitment, and a check of the committed oracle

This file is an example of the form of a protocol over oracle stages, not a part of Binary Jolt's
verifier. It has the shape of the front of the integer extension, where the verifier draws, the
prover commits an auxiliary oracle (`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204`,
`commit_stream`), and a later stage reads it. Let `Inv` be a claim about the committed data, and
let the honest prover commit `honest ρ d : X` at the challenge `ρ`.

1. `drawChallenge`, beside `Inv`: the verifier draws `ρ`.
2. `commitOracleStage`: the prover commits `aux`, honestly `honest ρ d`.
3. `readStage`: the verifier reads `aux` and checks `test ρ aux`.

The certificate (`commitThenRead_cert`) is two uses of `OStage.Cert.seq`. The soundness link into
the check asks only `Inv` of the earlier data and nothing of `aux`, and the completeness link
passes `aux = honest ρ d` forward, where the check needs it. If the commitment's soundness claims
said `aux = honest ρ d`, the soundness link would ask `Inv d → aux = honest ρ d` for every `aux`.
For any `d` with `Inv d` this fails as soon as `X` has two values: the check must be sound
whatever the prover committed.

## Main definitions

* `readStage`: the check of the committed oracle.
* `commitThenRead`: the three stages in sequence.

## Main statements

* `readStage_cert`: the check is certified with error zero.
* `commitThenRead_cert`: the sequence is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} (X : Type) (Inv : O.Data → Prop) (honest : F128 → O.Data → X)
  (test : F128 → X → Bool)

/-- The committed oracle `X`, read whole by one query. -/
abbrev auxBundle : OracleBundle := OracleBundle.of X OracleInterface.instDefault

/-- The verifier of the check: it queries the committed oracle and checks `test ρ aux`. -/
abbrev readScript (ρ : F128) :
    Choreo .oracle (.base (O.sum (auxBundle X))) (O.sum (auxBundle X)) Unit Unit F128
      OracleProtocolSpec.done :=
  .finish (OracleMap.id _) <|
    .queryThen (c := .base (O.sum (auxBundle X))) (o := ⟨X, OracleInterface.instDefault⟩)
      (OracleMap.snd O (auxBundle X)) () fun aux => .checkThen "aux" (test ρ aux) (.pure ρ)

/-- **The check of the committed oracle.** At the challenge `ρ`, the verifier queries the
committed oracle `aux`, checks `test ρ aux` and passes `ρ` on. For soundness it reads `Inv` of the
earlier data and adds the test; for completeness it also needs that `aux` is honest. -/
def readStage : OStage (O.sum (auxBundle X)) (O.sum (auxBundle X)) F128 F128 where
  spec := OracleProtocolSpec.done
  script := readScript X test
  keep := id
  Pre _ e := Inv e.1
  Post ρ e := Inv e.1 ∧ test ρ e.2 = true
  CompletePre ρ e := Inv e.1 ∧ e.2 = honest ρ e.1
  CompletePost ρ e := Inv e.1 ∧ test ρ e.2 = true
  err _ := 0
  errBound := 0

/-- The honest run of the check accepts when the committed oracle passes the test, and keeps
the data. -/
theorem readScript_completeAt {ρ : F128} {e : (O.sum (auxBundle X)).Data}
    (ok : test ρ e.2 = true) :
    CompleteAt (readScript X test ρ) e fun y e' => y = ρ ∧ e' = e := by
  intro obs hobs
  rw [Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst hobs
  refine ⟨?_, rfl, rfl⟩
  change (if (true && (test ρ e.2 && true)) = true then some (ρ, e) else none) = some (ρ, e)
  rw [ok]
  rfl

/-- **The check of the committed oracle is certified** when the honest oracle passes the test. A
run from a false `Inv` ends with `Inv` false, since the data is kept; a run from a true `Inv`
needs no bound. -/
theorem readStage_cert (passes : ∀ ρ d, test ρ (honest ρ d) = true) :
    (readStage X Inv honest test).Cert where
  keeps _ _ _ := rfl
  complete ρ e pre := by
    obtain ⟨inv, aux⟩ := pre
    have ok : test ρ e.2 = true := aux ▸ passes ρ e.1
    refine (CompleteAt.toErrAt (s := (readStage X Inv honest test).script ρ)
      (readScript_completeAt X test ok)).mono le_rfl fun _ _ h => ?_
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, inv, ok⟩
  sound ρ e := by
    by_cases held : Inv e.1
    · exact SoundAt.of_holds held
    · exact SoundAt.impossible fun _ h => held h.1
  bound _ := by simp [readStage]

/-- **A draw, a commitment, and a check of the committed oracle**, in sequence. -/
def commitThenRead : OStage O (O.sum (auxBundle X)) Unit F128 :=
  (((OStage.ofStage (drawChallenge O)).beside Inv).seq
    (commitOracleStage X OracleInterface.instDefault honest (fun _ d => Inv d) fun _ d => Inv d)
    id).seq (readStage X Inv honest test) id

/-- **The sequence is certified** when the honest oracle passes the test. Into the commitment,
`Inv` passes both ways. Into the check, completeness passes `Inv` and `aux = honest ρ d` forward,
and soundness passes `Inv` back, with nothing asked of `aux`. -/
theorem commitThenRead_cert (passes : ∀ ρ d, test ρ (honest ρ d) = true) :
    (commitThenRead X Inv honest test).Cert :=
  ((drawChallenge_cert.toOStage.beside Inv).seq
      (commitOracleStage_cert X OracleInterface.instDefault honest (fun _ d => Inv d)
        fun _ d => Inv d)
      (fun _ _ h => h.2) fun _ _ h => ⟨trivial, h⟩).seq
    (readStage_cert X Inv honest test passes) (fun _ _ h => h) fun _ _ h => h

end BinaryJoltQed.Piop.Stages.Examples
