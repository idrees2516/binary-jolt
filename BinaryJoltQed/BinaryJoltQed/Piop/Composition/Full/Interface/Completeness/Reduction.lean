import BinaryJoltQed.Piop.Composition.Full.Interface.Completeness.Steps
import BinaryJoltQed.Piop.Composition.Full.Sound.JointMessage
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.RouteFree
import BinaryJoltQed.Piop.Composition.Full.Headline

/-!
# Completeness of a stage table's reduction from the honest run after the message

The reduction of a stage table (`FullProtocolParts.reduction`) pairs the honest prover, which
sends the honest witness message and follows the verifier at the honest route, with the verifier
at the default route. Where the host batches and every extension stage ignore the route, the
two verifiers have the same public part (`fullRemaining_routeFree`), so the reduction runs as the
joint run of one script at the honest route (`FullProtocolParts.runOutcome_eq_jointRun`).

That script sends the message and then runs the verifier after the message on the input data and
the message. So the reduction is complete up to `ε` on a set of inputs when, on each, the honest
run of the verifier after the message accepts except with probability at most `ε`
(`FullProtocolParts.completeness_of_restSuccess`). With `Schedule.fullRemaining_success` that
probability is bounded by the stages' errors.

## Main results

* `FullProtocolParts.runOutcome_eq_jointRun`: the reduction runs as the joint run at the honest
  route.
* `FullProtocolParts.completeness_of_restSuccess`: completeness of the reduction from the honest
  run of the verifier after the message.
* `FullProtocolParts.completeness_of_stagesComplete`: completeness of the reduction from the
  honest facts of its stages (`FullProtocolParts.StagesComplete`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive Interaction PFunctor FreeM OracleComp
open Spec.Full.Epoch1 (Shape)

namespace FullProtocolParts

variable (P : FullProtocolParts) (s : Shape) (hh : (P.batches s).RouteFree)
  (he : ∀ st, (P.extensions s st).RouteFree)

include hh he in
/-- **The reduction runs as the joint run at the honest route.** The verifier at the default route
has the public part of the verifier at the honest route, since the route changes no public step
of the stage table (`fullRemaining_routeFree`). -/
theorem runOutcome_eq_jointRun (x : PublicStatement s) (d : (programBundle s).Data)
    (w : Spec.Full.Epoch1.Witness s) :
    (P.reduction s).runOutcome x d w =
      Choreo.jointRun (withMessage (P.remainingAt s (P.honestRoute s (x, d) w))) x d
        (honestMessage s (P.sheets s (x, d) w) w.2) := by
  have hv : Choreo.oracleVerifier (P.verifier s) =
      Choreo.oracleVerifier (withMessage (P.remainingAt s (P.honestRoute s (x, d) w))) :=
    Choreo.oracleVerifier_eq_of_toPublic_eq _ _ fun y => by
      simp only [verifier, withMessage]
      erw [Choreo.toPublic_bind, Choreo.toPublic_bind]
      congr 1
      funext _ mid
      exact (Schedule.fullRemaining_routeFree s.derivedFacts s hh he _ _ mid).symm
  unfold reduction
  rw [hv]
  exact Choreo.oracleReduction_runOutcome_eq_jointRun _ x d _

/-- Uniform draws after a first message agree in distribution with uniform draws of the rest. -/
private theorem uniformDraw_afterFirst_rest {M : Type} {I : OracleInterface M}
    {rest : OracleProtocolSpec}
    [u : Choreo.HasUniformChallenges (OracleProtocolSpec.oracle M I rest)]
    [u' : Choreo.HasUniformChallenges rest] (c : ChallengeNode oracleRoles rest) :
    EvalDistEq (Choreo.uniformDraw _ (Transport.afterFirst M I c)) (Choreo.uniformDraw rest c) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let _ : MeasurableSpace (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest)
    (Transport.afterFirst M I c)) := ⊤
  let _ : MeasurableSpace (challengeSpec oracleRoles rest c) := ⊤
  exact (u.uniform.evalDist_draw _).trans (u'.uniform.evalDist_draw c).symm

/-- **Sending the message first keeps the honest success probability.** The honest run of the
script that sends the message `e` and then runs `rem` accepts as often as the honest run of `rem`
on the input data and `e`, under uniform draws of each. -/
theorem honestSuccess_withMessage {W : OracleProtocolSpec} [Choreo.HasUniformChallenges W]
    (rem : AfterMessage (PublicStatement s) (programBundle s) s W)
    (u : Choreo.HasUniformChallenges (withMessageSpec s W)) (x : PublicStatement s)
    (d : (programBundle s).Data) (e : WitnessMessage s) :
    Integer.honestSuccess (withMessage rem x) (@Choreo.uniformDraw _ u) e d true Set.univ =
      Schedule.restSuccess (B := committedBundle s) (rem x) (d, e) := by
  have run : (withMessage rem x).jointRunAux e d true = _ :=
    Transport.jointRun_attachWitness_bind (I := messageInterface s) rem x d e
  unfold Integer.honestSuccess Schedule.restSuccess
  rw [run]
  erw [simulateQ_map, Transport.simulateQ_draw_liftChalOracle, prEvent_map]
  let _ : MeasurableSpace (Outcome Choreo.Mode.oracle.roles W
    (fun _ => (Unit × OracleBundle.empty.Data) × Unit) (Unit × OracleBundle.empty.Data)) := ⊤
  refine EvalDistEq.of_evalDist_eq (evalDist_simulateQ_congr _ _ (fun q => ?_) _) _
  rcases q with q | c
  · exact EvalDistEq.rfl
  · exact uniformDraw_afterFirst_rest (M := WitnessMessage s) (I := messageInterface s)
      (rest := W) (u := u) c

include hh he in
/-- **Completeness of the reduction from the honest run after the message.** Suppose that on
every input of `S`, the honest run of the verifier after the witness message, at the honest
route and on the input data with the honest message, accepts except with probability at most
`ε`. Then the reduction is complete up to `ε` on `S`, under any uniform draws.
`crates/binary-jolt-prover/src/prover.rs::prove`,
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem completeness_of_restSuccess (S : Set (FullInput s × Spec.Full.Epoch1.Witness s))
    (ε : ℝ≥0∞)
    (h : ∀ x d w, ((x, d), w) ∈ S →
      1 - ε ≤ Schedule.restSuccess (B := committedBundle s)
        (P.remainingAt s (P.honestRoute s (x, d) w) x)
        (d, honestMessage s (P.sheets s (x, d) w) w.2))
    (u : Choreo.HasUniformChallenges (P.spec s)) :
    (P.reduction s).completeness (.ofStateless ⟨@Choreo.uniformDraw _ u⟩) S Set.univ ε := by
  rintro ⟨x, d⟩ w hw
  have key := (Integer.complete_iff_honestSuccess
    (withMessage (P.remainingAt s (P.honestRoute s (x, d) w))) (@Choreo.uniformDraw _ u)
    {((x, d), honestMessage s (P.sheets s (x, d) w) w.2)} Set.univ ε).2
    (by
      rintro _ _ ⟨⟩
      rw [honestSuccess_withMessage]
      exact h x d w hw) (x, d) _ rfl
  dsimp only at key ⊢
  rw [Choreo.oracleReduction_runOutcome_eq_jointRun] at key
  rwa [P.runOutcome_eq_jointRun s hh he]

/-- **The honest facts of the stages of `P` at `s`** on the inputs `S`, up to the error `ε`. An
invariant `inv` is read before each suffix of the body. Each host stage and each extension stage
that runs at `s` completes from the invariant before it to the invariant before the next stage,
up to its error `err` (`host`, `extension`). A stage that does not run keeps the invariant
(`skip`). The host's start value satisfies the invariant on every honest input (`start`). The
closing script accepts up to `closeErr` from every value after the body (`close`). The errors
sum to at most `ε` (`error_le`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-prover/src/prover.rs::prove` -/
structure StagesComplete (S : Set (FullInput s × Spec.Full.Epoch1.Witness s)) (ε : ℝ≥0∞) where
  /-- The invariant before each suffix of the body. -/
  inv : List Schedule.Stage → P.Route s × PublicStatement s → (committedBundle s).Data →
    P.Carried s → Prop
  /-- The error of each stage. -/
  err : Schedule.Stage → ℝ≥0∞
  /-- The error of the closing script. -/
  closeErr : ℝ≥0∞
  /-- Each host stage that runs completes up to its error. -/
  host : ∀ st rest, st :: rest <:+ Schedule.Stage.body → st.runs s.derivedFacts s = true →
    st.isExtension = false →
    ((P.batches s).hostStep st).CompletesUpTo (inv (st :: rest)) (inv rest) (err st)
  /-- Each extension stage that runs completes up to its error. -/
  extension : ∀ st rest, st :: rest <:+ Schedule.Stage.body →
    st.runs s.derivedFacts s = true → st.isExtension = true →
    (P.extensions s st).CompletesUpTo (inv (st :: rest)) (inv rest) (err st)
  /-- A stage that does not run keeps the invariant. -/
  skip : ∀ st rest, st :: rest <:+ Schedule.Stage.body → st.runs s.derivedFacts s = false →
    ∀ i d x, inv (st :: rest) i d x → inv rest i d x
  /-- The start value satisfies the invariant on every honest input. -/
  start : ∀ x d w, ((x, d), w) ∈ S →
    inv Schedule.Stage.body (P.honestRoute s (x, d) w, x)
      (d, honestMessage s (P.sheets s (x, d) w) w.2)
      ((P.batches s).start (P.honestRoute s (x, d) w, x))
  /-- The closing script accepts up to `closeErr` after the body. -/
  close : ∀ i d y, inv [] i d y →
    1 - closeErr ≤ @Schedule.restSuccess _ (P.batches s).closeWire (P.batches s).closeUniform
      ((P.batches s).close i y) d
  /-- The errors sum to at most `ε`. -/
  error_le : (Schedule.Stage.body.map err).sum + closeErr ≤ ε

include hh he in
/-- **Completeness of the reduction from its stages' honest facts.** Where the host batches and
the extension stages ignore the route, the honest facts of the stages on `S` up to `ε` make the
reduction complete up to `ε` on `S`, under any uniform draws.
`crates/binary-jolt-prover/src/prover.rs::prove`,
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem completeness_of_stagesComplete {S : Set (FullInput s × Spec.Full.Epoch1.Witness s)}
    {ε : ℝ≥0∞} (F : P.StagesComplete s S ε) (u : Choreo.HasUniformChallenges (P.spec s)) :
    (P.reduction s).completeness (.ofStateless ⟨@Choreo.uniformDraw _ u⟩) S Set.univ ε := by
  refine P.completeness_of_restSuccess s hh he S ε (fun x d w hw => ?_) u
  refine (tsub_le_tsub_left F.error_le 1).trans
    (Schedule.fullRemaining_success s.derivedFacts s (P.batches s) (P.extensions s) F.inv F.err
      F.closeErr _ _ (fun st rest hsuf => ?_) (F.start x d w hw) (F.close _ _))
  unfold Schedule.guardedStep Schedule.stageStep
  cases hr : st.runs s.derivedFacts s
  · exact (Schedule.Step.completesUpTo_pass _).mono (fun _ _ _ hx => hx)
      (F.skip st rest hsuf hr) bot_le
  · cases hx : st.isExtension
    · exact F.host st rest hsuf hr hx
    · exact F.extension st rest hsuf hr hx

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
