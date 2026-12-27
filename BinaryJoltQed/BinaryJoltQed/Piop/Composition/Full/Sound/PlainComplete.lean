import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Transport.Reader
import BinaryJoltQed.Piop.Composition.Full.Instances.Plain
import BinaryJoltQed.Piop.Composition.Full.Sound.JointMessage

/-!
# Completeness of today's script behind the full witness message

The epoch-1 reduction and the plain parts' reduction pair an honest prover at the honest route
with a verifier at the public defaults. The epoch-1 verifier decides the same way at every route
(`PublicVerifier.decisionOn_run_eq_defaultRun`), and so does the verifier that sends the full
witness message and runs `plainRemaining`, which reads the epoch-1 verifier through the
projection of the message onto the sheets (`withMessage_agrees`). So each reduction runs as the
joint run of one script at the honest route (`binaryJolt_runOutcome`,
`withMessageReduction_runOutcome`).

The joint run of the full script differs from the epoch-1 one only in the first message of the
transcript: the full message carries the advice table, and the program input oracle is not read
(`Transport.evalDistEq_jointRun_firstMessage`). Completeness reads the verdict and the prover's
output, so the two reductions have the same completeness error on matching inputs
(`withMessage_complete`). The plain parts' wire is the epoch-1 wire after the sheet message only as
a theorem, so the parts' reduction is reached along that equality (`plainParts_complete`).

## Main results

* `withMessage_agrees`: the full verifier of `plainRemaining` decides the same way at every route.
* `withMessageReduction`: the full reduction of a verifier after the witness message, the prover
  at a route. The plain parts' reduction is one.
* `binaryJolt_runOutcome`, `withMessageReduction_runOutcome`: both reductions run as joint runs
  at the prover's route.
* `withMessage_complete`: completeness of the epoch-1 reduction gives completeness of the full
  reduction that runs `plainRemaining`, at the same error.
* `withMessageReduction_complete_cast`: completeness along the equality of the wires.
* `plainParts_complete`: the same for the plain parts' reduction at a plain shape.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction OracleComp
open scoped ENNReal
open Spec.Full.Epoch1 (Shape)
open Schedule
open BinaryJoltQed.Piop.Composition.Epoch1
open UnreservedVerifier (zeroRoute)

variable {s : Shape} (f : PublicStatement s → Spec.Epoch1.Instance s.core)
  (cursor : Integer.LaneCursor)

/-- **The full verifier of today's script decides the same way at every route.** At the lane
cursor `cursor` of the prime phase and the route `r`, the verifier that sends the full witness
message and runs `plainRemaining` decides as the same verifier at the public defaults: each
decides as the epoch-1 verifier at its route on the transcript with the message projected onto
the sheets (`Transport.decisionOn_firstMessage`), and the epoch-1 verifier ignores the route
(`PublicVerifier.decisionOn_run_eq_defaultRun`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem withMessage_agrees (r : PlainRoute) :
    OracleVerifier.Agrees (Choreo.oracleVerifier (withMessage (plainRemaining f cursor r.1 r.2)))
      (Choreo.oracleVerifier
        (withMessage (plainRemaining f cursor (fun _ => 0) zeroRoute))) := by
  intro x d tr
  exact (Transport.decisionOn_firstMessage Prod.fst (PublicVerifier.remaining cursor r.1 r.2) f
      (sheetMap s) (fun _ => ()) (fun _ _ => rfl) x d tr).trans
    ((PublicVerifier.decisionOn_run_eq_defaultRun cursor r.1 r.2 (f x) () _).trans
      (Transport.decisionOn_firstMessage Prod.fst
        (PublicVerifier.remaining cursor (fun _ => 0) zeroRoute)
        f (sheetMap s) (fun _ => ()) (fun _ _ => rfl) x d tr).symm)

/-- **The epoch-1 reduction runs as the joint run at the honest route.** At the lane cursor
`cursor`, on the instance `i` and the sheets `w`, the honest prover runs `PublicVerifier.run` at
the pointers and the crossing route of `w`, and the verifier at the public defaults decides as
the verifier at that route. -/
theorem binaryJolt_runOutcome {c : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance c)
    (w : c.Sheets) :
    (Epoch1.binaryJoltReduction c cursor).runOutcome i () w =
      Choreo.jointRun (PublicVerifier.run cursor (honestPointer i w) (honestRoute i w)) i () w := by
  have agrees : OracleVerifier.Agrees (Choreo.oracleVerifier (Epoch1.binaryJolt c cursor))
      (Choreo.oracleVerifier
        (PublicVerifier.run (s := c) cursor (honestPointer i w) (honestRoute i w))) :=
    fun i' d tr => (PublicVerifier.decisionOn_run_eq_defaultRun cursor (honestPointer i w)
      (honestRoute i w) i' d tr).symm
  have run := agrees.run_eq i () (Epoch1.binaryJoltProver c cursor i () w)
  have joint := Choreo.oracleReduction_runOutcome_eq_jointRun
    (PublicVerifier.run (s := c) cursor (honestPointer i w) (honestRoute i w)) i () w
  exact run.trans joint

/-- **The full reduction at a prover's route.** Fix a wire `W` and a verifier `rem r` after the
witness message at each route `r`. For each full input and witness, the prover sends the honest
message of the sheets `sheets x w` and runs `rem` at the route `route x w`. The verifier runs `rem`
at the public defaults. The plain parts' reduction is this one at their wire and verifiers. -/
def withMessageReduction {W : OracleProtocolSpec}
    (rem : PlainRoute → AfterMessage (PublicStatement s) (programBundle s) s W)
    (route : FullInput s → Spec.Full.Epoch1.Witness s → PlainRoute)
    (sheets : FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s) :
    OracleReduction (withMessageSpec s W) (PublicStatement s) (programBundle s)
      (Spec.Full.Epoch1.Witness s) Unit .empty Unit where
  prover x d w := Choreo.oracleProver (withMessage (rem (route (x, d) w))) x d
    (honestMessage s (sheets (x, d) w) w.2)
  verifier := Choreo.oracleVerifier (withMessage (rem PlainRoute.default))

/-- **The full reduction runs as the joint run at the prover's route**, when the verifier at the
public defaults decides as the verifier at every route (`agrees`). -/
theorem withMessageReduction_runOutcome {W : OracleProtocolSpec}
    (rem : PlainRoute → AfterMessage (PublicStatement s) (programBundle s) s W)
    (agrees : ∀ r, OracleVerifier.Agrees (Choreo.oracleVerifier (withMessage (rem r)))
      (Choreo.oracleVerifier (withMessage (rem PlainRoute.default))))
    (route : FullInput s → Spec.Full.Epoch1.Witness s → PlainRoute)
    (sheets : FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s) (x : PublicStatement s)
    (d : (programBundle s).Data) (w : Spec.Full.Epoch1.Witness s) :
    (withMessageReduction rem route sheets).runOutcome x d w =
      Choreo.jointRun (withMessage (rem (route (x, d) w))) x d
        (honestMessage s (sheets (x, d) w) w.2) :=
  ((agrees (route (x, d) w)).run_eq x d
      ((withMessageReduction rem route sheets).prover x d w)).symm.trans
    (Choreo.oracleReduction_runOutcome_eq_jointRun _ x d _)

/-- **Completeness of today's script behind the full witness message.** Fix the lane cursor
`cursor` of the prime phase, and a route and sheets for each full input and witness, with the
route the honest one of the sheets at `f x` (`hroute`). Suppose the epoch-1 reduction at `cursor`
is complete up to `ε` on the inputs that satisfy `P`,
under its uniform draws. Then the reduction whose prover sends the honest message of those sheets
and runs `plainRemaining` at that route, against the verifier at the public defaults, is complete
up to `ε` on the full inputs whose sheets satisfy `P` at `f x`, under any uniform draws.
`crates/binary-jolt-prover/src/prover.rs::prove` -/
theorem withMessage_complete (route : FullInput s → Spec.Full.Epoch1.Witness s → PlainRoute)
    (sheets : FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s)
    (hroute : ∀ x w, route x w = PlainRoute.honest (f x.1) (sheets x w))
    (P : Spec.Epoch1.Instance s.core → s.core.Sheets → Prop) {ε : ℝ≥0∞}
    (h : (Epoch1.binaryJoltReduction s.core cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (Epoch1.binaryJoltProtocolSpec s.core)⟩)
      {input | P input.1.1 input.2} Set.univ ε)
    (u : Choreo.HasUniformChallenges (withMessageSpec s (PublicVerifier.rest s.core))) :
    (withMessageReduction (fun r => plainRemaining f cursor r.1 r.2) route sheets).completeness
      (.ofStateless ⟨@Choreo.uniformDraw _ u⟩)
      {input | P (f input.1.1) (sheets input.1 input.2)} Set.univ ε := by
  rintro ⟨x, d⟩ w hw
  refine (h (f x, ()) (sheets (x, d) w) hw).trans (le_of_eq ?_)
  dsimp only
  rw [binaryJolt_runOutcome, withMessageReduction_runOutcome _ (withMessage_agrees f cursor),
    hroute]
  exact Transport.honestMass_eq_of_evalDistEq
    (Transport.evalDistEq_jointRun_firstMessage Prod.fst (PublicVerifier.remaining cursor _ _) f
      (sheetMap s) (fun _ => ()) (fun _ _ => rfl)
      (Choreo.uniformDraw (Epoch1.binaryJoltProtocolSpec s.core)) (@Choreo.uniformDraw _ u)
      (fun c => Transport.evalDistEq_uniformDraw_afterFirst
        (u := SheetExtraction.withSheetsUniform s.core _) (u' := u) c)
      x d (honestMessage s (sheets (x, d) w) w.2)).symm _
    (discrete := @DiscreteMeasurableSpace.mk _ ⊤ fun _ => MeasurableSpace.measurableSet_top)
    (discrete' := @DiscreteMeasurableSpace.mk _ ⊤ fun _ => MeasurableSpace.measurableSet_top)

/-- **Completeness across an equal wire.** Let the wire `W` be the epoch-1 wire after the sheet
message, and let the verifier `rem r` after the witness message be `plainRemaining` at the lane
cursor `cursor` and at each route `r`, along that equality. Completeness of the reduction that
runs `plainRemaining` under every uniform draw gives completeness of the reduction that runs
`rem`, on the same inputs and at the same error. -/
theorem withMessageReduction_complete_cast {W : OracleProtocolSpec}
    (hW : W = PublicVerifier.rest s.core)
    {rem : PlainRoute → AfterMessage (PublicStatement s) (programBundle s) s W}
    (hrem : ∀ r, HEq (rem r) (plainRemaining f cursor r.1 r.2))
    (route : FullInput s → Spec.Full.Epoch1.Witness s → PlainRoute)
    (sheets : FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s)
    {S : Set (FullInput s × Spec.Full.Epoch1.Witness s)} {ε : ℝ≥0∞}
    (h : ∀ u : Choreo.HasUniformChallenges (withMessageSpec s (PublicVerifier.rest s.core)),
      (withMessageReduction (fun r => plainRemaining f cursor r.1 r.2) route sheets).completeness
        (.ofStateless ⟨@Choreo.uniformDraw _ u⟩) S Set.univ ε)
    (u : Choreo.HasUniformChallenges (withMessageSpec s W)) :
    (withMessageReduction rem route sheets).completeness
      (.ofStateless ⟨@Choreo.uniformDraw _ u⟩) S Set.univ ε := by
  subst hW
  obtain rfl : rem = fun r => plainRemaining f cursor r.1 r.2 :=
    funext fun r => eq_of_heq (hrem r)
  exact h u

/-- **Completeness of the plain parts' reduction from the epoch-1 reduction.** At a plain shape
`s` where the statement map is `some f` and at the lane cursor `cursor` of the prime phase,
suppose the epoch-1 reduction at `cursor` is complete up to `ε` on
the inputs that satisfy `P`, under its uniform draws. Then the plain parts' reduction is complete
up to `ε` on the full inputs whose honest sheets satisfy `P` at `f x`, under any uniform draws.
The parts' wire is the epoch-1 wire after the sheet message (`plainParts_wire`), and the parts'
verifier after the witness message is `plainRemaining` (`plainParts_remainingAt`).
`crates/binary-jolt-prover/src/prover.rs::prove` -/
theorem plainParts_complete
    (toEpoch1 : ∀ s : Shape, Option (PublicStatement s → Spec.Epoch1.Instance s.core))
    (plain : PlainShape s) (hs : toEpoch1 s = some f)
    (P : Spec.Epoch1.Instance s.core → s.core.Sheets → Prop) {ε : ℝ≥0∞}
    (h : (Epoch1.binaryJoltReduction s.core cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (Epoch1.binaryJoltProtocolSpec s.core)⟩)
      {input | P input.1.1 input.2} Set.univ ε)
    (u : Choreo.HasUniformChallenges ((plainParts toEpoch1 cursor).spec s)) :
    ((plainParts toEpoch1 cursor).reduction s).completeness
      (.ofStateless ⟨@Choreo.uniformDraw _ u⟩)
      {input | P (f input.1.1) ((plainParts toEpoch1 cursor).sheets s input.1 input.2)}
      Set.univ ε :=
  withMessageReduction_complete_cast f cursor (plainParts_wire toEpoch1 cursor plain hs)
    (rem := (plainParts toEpoch1 cursor).remainingAt s)
    (plainParts_remainingAt toEpoch1 cursor plain hs)
    ((plainParts toEpoch1 cursor).honestRoute s) ((plainParts toEpoch1 cursor).sheets s)
    (fun u' => withMessage_complete f cursor _ _ (fun x w => by simp only [plainParts, hs]) P h u')
    u

end BinaryJoltQed.Piop.Composition.Full
