import ArkLib.Interactive.Security.Agreement
import BinaryJoltQed.Piop.Composition.Epoch1.Complete.Unreserved
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Live.Read
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Live.Store
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PolicyTransfer
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RoutedProver

/-!
# Perfect completeness with active crossings and no M reservation

`VacantComplete.supported` assumed that both crossing families have active count zero,
`∀ f, (i.frame.census f).live = 0`. That premise removed the active pointer comparisons,
emptied the crossing history and made every port read and write zero. Its general
replacement is `supported` below, which assumes only that the fixed route names the
committed cycle of every active record (`UnreservedVerifier.Live`). An empty census
satisfies that premise for every route.

The proof follows the idle case. The honest crossing exchange reaches a ready slot
return (`LiveExchange.supported`). The memory read receives a true input
(`LiveRead.inputAt`), and the host members and finish accept (`LiveStore.fromReports`).

## Main results

* `resumeSuccess`, `localComplete`, `supported`: the local and public supported plays.
* `run_perfectlyComplete`: the bundled public script on inputs whose active cycles the route names.
* `liveRoute_complete`, `routed_complete`, `routedLadder_complete`: the statements of
  `Composition.Epoch1.Unreserved`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.LiveComplete

open Interactive Interaction OracleComp PFunctor PFunctor.FreeM Verifier.Transcript
open scoped ENNReal
open Spec.Epoch1 (Shape Instance CapacityPolicy)
open Commitment (Bundle Committed)
open CrossingRegistration
open UnreservedVerifier (Route zeroRoute Live)
open Unreserved (routedReduction)
open private RoutedProver.run_congr from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RoutedProver

variable {s : Shape} (off : s.placement.integer = none)

/-- **The continuation after the slot return accepts.** On committed sheets, every
supported tail after a ready slot return ends in acceptance. This holds for any fixed
route, since the ready slot return already records the pointer agreement.

The premise `committed` supplies the honest execution.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream` -/
theorem resumeSuccess (i : Instance s) (route : Route) (d : (Bundle s).Data)
    (committed : Committed i d) : SlotPrefix.ResumeSuccess off i route d := by
  intro _ xs out ready tail ht reached
  obtain ⟨_, _, _, _, _, exchange⟩ := reached
  obtain ⟨_, _, _, _, replies, _⟩ := exchange
  have complete : (ResumeCycles.batches off i route xs out).CompleteAt d.2 := by
    refine CycleReturns.complete_from_input off i route xs out d.2 ⟨ready.counted, ready.cycle⟩ ?_
    intro plan statement obs _ cycle returned four
    exact ⟨LiveRead.inputAt off i route xs out d committed ready obs.1 cycle returned four,
      LiveStore.fromReports off i route xs out d committed ready replies cycle returned⟩
  exact complete (ResumeCycles.localTail i).spec (ResumeCycles.follows off i route xs out) tail ht

/-- **The local script is complete at every fixed route.** Take a committed input whose
active cycles the route names. Then every supported play of the local script accepts.

In Lean, `UnreservedVerifier.LocalComplete off route` is exactly this local obligation. -/
theorem localComplete (route : Route) : UnreservedVerifier.LocalComplete off route := by
  intro i d committed live obs run
  exact SlotPrefix.finish off i route d (resumeSuccess off i route d committed)
    (LiveExchange.supported off i route d committed live obs run)

/-- **General replacement of `VacantComplete.supported`.** On committed sheets, every
supported play of the unreserved public script sends those sheets first and accepts.
The idle premise is replaced by `live`.

The premise `committed` says that the sheets encode an honest execution. The premise
`live` says that `route` names the committed cycle of every active crossing record.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem supported (i : Instance s) (route : Route) (d : (Bundle s).Data)
    (committed : Committed i d) (live : Live i d.2 route) :
    ∀ obs ∈ support ((UnreservedVerifier.run off route i).jointRunAux d.2 d.1 true),
      obs.1.1 = d.2 ∧ obs.2.2 = some obs.2.1.1 := by
  intro obs play
  obtain ⟨sent, path⟩ := LiveExchange.run_prefix off i route d committed live obs play
  exact ⟨sent, SlotPrefix.finish off i route d (resumeSuccess off i route d committed) path⟩

include off in
/-- **The bundled public script is perfectly complete at a correct route.** Every input
of `L` must be committed. The route `ρ` must name the active cycles of its sheets.

The premise `inputs` is needed in both parts. Commitment supplies the honest execution.
Route agreement keeps the slot sumcheck of the bundled prover on a true claim. -/
theorem run_perfectlyComplete (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : Route)
    (L : Set ((Instance s × OracleBundle.empty.Data) × s.Sheets))
    (inputs : ∀ x ∈ L, Committed x.1.1 (x.1.2, x.2) ∧ Live x.1.1 x.2 ρ) :
    Choreo.PerfectlyComplete (PublicVerifier.run (s := s) cursor π ρ) L Set.univ := by
  apply (PublicVerifier.run_off_perfectlyComplete_iff off cursor π ρ _ _).mpr
  rintro ⟨i, d⟩ w valid obs play
  obtain ⟨committed, live⟩ := inputs _ valid
  exact ⟨(supported off i ρ (d, w) committed live obs play).2, Set.mem_univ _⟩

/-- The bundled pair at a fixed route is complete on the policy inputs whose active cycles
that route names. -/
theorem liveRoute_complete : Unreserved.LiveRouteComplete s := by
  intro off cursor π ρ policy oracle
  refine (run_perfectlyComplete off cursor π ρ _ ?_).completeness oracle
  intro x valid
  have input : Policy.Input policy x.1.1 x.2 ∧ Live x.1.1 x.2 ρ := valid
  exact ⟨Policy.Input.commitment input.1 x.1.2, input.2⟩

include off in
/-- **Public verifiers at two crossing routes make the same decisions.** On every
transcript they return the same verdict and claim. This is why the witness-routed
prover can be checked by the verifier at any fixed route.

The premise `off` selects the branch whose evaluation reduces to `RunSlots.run`. -/
theorem agrees (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ σ : Route) :
    OracleVerifier.Agrees (Choreo.oracleVerifier (PublicVerifier.run (s := s) cursor π ρ))
      (Choreo.oracleVerifier (PublicVerifier.run (s := s) cursor π σ)) := by
  intro i d tr
  have same : (PublicVerifier.run cursor π ρ i).eval d tr =
      (PublicVerifier.run cursor π σ i).eval d tr :=
    (PublicVerifier.run_off_eval cursor π ρ i d tr off).trans
      ((RouteCycles.run_eq off i ρ σ (d, tr.1) _).trans
        (PublicVerifier.run_off_eval cursor π σ i d tr off).symm)
  refine (Choreo.oracleVerifier_decisionOn_eq (PublicVerifier.run cursor π ρ) i d tr).trans ?_
  refine Eq.trans ?_
    (Choreo.oracleVerifier_decisionOn_eq (PublicVerifier.run cursor π σ) i d tr).symm
  exact congrArg (fun r : RunSlots.Outcome =>
    if r.1.all Choreo.VerifierCheck.holds then some (r.2.1, r.2.2) else none) same

include off in
/-- The witness-routed pair is complete on every committed input. At each input it runs
the bundled pair at the route of the sent sheets, which names the active cycles. -/
theorem routed_committed (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : Route)
    (L : Set ((Instance s × OracleBundle.empty.Data) × s.Sheets))
    (inputs : ∀ x ∈ L, Committed x.1.1 (x.1.2, x.2))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (PublicVerifier.spec s))) :
    (routedReduction cursor π ρ).completeness oracle L Set.univ 0 := by
  let : MeasurableSpace (Outcome oracleRoles (PublicVerifier.spec s)
    (fun _ => OracleVerifier.Output Unit .empty × Unit) (OracleVerifier.Output Unit .empty)) := ⊤
  rintro ⟨i, d⟩ w valid
  let single : Set ((Instance s × OracleBundle.empty.Data) × s.Sheets) := {x | x = ((i, d), w)}
  have pointwise : ∀ x ∈ single,
      Committed x.1.1 (x.1.2, x.2) ∧ Live x.1.1 x.2 (RunSlots.routeAt i w) := by
    intro x mem
    have hx : x = ((i, d), w) := mem
    subst hx
    exact ⟨inputs _ valid, fun _ _ _ => rfl⟩
  have bundled :=
    (run_perfectlyComplete off cursor π (RunSlots.routeAt i w) single pointwise).completeness oracle
  have strategy : (routedReduction cursor π ρ).prover i d w =
      (Choreo.oracleReduction
        (PublicVerifier.run (s := s) cursor π (RunSlots.routeAt i w))).prover i d w := by
    dsimp only [routedReduction, Unreserved.routedProver, Choreo.oracleReduction]
  have same := RoutedProver.run_congr (routedReduction cursor π ρ)
    (Choreo.oracleReduction (PublicVerifier.run (s := s) cursor π (RunSlots.routeAt i w)))
    i d w strategy (fun tr => agrees off cursor π ρ (RunSlots.routeAt i w) i d tr)
  change 1 - 0 ≤ 𝒟[oracle.experiment ((routedReduction cursor π ρ).runOutcome i d w)] _
  rw [same]
  exact bundled (i, d) w rfl

/-- The witness-routed pair is complete on the honest inputs of every policy. -/
theorem routed_complete : Unreserved.RoutedComplete s := by
  intro off cursor π ρ policy oracle
  exact routed_committed off cursor π ρ _
    (fun x input => Policy.Input.commitment input x.1.2) oracle

/-- The default witness-routed pair is complete on ladder inputs. -/
theorem routedLadder_complete : Unreserved.RoutedLadderComplete s := by
  intro off cursor oracle
  simpa only [Policy.input_ladder] using
    routed_complete off cursor (fun _ => 0) zeroRoute .ladder oracle

end BinaryJoltQed.Piop.Composition.Epoch1.LiveComplete
