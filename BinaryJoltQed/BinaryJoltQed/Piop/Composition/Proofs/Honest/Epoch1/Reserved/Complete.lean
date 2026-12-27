import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Transport.Reader
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Input
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Arithmetic
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Front
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Play
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Provider
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RoutedProver

/-!
# Completeness of the reserved branch

Two statements give the result. `local_complete` is completeness at the stored cycles, with
the abort probability of Rust's prime sampler as error. `decision_transport` says that the
public decision ignores the pointer and the route.
The prover of `binaryJoltReduction` reads the cycles from the sheets it sends. It therefore plays
the local reduction at those cycles against the public verifier.

The proof of `local_complete` first attaches the policy sheets. Success against the public
verifier then reduces to success of the honest play of the selected reader. The play in
`Local/Play.lean` passes the BitZ front except when the sampler aborts, and then follows the
reports that the honest prover returns through the reserved wire.

## Main results

* `local_complete`: `ReservedLocalComplete`.
* `decision_transport`: `ReservedDecisionTransport`.
* `binaryJoltReduction_runOutcome_eq`: the routed and local plays agree.
* `policy_complete`: `ReservedPolicyComplete`.
* `ladder_complete`: `ReservedComplete`.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Verifier.Transcript
open Spec.Epoch1 (Shape Instance CapacityPolicy)
open CrossingRegistration
open private attach_reserved from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prefix
open private play from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Play
open private RoutedProver.run_congr from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RoutedProver

/-- **Completeness at the stored cycles.** Under uniform challenges the honest run of
`PublicVerifier.run cursor π ρ` succeeds on an honest input whose active cycles agree with `π`
and `ρ`, except with probability at most `binaryJoltAbortError s cursor`.

The prefix `attach_reserved` attaches the policy sheets. It reduces success to the honest play
of the selected reader on those sheets, and bounds the reader's abort probability by
`binaryJoltAbortError s cursor`. Then `play` bounds that play, in three parts.
* `supported` in `Local/Run.lean` passes the BitZ front except when the prime sampler aborts
  (`front_within`), then the sparse draw and the joint outer batch with the honest reports. It
  then passes coverage and the grouped slot prefix, up to the registered cycle batch. The
  pointer premise comes from `NamesCycles`.
* `LocalResume.resume` carries the record evidence through the two memory batches.
  `LocalRead.input` gives the memory input at the cycle return.
* `LocalBytecode.complete` gives every input of the final reduction.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem local_complete : ReservedLocalComplete := by
  intro s on policy cursor π ρ
  refine attach_reserved π ρ on policy cursor ?_
  intro i w input names k
  exact play i (⟨⟩, w) ρ k (input.commitment ⟨⟩) names

/-- **The public decision ignores the pointer and the route.** The verifier reads the reported
weights and the registered sources. It never reads the record table or the route.

`PublicVerifier.decisionOn_run_eq_defaultRun` proves this on both branches. Its proof compares
the two sparse reports, which share one packed input `PublicVerifier.input on i cursor`.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` -/
theorem decision_transport : ReservedDecisionTransport :=
  fun _ _ cursor π ρ i d tr => PublicVerifier.decisionOn_run_eq_defaultRun cursor π ρ i d tr

variable {s : Shape}

/-- **The routed play is the local play at the sheets' cycles.** Take the reduction of
`PublicVerifier.run cursor` at the cycles of `w`. On the reserved branch it has the same
outcome distribution as `binaryJoltReduction s cursor`. Both use the same prover, and their
verifiers decide alike. -/
theorem binaryJoltReduction_runOutcome_eq (on : s.placement.integer ≠ none)
    (cursor : Integer.LaneCursor) (i : Instance s) (d : OracleBundle.empty.Data) (w : s.Sheets) :
    (binaryJoltReduction s cursor).runOutcome i d w =
      (Choreo.oracleReduction
        (PublicVerifier.run cursor (honestPointer i w) (RunSlots.routeAt i w))).runOutcome i d w :=
  RoutedProver.run_congr _ _ i d w rfl fun tr =>
    (decision_transport s on cursor (honestPointer i w) (RunSlots.routeAt i w) i d tr).symm

/-- **Completeness with an M reservation for every capacity policy.** The local statement at
the cycles of each input gives the error `binaryJoltAbortError s cursor`, through
`binaryJoltReduction_runOutcome_eq`.
`crates/binary-jolt-prover/src/family/capacity.rs::CapacityRule::round` -/
theorem policy_complete : ReservedPolicyComplete := by
  intro s on policy cursor
  let : MeasurableSpace (Outcome oracleRoles (PublicVerifier.spec s)
    (fun _ => OracleVerifier.Output Unit .empty × Unit) (OracleVerifier.Output Unit .empty)) := ⊤
  rintro ⟨i, d⟩ w input
  have named : NamesCycles i w (honestPointer i w) (RunSlots.routeAt i w) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have atCycles := local_complete s on policy cursor (honestPointer i w) (RunSlots.routeAt i w)
    (i, d) w ⟨input, named⟩
  change 1 - binaryJoltAbortError s cursor ≤
    𝒟[(StatefulOracle.ofStateless ⟨Choreo.uniformDraw (PublicVerifier.spec s)⟩).experiment
      ((binaryJoltReduction s cursor).runOutcome i d w)] _
  rw [binaryJoltReduction_runOutcome_eq on cursor i d w]
  convert atCycles using 3

/-- **Completeness with an M reservation.** The ladder policy gives the honest prover inputs.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem ladder_complete : ReservedComplete := by
  intro s on cursor
  simpa only [Policy.input_ladder] using policy_complete s on .ladder cursor

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
