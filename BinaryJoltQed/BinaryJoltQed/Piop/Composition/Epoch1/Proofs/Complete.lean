import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Live.Complete
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Complete

/-!
# Completeness of the epoch-1 PIOP on both branches

The placement of a shape selects one of two branches before any message. Without an M
reservation no prime is sampled, and `Unreserved.RoutedComplete` and
`Unreserved.RoutedLadderComplete` give completeness with error zero of
`Unreserved.defaultRoutedReduction`. With a reservation,
`ReservedCompleteness.ReservedPolicyComplete` and `ReservedCompleteness.ReservedComplete` give
completeness of `binaryJoltReduction` itself, with the abort probability of Rust's prime
sampler as error. This module shows that the unreserved reduction is `binaryJoltReduction` on
its branch, and joins the two branches. On both, the error is `binaryJoltAbortError s cursor` at
the lane cursor `cursor` of the prime phase, and the challenges are uniformly random.

The honest prover `binaryJoltProver` runs `PublicVerifier.run` at the M pointers and the
crossing route that it reads from its sheets. The prover of
`Unreserved.defaultRoutedReduction` runs at the zero M pointer instead. Without a reservation
the verifier never reads the M pointer. The two provers therefore also agree.

## Main results

* `PublicVerifier.run_pointer_off`: without a reservation, `PublicVerifier.run` does not depend
  on the M pointer.
* `binaryJoltReduction_eq_defaultRouted`: the reduction without a reservation.
* `policyComplete`: completeness error `binaryJoltAbortError` for every capacity policy.
* `complete`: completeness error `binaryJoltAbortError` on the inputs with the ladder header.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.PublicVerifier

open Spec.Epoch1 (Shape)
open UnreservedVerifier (Route)
open private Branch Branch.scripts branch_off from
  BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier

variable {s : Shape}

/-- Two equal branches give the same verifier at two M pointers if one of them does. -/
private theorem scripts_pointer {a b : Branch s} (same : a = b) (cursor : Integer.LaneCursor)
    (π π' : ℕ → ℕ) (ρ : Route)
    (atB : Branch.scripts b cursor π ρ = Branch.scripts b cursor π' ρ) :
    Branch.scripts a cursor π ρ = Branch.scripts a cursor π' ρ := by
  cases same
  exact atB

-- CHECK: crates/binary-jolt-verifier/src/bitz/front.rs::empty_front
/-- **Without an M reservation the verifier ignores the M pointer.** Fix a lane cursor and a
crossing route `ρ`. The verifiers at the M pointers `π` and `π'` are one script.

Read `run cursor π ρ` as the whole verifier at pointers `π` and route `ρ`. The premise `off` selects
the branch without an M table. That branch runs `UnreservedVerifier.remaining`, which takes
no M pointer.
`crates/binary-jolt-verifier/src/bitz/front.rs::empty_front` -/
theorem run_pointer_off (off : s.placement.integer = none) (cursor : Integer.LaneCursor)
    (π π' : ℕ → ℕ) (ρ : Route) : run (s := s) cursor π ρ = run cursor π' ρ := by
  show SheetExtraction.withSheets (remaining cursor π ρ) =
    SheetExtraction.withSheets (remaining cursor π' ρ)
  exact congrArg _ (scripts_pointer (branch_off off) cursor π π' ρ rfl)

end BinaryJoltQed.Piop.Composition.Epoch1.PublicVerifier

namespace BinaryJoltQed.Piop.Composition.Epoch1.Completeness

open Interactive Interaction OracleComp
open Spec.Epoch1 (Shape CapacityPolicy)
open CrossingRegistration
open UnreservedVerifier (zeroRoute)

variable {s : Shape}

-- CHECK: crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles
/-- **The reduction without an M reservation.** On this branch `binaryJoltReduction s cursor` is
the witness-routed reduction `Unreserved.defaultRoutedReduction cursor`.

Both verifiers are the verifier of `PublicVerifier.defaultRun`. Both provers read the crossing
route from the sheets. They differ only in the M pointer, which this branch never reads
(`PublicVerifier.run_pointer_off`). The premise `off` selects the branch without an M table.
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles` -/
theorem binaryJoltReduction_eq_defaultRouted (off : s.placement.integer = none)
    (cursor : Integer.LaneCursor) :
    binaryJoltReduction s cursor = Unreserved.defaultRoutedReduction (s := s) cursor := by
  have prover : binaryJoltProver s cursor =
      Unreserved.routedProver (s := s) cursor (fun _ => 0) := by
    funext i d w
    change Choreo.oracleProver
        (PublicVerifier.run cursor (honestPointer i w) (RunSlots.routeAt i w)) i d w =
      Choreo.oracleProver (PublicVerifier.run cursor (fun _ => 0) (RunSlots.routeAt i w)) i d w
    rw [PublicVerifier.run_pointer_off off cursor (honestPointer i w) (fun _ => 0)]
  unfold binaryJoltReduction Unreserved.defaultRoutedReduction Unreserved.routedReduction
  rw [prover]
  rfl

/-- Without an M reservation the completeness error is zero. -/
theorem binaryJoltAbortError_off (off : s.placement.integer = none)
    (cursor : Integer.LaneCursor) : binaryJoltAbortError s cursor = 0 := by
  rw [binaryJoltAbortError, dite_eq_left off]

-- CHECK: crates/binary-jolt-prover/src/family/capacity.rs::CapacityRule::round
/-- **Completeness for every capacity policy.** For every shape, policy and lane cursor `cursor`
of the prime phase, `binaryJoltReduction s cursor` has completeness error
`binaryJoltAbortError s cursor` on the inputs of the policy, under uniformly random challenges.

Read `Policy.Input policy i w` as a halting Sail run of instance `i` under the header of
`policy`, encoded in the sheets `w`. The error is zero without an M reservation, and otherwise
the abort probability of one run of Rust's prime sampler; no bound on its work allowance is
assumed. The proof splits on the placement. Without an M table, `Unreserved.RoutedComplete`
applies. With one, `ReservedCompleteness.ReservedPolicyComplete` applies.
`crates/binary-jolt-prover/src/family/capacity.rs::CapacityRule::round` -/
theorem policyComplete (s : Shape) (policy : CapacityPolicy) (cursor : Integer.LaneCursor) :
    (binaryJoltReduction s cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩)
      {input | Policy.Input policy input.1.1 input.2} Set.univ
      (binaryJoltAbortError s cursor) := by
  by_cases off : s.placement.integer = none
  · rw [binaryJoltReduction_eq_defaultRouted off cursor, binaryJoltAbortError_off off cursor]
    exact LiveComplete.routed_complete off cursor (fun _ => 0) zeroRoute policy _
  · exact ReservedCompleteness.policy_complete s off policy cursor

-- CHECK: crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records
/-- **Completeness at the ladder header.** For every shape and lane cursor `cursor` of the prime
phase, `binaryJoltReduction s cursor` has completeness error `binaryJoltAbortError s cursor` on
the inputs of `HonestProverInput`, under uniformly random challenges.

Read `HonestProverInput i w` as the honest input at the ladder policy, with the trace exponent
check of the sheets. The proof splits on the placement as `policyComplete` does.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem complete (s : Shape) (cursor : Integer.LaneCursor) :
    (binaryJoltReduction s cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩)
      {input | Nonempty (HonestProverInput input.1.1 input.2)} Set.univ
      (binaryJoltAbortError s cursor) := by
  by_cases off : s.placement.integer = none
  · rw [binaryJoltReduction_eq_defaultRouted off cursor, binaryJoltAbortError_off off cursor]
    exact LiveComplete.routedLadder_complete off cursor _
  · exact ReservedCompleteness.ladder_complete s off cursor

end BinaryJoltQed.Piop.Composition.Epoch1.Completeness
