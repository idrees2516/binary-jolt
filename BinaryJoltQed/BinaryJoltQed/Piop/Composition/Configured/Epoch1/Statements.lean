import BinaryJoltQed.Piop.Composition.Epoch1.Statements
import BinaryJoltQed.Piop.Integer.Proofs.Affordable

/-!
# Completeness and knowledge soundness of the epoch-1 PIOP for every configuration in scope

These are the primary guarantees of the epoch-1 protocol `binaryJoltReduction s cursor`, where
`cursor` is the lane cursor at which the prime phase starts. A shape is
in scope when its configuration is RV64I, RV64IM, RV64I_Zicclsm or RV64IM_Zicclsm. One
verifier serves all four. The statements of `Composition/Epoch1/Statements.lean` are their
specialization to mask 3. The relations are unchanged: `HonestProverInput` specifies
completeness, and `Spec.Epoch1.HaltingSailRun` specifies soundness.

## Main results

* `BinaryJoltComplete` bounds the completeness error under uniformly random challenges by the
  abort probability of one run of Rust's prime sampler.
* `BinaryJoltPolicyComplete` is completeness for every capacity policy, with the header that
  the policy gives.
* `BinaryJoltRbrKnowledgeSound` covers every shape in scope and every lane cursor.
* `BinaryJoltPathErrorLe` bounds the sum of the errors along each path by the ledger total.
* `BinaryJoltAbortErrorLe` bounds the completeness error by $0.2555$ under
  `PublishedPrimeCountBound`, when the sampler's work allowance covers one attempt.
* `BinaryJoltPrimeCountAbortErrorLe` gives the same bound under `PublishedPrimeCountBound` alone:
  the allowance premise holds for every shape that has an instance, and the error of a shape with
  no instance is zero.

`Configured/Epoch1/Proofs/Statements.lean` states these as theorems.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Configured.Epoch1

open Interactive Interaction PFunctor.FreeM
open Spec.Epoch1 (Shape CapacityPolicy)
open Composition.Epoch1 (binaryJoltProtocolSpec)

-- CHECK: crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records
-- CHECK: crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample
/-- **Completeness for every configuration in scope.** For every shape in scope and every lane
cursor `cursor` of the prime phase, the honest prover fails on an honest input with probability
at most `binaryJoltAbortError s cursor`, when the challenges are uniformly random.

Read the statement as ArkLib completeness under the uniform challenge oracle. The input relation
holds when some step count gives an `HonestProverInput`. This is a halting Sail run with its honest
header under the ladder policy, encoded in the sheets. `Set.univ` imposes no condition on the
output. The honest prover `binaryJoltProver` reads the cycles of the records from its sheets. The
error is zero without an M reservation, and when the selected plan fixes its prime. When the plan
samples its prime, the verifier draws it with Rust's sampler, and the error is the largest
probability over the instances of the shape that one run of the sampler aborts.
The bound needs no premise on the cursor or on the sampler's work allowance;
`BinaryJoltPrimeCountAbortErrorLe` bounds the error by $0.2555$ under `PublishedPrimeCountBound`
alone. Without that premise Lean proves no bound below 1 on this error for a shape with a sampled
prime. When the projection grind has bits, the Rust prover retries an aborted
attempt at the next nonce that passes the grind
(`crates/binary-jolt-verifier/src/bitz/prime/retry.rs::prove_with_search`). These retries are
outside the interactive model, which has one attempt.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records`,
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
def BinaryJoltComplete : Prop :=
  ∀ s : Shape, s.configuration.InScope = true → ∀ cursor : Integer.LaneCursor,
    (Composition.Epoch1.binaryJoltReduction s cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩)
      {input | Nonempty (Composition.Epoch1.HonestProverInput input.1.1 input.2)} Set.univ
      (Composition.Epoch1.binaryJoltAbortError s cursor)

-- CHECK: crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations
/-- **Completeness for every capacity policy.** Fix a shape in scope, a capacity policy and a
lane cursor of the prime phase. Under uniformly random challenges, the honest prover fails on an
input of that policy with probability at most `binaryJoltAbortError s cursor`.

Read `Policy.Input p` as the input relation of the policy. It holds for a halting Sail run,
the header that `p` gives for it, and an honest encoding in the sheets. A policy may reserve
more capacity than the ladder, but only through the header that it gives. `BinaryJoltComplete`
is the case of the ladder policy, which also checks the trace exponent of the sheets. The error
is that of `BinaryJoltComplete`: the abort probability of one run of Rust's prime sampler.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def BinaryJoltPolicyComplete : Prop :=
  ∀ s : Shape, s.configuration.InScope = true → ∀ p : CapacityPolicy,
    ∀ cursor : Integer.LaneCursor,
      (Composition.Epoch1.binaryJoltReduction s cursor).completeness
        (.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩)
        {input | Composition.Epoch1.Policy.Input p input.1.1 input.2} Set.univ
        (Composition.Epoch1.binaryJoltAbortError s cursor)

-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
/-- **Knowledge soundness for every configuration in scope.** Round-by-round knowledge
soundness (`BinaryJoltRbrKnowledgeSoundAt`) holds at every shape in scope and every lane
cursor. The theorem that
proves it assumes the published lower bound on the number of primes in each sampling
interval (`Integer.PublishedPrimeCountBound`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def BinaryJoltRbrKnowledgeSound : Prop :=
  ∀ s : Shape, s.configuration.InScope = true →
    Composition.Epoch1.BinaryJoltRbrKnowledgeSoundAt s

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound for every configuration in scope**. On every path through the protocol,
the challenge errors sum to at most the ledger total of the shape.

Read `path` as one path through the protocol tree, with every prover message chosen
adaptively. The ledger reads the configuration from the shape. The Rust verifier sets the
grinding bits of each squeeze phase from its own loss rule, not from the ledger. No theorem in
this development relates that rule to the ledger.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::price` -/
def BinaryJoltPathErrorLe : Prop :=
  ∀ s : Shape, s.configuration.InScope = true →
    ∀ path : Path (binaryJoltProtocolSpec s),
      ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
        Composition.Epoch1.binaryJoltNodeError s node ≤ Composition.Epoch1.binaryJoltError s

-- CHECK: crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new
/-- **The completeness error is at most $0.2555$ when the work allowance covers one attempt.**
For every shape in scope whose selected plan, if it samples a prime, leaves room for one sampler
attempt, the completeness error `binaryJoltAbortError s cursor` is at most $0.2555$ at every lane
cursor.

Read `Integer.AllowanceCovers plan` as the condition that the plan's reservation leaves 34,674 units
of the work budget, so that the meter has 34,612 weight units after the projection grind at every
cursor. No Rust check enforces it. Lean's compiled evaluation of the planner gives a plan that
violates it for capacities that admission rejects (`Integer.WideCountsSelected`). For admitted
capacities Lean proves it for every selected plan that samples its prime
(`Integer.admittedSelectedPlanAllowanceCovers` with `Integer.primaryProductsWithin`), so
`BinaryJoltPrimeCountAbortErrorLe` states the bound without this premise. The theorem also
assumes the published lower bound on the number of primes in each sampling interval
(`Integer.PublishedPrimeCountBound`). A fixed plan draws no prime and needs neither premise.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def BinaryJoltAbortErrorLe : Prop :=
  Integer.PublishedPrimeCountBound → ∀ s : Shape, s.configuration.InScope = true →
    (∀ (plan : Spec.BitzPlan) (choice : Fin 5), s.bitzPlan = some plan →
      plan.prime = .sampled choice → Integer.AllowanceCovers plan) →
    ∀ cursor : Integer.LaneCursor,
      Composition.Epoch1.binaryJoltAbortError s cursor ≤ 2555 / 10000

-- CHECK: crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected
/-- **The completeness error is at most $0.2555$ under the published prime counts alone.** For
every shape in scope and every lane cursor, the completeness error
`binaryJoltAbortError s cursor` is at most $0.2555$, assuming only the published lower bound on
the number of primes in each sampling interval (`Integer.PublishedPrimeCountBound`).

The allowance premise of `BinaryJoltAbortErrorLe` holds for every shape that has an instance. The
error is the supremum over the instances of the shape, and it is zero when there are none: a shape
whose capacities admission rejects has no instance, and its plan may violate the allowance.
Admission of each instance bounds the sum of the thirteen M capacities by $2^{27}$
(`crates/binary-jolt-verifier/src/admission/descriptor/versions.rs::check_m_capacity_total`, reached
from `RegistrationDescriptor::check_capacities`). The shape's plan is the planner's selection for
those capacities. For such capacities the P1 layout prices at most
`Spec.frontierProductLimit` prime-field products (`Integer.primaryProductsWithin`), and every
selected plan that samples its prime then leaves room for one sampler attempt
(`Integer.admittedSelectedPlanAllowanceCovers`).
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`,
`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications`,
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
def BinaryJoltPrimeCountAbortErrorLe : Prop :=
  Integer.PublishedPrimeCountBound → ∀ s : Shape, s.configuration.InScope = true →
    ∀ cursor : Integer.LaneCursor,
      Composition.Epoch1.binaryJoltAbortError s cursor ≤ 2555 / 10000

end BinaryJoltQed.Piop.Composition.Configured.Epoch1
