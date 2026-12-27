import BinaryJoltQed.Piop.Composition.Epoch1.Path
import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Abort
import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Complete
import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Sound

/-!
# Security of the epoch-1 PIOP for every configuration in scope

The guarantees concern the epoch-1 protocol `binaryJoltReduction` for every configuration in
scope. Their statements are in `Composition/Configured/Epoch1/Statements.lean`. Each guarantee
holds for every shape. The proofs therefore do not use the scope premise.

* `Epoch1.Completeness` joins the two completeness branches of the placement.
* `Epoch1.Soundness` joins the two extraction branches.
* `Epoch1.PathBound` gives the path bound.

## Main results

* `binaryJolt_complete` gives completeness up to the abort probability of Rust's prime sampler.
* `binaryJolt_policyComplete` gives the same for every capacity policy.
* `binaryJolt_rbrKnowledgeSound` gives knowledge soundness against Sail.
* `binaryJolt_pathError_le` bounds the sum of the errors on each path.
* `binaryJolt_abortError_le` bounds the completeness error by $0.2555$ under
  `PublishedPrimeCountBound`, when the sampler's work allowance covers one attempt.
* `binaryJolt_abortError_le_of_primeCount` gives the same bound under `PublishedPrimeCountBound`
  alone.
-/

namespace BinaryJoltQed.Piop.Composition.Configured.Epoch1

-- CHECK: crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records
/-- For every configuration in scope and every lane cursor of the prime phase, the honest prover
fails with probability at most the abort probability of one run of Rust's prime sampler, under
uniformly random challenges. This holds on every honest table of a Sail run with its matching
ladder header.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem binaryJolt_complete : Configured.Epoch1.BinaryJoltComplete := by
  intro s _ cursor
  exact Composition.Epoch1.Completeness.complete s cursor

-- CHECK: crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations
/-- For every configuration in scope, capacity policy and lane cursor of the prime phase, the
honest prover fails on an input of that policy with probability at most the abort probability of
one run of Rust's prime sampler, under uniformly random challenges.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
theorem binaryJolt_policyComplete : Configured.Epoch1.BinaryJoltPolicyComplete := by
  intro s _ policy cursor
  exact Composition.Epoch1.Completeness.policyComplete s policy cursor

-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
/-- For every configuration in scope and every lane cursor, the verifier satisfies ArkLib's variant
of round-by-round knowledge soundness ([BCFW25], Definition 4.2) with the node errors
`binaryJoltNodeError`. The proof assumes the published lower bounds on prime counts in the sampling
intervals.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem binaryJolt_rbrKnowledgeSound (primeCount : Integer.PublishedPrimeCountBound) :
    Configured.Epoch1.BinaryJoltRbrKnowledgeSound := by
  intro s _
  exact Composition.Epoch1.Soundness.rbrKnowledgeSound primeCount s

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- For every configuration in scope, the node errors on every path sum to at most the ledger
total.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem binaryJolt_pathError_le : Configured.Epoch1.BinaryJoltPathErrorLe :=
  Composition.Epoch1.PathBound.configured_binaryJoltPathErrorLe

-- CHECK: crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new
/-- For every configuration in scope whose selected plan leaves room for one sampler attempt, the
completeness error is at most $0.2555$ at every lane cursor. The proof assumes the published
lower bounds on prime counts in the sampling intervals.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem binaryJolt_abortError_le : Configured.Epoch1.BinaryJoltAbortErrorLe := by
  intro primeCount s _ covers cursor
  exact Composition.Epoch1.binaryJoltAbortError_le primeCount covers cursor

-- CHECK: crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected
/-- For every configuration in scope, the completeness error is at most $0.2555$ at every lane
cursor, given only the published lower bounds on prime counts. Admission of each instance bounds
its M capacities, and the selected plan of such capacities leaves room for one sampler attempt.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem binaryJolt_abortError_le_of_primeCount :
    Configured.Epoch1.BinaryJoltPrimeCountAbortErrorLe :=
  fun primeCount s _ cursor =>
    Composition.Epoch1.binaryJoltAbortError_le_of_primeCount primeCount s cursor

end BinaryJoltQed.Piop.Composition.Configured.Epoch1
