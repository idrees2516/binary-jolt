import BinaryJoltQed.Piop.Composition.Configured.Epoch1.Proofs.Statements
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Scope

/-!
# Security of the epoch-1 PIOP for RV64IM_Zicclsm

The guarantees concern the epoch-1 protocol `binaryJoltReduction` for shapes with mask 3.
Their statements are in `Composition/Epoch1/Statements.lean`. One verifier serves every
configuration in scope, and RV64IM_Zicclsm is in scope (`Configured.inScope_of_mask`). The
completeness and soundness theorems here are therefore those of
`Configured/Epoch1/Proofs/Statements.lean` at mask 3. `PathBound.binaryJoltPathErrorLe` gives
the path bound.

## Main results

* `binaryJolt_complete` gives completeness up to the abort probability of Rust's prime sampler.
* `binaryJolt_rbrKnowledgeSound` gives knowledge soundness against Sail.
* `binaryJolt_pathError_le` bounds the sum of the errors on each path.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1

-- CHECK: crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records
/-- For mask 3 and every lane cursor of the prime phase, the honest prover fails with
probability at most the abort probability of one run of Rust's prime sampler, under uniformly
random challenges. This holds on every honest table of a Sail run with its matching ladder
header.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem binaryJolt_complete : Epoch1.BinaryJoltComplete := by
  intro s mask
  exact Configured.Epoch1.binaryJolt_complete s (Configured.inScope_of_mask mask)

-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
/-- For mask 3 and every lane cursor, the verifier satisfies ArkLib's variant of round-by-round
knowledge soundness ([BCFW25], Definition 4.2) with the node errors `binaryJoltNodeError`. The proof
assumes the published lower bounds on prime counts in the sampling intervals.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem binaryJolt_rbrKnowledgeSound (primeCount : Integer.PublishedPrimeCountBound) :
    Epoch1.BinaryJoltRbrKnowledgeSound := by
  intro s mask
  exact Configured.Epoch1.binaryJolt_rbrKnowledgeSound primeCount s
    (Configured.inScope_of_mask mask)

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- For mask 3, the node errors on every path sum to at most the ledger total.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem binaryJolt_pathError_le : Epoch1.BinaryJoltPathErrorLe :=
  PathBound.binaryJoltPathErrorLe

end BinaryJoltQed.Piop.Composition.Epoch1
