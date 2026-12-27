import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Honest

/-!
# Completeness and knowledge soundness of the epoch-1 PIOP for RV64IM_Zicclsm

These statements concern the epoch-1 protocol `binaryJoltReduction s cursor` for shapes whose
configuration is RV64IM_Zicclsm (mask 3). The verifier uses ideal commitment oracles. The
prover commits the sheets in the first message. When the shape's plan samples its prime, the
verifier draws it with Rust's sampler, whose work meter reads the lane cursor `cursor` at which
the prime phase starts. `Configured/Epoch1/Statements.lean` states the same guarantees for every
configuration in scope. These statements are its specialization to mask 3.

## Main definitions

`HonestProverInput` specifies the completeness relation. The witness is the sheets.

* `steps` gives the number of steps before the halt.
* `run` requires a halting Sail run of that length.
* `header` requires the honest header of the run under the default ladder policy.
* `traceExponent` checks the padded length of each sheet.
* `table` requires an honest encoding of the run at the selected placement.

`Spec.Epoch1.HaltingSailRun` specifies the soundness relation. The extractor returns a step
count. The relation requires a Sail run of that length within the trace bound and the record
capacities, ending at the final PC of the instance.

## Main results

* `BinaryJoltComplete` bounds the completeness error under uniformly random challenges by the
  abort probability of one run of Rust's prime sampler.
* `BinaryJoltRbrKnowledgeSoundAt` specifies knowledge soundness at one shape and every lane
  cursor.
* `BinaryJoltRbrKnowledgeSound` covers every shape with mask 3.
* `BinaryJoltPathErrorLe` bounds the sum of the errors along each path by the ledger total.

`Epoch1/Proofs/Statements.lean` states these as theorems.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1

open Interactive Interaction PFunctor.FreeM
open Spec.Epoch1 (Shape HaltingSailRun)

-- CHECK: crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records
-- CHECK: crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample
/-- **Completeness for RV64IM_Zicclsm.** For every shape with mask 3 and every lane cursor
`cursor` of the prime phase, the honest prover fails on an honest input with probability at
most `binaryJoltAbortError s cursor`, when the challenges are uniformly random.

Read the statement as ArkLib completeness under the uniform challenge oracle. The input relation
holds when some step count gives an `HonestProverInput`. This is a halting Sail run with its honest
header under the ladder policy, encoded in the sheets. `Set.univ` imposes no condition on the
output. The honest prover `binaryJoltProver` reads the cycles of the records from its sheets. The
error is zero without an M reservation, and when the selected plan fixes its prime. When the plan
samples its prime, the verifier draws it with Rust's sampler, and the error is the largest
probability over the instances of the shape that one run of the sampler aborts.
The bound needs no premise on the cursor or on the sampler's work allowance;
`Configured.Epoch1.BinaryJoltPrimeCountAbortErrorLe` bounds the error by $0.2555$ under
`PublishedPrimeCountBound`. Without that premise Lean proves no bound below 1 on this error for a
shape with a sampled prime. When the projection grind has bits,
the Rust prover retries an aborted attempt at the next nonce that passes the grind
(`crates/binary-jolt-verifier/src/bitz/prime/retry.rs::prove_with_search`). These retries are
outside the interactive model, which has one attempt.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records`,
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
def BinaryJoltComplete : Prop :=
  ∀ s : Shape, s.configuration.mask = 3 → ∀ cursor : Integer.LaneCursor,
    (Epoch1.binaryJoltReduction s cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩)
      {input | Nonempty (Epoch1.HonestProverInput input.1.1 input.2)} Set.univ
      (Epoch1.binaryJoltAbortError s cursor)

-- CHECK: crates/binary-jolt-verifier/src/proof.rs::read_trace_exponent
-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
/-- **Round-by-round knowledge soundness at one shape.** At every lane cursor of the prime
phase, the extractor recovers a step count for a Sail run within the trace bound and the
record capacities. The run ends at the declared final PC.

Read the statement as ArkLib's variant of round-by-round knowledge soundness ([BCFW25],
Definition 4.2). The error depends on the challenge node and is `binaryJoltNodeError s`. It does
not depend on the cursor, which sets only the work meter of Rust's prime sampler. The endpoint
conditions are one-way, there is no proximity parameter and no bound on the time of
extraction. The output relation accepts every output.
Trace limit: `crates/binary-jolt-verifier/src/proof.rs::read_trace_exponent`.
Verification: `crates/binary-jolt-verifier/src/verifier.rs::verify_body`. -/
def BinaryJoltRbrKnowledgeSoundAt (s : Shape) : Prop :=
  ∀ cursor : Integer.LaneCursor,
    (Epoch1.binaryJoltReduction s cursor).verifier.rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True)
      (Epoch1.binaryJoltNodeError s)

-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
/-- **Knowledge soundness for RV64IM_Zicclsm.** Round-by-round knowledge soundness holds at
every shape with mask 3 and every lane cursor. The theorem that proves it assumes the published
lower bound on the number of primes in each sampling interval
(`Integer.PublishedPrimeCountBound`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def BinaryJoltRbrKnowledgeSound : Prop :=
  ∀ s : Shape, s.configuration.mask = 3 → Epoch1.BinaryJoltRbrKnowledgeSoundAt s

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound for RV64IM_Zicclsm.** On every path through the protocol, the challenge
errors sum to at most the ledger total of the shape.

Read `path` as one path through the protocol tree, with every prover message chosen
adaptively. The sum runs
over the challenge nodes on that path. `binaryJoltError s` is the ledger total of the shape.
The Rust verifier sets the grinding bits of each squeeze phase from its own loss rule, not
from this total. No theorem in this development relates that rule to this total.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::price` -/
def BinaryJoltPathErrorLe : Prop :=
  ∀ s : Shape, s.configuration.mask = 3 →
    ∀ path : Path (binaryJoltProtocolSpec s),
      ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
        Epoch1.binaryJoltNodeError s node ≤ Epoch1.binaryJoltError s

end BinaryJoltQed.Piop.Composition.Epoch1
