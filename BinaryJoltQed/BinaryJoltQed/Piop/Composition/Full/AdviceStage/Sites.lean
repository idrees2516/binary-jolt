import BinaryJoltQed.Piop.Memory.Advice.Proofs.Security

/-!
# Where the Rust verifier runs, opens and prices the advice batch

This module records where the advice batch sits in the Rust verifier. It also names the total
error of the batch along one execution.

## Where the batch runs

The memory stream runs the batch right after `memory.image` and before the continuation requests
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). It runs only when
the proof has advice and the run starts from genesis. Its input point is the RAM address point of
`memory.read` and the first six router coordinates (`stream.rs::verify`, `:36`, `:61`). Its
evaluation goes to `memory.value` as the advice part of the genesis term (`:95`).

## The transcript positions of its draws

The batch is `verify_stream` (`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream`).

1. The prover's evaluation is read and absorbed (`reduction.rs:327-330`).
2. Sum-check runs over the advice words, one round per word variable, each of degree two
   (`reduction.rs:331`, `reduction.rs:332-333`). Each round grinds by the generic round law
   `round_pow_bits` at its width (`crates/binary-jolt-verifier/src/sumcheck/stream.rs:149`).
3. The 256 column values are read (`reduction.rs:334-337`), checked and absorbed (`finish`,
   `reduction.rs:298-304`).
4. The eight column coordinates are one plain draw, with no nonce (`reduction.rs::finish`).

## Which table prices them

No coverage table prices these draws. `RowSite` has only Keccak and BitZ variants
(`crates/binary-jolt-verifier/src/grinding/coverage.rs::RowSite`). The phase sites have no advice
site either (`crates/binary-jolt-verifier/src/grinding/phase.rs:13`). The rounds grind as every
plain Sum-check round does. The wire bound counts one nonce per round
(`reduction.rs::wire_bound`). The Lean ledger charges the rounds at degree two and the
column point at loss one (`AdviceShape.reductionEvents`). Those are the losses that
`adviceRoundError` uses.

## Where the advice is opened

The advice commitment is bound before the trace commitment's draws
(`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace`). The advice table is
opened last, after the auxiliary opening
(`crates/binary-jolt-verifier/src/verifier/openings.rs::open`). That opening
checks the batch's column claim with its own WHIR schedule
(`crates/binary-jolt-verifier/src/verifier/openings.rs:236`). The WHIR analysis prices its draws,
not the phase ledger.

## Main definitions

* `adviceBatchTotalError`: the batch's total error along one execution.

## Main statements

* `advice_path_error_le_total`: the errors along any execution are at most that total.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.AdviceStage

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM
open BinaryJoltQed.Piop.Memory.Advice (adviceProtocolSpec adviceRoundError advice_path_error_le)

/-- **The total error of the advice batch along one execution**, for $w$ word variables:
$(1 + 2w)/2^{128}$. Each of the $w$ rounds costs $2/q$ and the column point $1/q$.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def adviceBatchTotalError (logWords : ℕ) : ℝ≥0∞ :=
  (1 + 2 * (logWords : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 128

/-- **The errors along any execution of the advice batch are at most its total.** An execution
is one sequence of prover messages and challenges, so the bound holds for an adaptive prover.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem advice_path_error_le_total (logWords : ℕ) (path : Path (adviceProtocolSpec logWords)) :
    ∑ node ∈ challengeNodesOn oracleRoles (adviceProtocolSpec logWords) path,
        adviceRoundError logWords node ≤ adviceBatchTotalError logWords :=
  advice_path_error_le logWords path

end BinaryJoltQed.Piop.Composition.Full.AdviceStage
