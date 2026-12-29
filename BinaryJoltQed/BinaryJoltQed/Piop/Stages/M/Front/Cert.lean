import BinaryJoltQed.Piop.Stages.M.Front.Exponent
import BinaryJoltQed.Piop.Stages.OracleStageSeq

/-!
# The certificate of the RV64IM integer front

The integer front of RV64IM, from the claims before the prime choice to the normalized claims
that `spartan.outer` and the later stages consume, is three oracle stages in sequence
(`crates/binary-jolt-verifier/src/bitz/front.rs:366-413`):

```
bitzPrefixOStage    (prime choice and PIOP over F_q, front.rs:382-390, 451)
auxCommitOStage     (auxiliary commitment, front.rs:463)
exponentOStage      (terminal partials, forest and split, front.rs:464-472, 486)
```

The front runs after the trace commitment and before `spartan.outer`
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:140-149`), so the auxiliary
oracle is committed in the middle of the protocol: the front maps the committed data of the trace
to that data beside the payload (`IntegerStage.extended`). Completeness passes the honest payload
forward to the exponent checks; soundness asks nothing of the payload.

## Main definitions

* `Rv64imContext.bitzFrontOStage`: the integer front as an oracle stage.

## Main statements

* `Rv64imContext.bitzFrontOStage_cert`: the integer front is certified under `PrimePremise`.
* `Rv64imContext.bitzFrontOStage_errBound`, `Rv64imContext.bitzFrontOStage_cErrBound`: its
  soundness error is that of the prefix and of the exponent checks, and its completeness error is
  the probability that the prime sampler aborts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Integer
open scoped ENNReal

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The integer front of RV64IM as an oracle stage**: the prime-field prefix, then the
auxiliary commitment, then the exponent checks. From the claims `x` before the prime choice on the
trace data `d`, it ends with `x` beside the leaf split on `d` beside the payload. The input claim
is that the carried claims and the integer equations hold (`IntegerStage.inputLanguage`); the
output claim is that the carried claims and the normalized claims on the record bits and the
payload hold (`IntegerStage.outputLanguage`). -/
def bitzFrontOStage :
    OStage ctx.Bundle ctx.front.extended ctx.front.Stage (ctx.front.Stage × ctx.front.Split) :=
  ctx.bitzPrefixOStage.seq (ctx.auxCommitOStage.seq ctx.exponentOStage id) id

/-- **The integer front of RV64IM is certified** when a fixed prime is at least `2 ^ logBound`
(`PrimePremise`). Every run keeps the trace data under the payload. From true input claims an
honest run ends with true normalized claims and the honest payload except when the prime sampler
aborts. From false input claims an accepting run ends with true normalized claims only through a
bad challenge of the prefix or of the exponent checks, whatever payload the prover committed. -/
theorem bitzFrontOStage_cert (prime : ctx.PrimePremise) : ctx.bitzFrontOStage.Cert :=
  (ctx.bitzPrefixOStage_cert prime).seq
    (ctx.auxCommitOStage_cert.seq ctx.exponentOStage_cert (fun _ _ h => h) fun _ _ h => h)
    (fun _ _ h => h) fun _ _ h => h

/-- **The soundness error of the integer front**: the prefix's (`prefixErrorBound`) and the
exponent checks' (`exponentErrorBound`); the commitment draws nothing. -/
theorem bitzFrontOStage_errBound :
    ctx.bitzFrontOStage.errBound = ctx.prefixErrorBound + ctx.exponentErrorBound := by
  change ctx.prefixErrorBound + (0 + ctx.exponentErrorBound) = _
  rw [zero_add]

/-- **The completeness error of the integer front** is the probability that the prime sampler
aborts: zero for a fixed prime, and `primeAbortProbability` of the sampled source otherwise. The
commitment and the exponent checks are perfectly complete. -/
theorem bitzFrontOStage_cErrBound :
    ctx.bitzFrontOStage.cErrBound = primeAbortProbability ctx.source := by
  change primeAbortProbability ctx.source + (0 + 0) = _
  rw [add_zero, add_zero]

end Rv64imContext

end BinaryJoltQed.Piop.Stages
