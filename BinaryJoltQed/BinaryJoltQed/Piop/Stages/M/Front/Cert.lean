import BinaryJoltQed.Piop.Stages.M.Front.Exponent
import BinaryJoltQed.Piop.Stages.OracleStageSeq
import BinaryJoltQed.Piop.Stages.Oracle.Scope

/-!
# The certificate of the RV64IM integer front

The integer front of RV64IM takes the claims before the prime choice to the normalized claims that
`spartan.outer` and the later stages consume. It is one `protocol` block of three oracle stages in
transcript order (`crates/binary-jolt-verifier/src/bitz/front.rs:366-413`, `front.rs:451-472`):

```
protocol
  input x
  run query ← fun _ => ctx.bitzPrefixOStage.script x
  run sent ← fun _ => ctx.auxSendOStage.script query
  run fun _ => ctx.exponentOStage.script sent
```

1. `query`: the verifier fixes the prime `q` (`front.rs:382`) and runs the PIOP over `𝔽_q`, which
   ends in the pending query `(q, r, u)` on the logical record bits beside the carried claims
   (`front.rs:451`).
2. `sent`: the prover commits the bits of every nonterminal partial sum of the exponent forest at
   `r`; the verifier draws and checks nothing (`front.rs:463`).
3. The last line: the verifier checks the terminal partials, the exponent forest and the split of
   the leaves at the query, and outputs the carried claims beside the leaf split
   (`front.rs:464-472`, `front.rs:486`).

The front runs after the trace commitment and before `spartan.outer`
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:140-149`), so the auxiliary
oracle is committed in the middle of the protocol: the front maps the committed data of the trace
to that data beside the payload (`IntegerStage.extended`). Completeness passes the honest payload
forward to the exponent checks; soundness asks nothing of the payload.

## Main definitions

* `Rv64imContext.FrontOutput`: the claims after the front, the carried claims and the leaf split.
* `Rv64imContext.integerFrontSpec`, `Rv64imContext.integerFrontBlock`: the messages and challenges
  of the front, and the front as one `protocol` block of three `run` lines.
* `Rv64imContext.integerFront`: the integer front as an oracle stage, whose script is the block.

## Main statements

* `Rv64imContext.integerFrontBlock_eq_script`, `Rv64imContext.integerFront_eq_bind`: the block is
  the script of the stage, and its three lines, by `rfl`.
* `Rv64imContext.integerFront_cert`: the integer front is certified under `PrimePremise`.
* `Rv64imContext.integerFront_errBound`, `Rv64imContext.integerFront_cErrBound`:
  its soundness error is `prefixErrorBound + exponentErrorBound`, and its completeness error is
  `primeAbortProbability ctx.source`, the probability that the prime sampler aborts.

The script identity `Rv64imContext.integerFront_script` is in `M/Front/Script.lean`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Integer
open scoped ENNReal Interactive.Choreo.ProtocolNotation

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The claims after the integer front**: the carried claims `x : ctx.front.Stage` beside the
leaf split, whose normalized claims on the record bits and the auxiliary payload the later stages
read. -/
abbrev FrontOutput : Type :=
  ctx.front.Stage × ctx.front.Split

/-- **The messages and challenges of the integer front**: those of the prefix over `𝔽_q`, of the
auxiliary commitment and of the exponent checks, in transcript order. -/
abbrev integerFrontSpec : OracleProtocolSpec :=
  ctx.bitzPrefixOStage.spec.append fun _ => ctx.auxSendOStage.spec.append fun _ =>
    ctx.exponentOStage.spec

/-- **The integer front of RV64IM as a block**: the prime choice and the PIOP over `𝔽_q`, which end
in the pending query `(q, r, u)` beside the carried claims; the commitment of the auxiliary
payload; then the exponent checks at that query, which end in the leaf split. Rust runs the three
in this order (`crates/binary-jolt-verifier/src/bitz/front.rs:382` for the prime,
`front.rs:451` for the PIOP, `front.rs:463` for the commitment, `front.rs:464-472` and
`front.rs::verify_exponent` for the exponent checks). -/
def integerFrontBlock :
    Choreo.OracleScript ctx.front.Stage ctx.Bundle ctx.FrontOutput ctx.front.extended
      ctx.integerFrontSpec Unit Unit :=
  protocol
    input x
    run query ← fun _ => ctx.bitzPrefixOStage.script x
    run sent ← fun _ => ctx.auxSendOStage.script query
    run fun _ => ctx.exponentOStage.script sent

/-- **The integer front of RV64IM as an oracle stage.** It proves the integer equations of the M
records (multiplication, division and remainder) by reducing them to normalized claims on the
committed record bits and on an auxiliary payload, in three parts.

1. *The prime and the PIOP over `𝔽_q`* (`bitzPrefixOStage`). The verifier fixes the prime `q`: a
   published Proth prime with no draw, or a prime sampled from raw draws of the transcript
   (`crates/binary-jolt-verifier/src/bitz/front.rs:382`). Over `𝔽_q` it draws the zero-check
   point and the equation weights together; the prover sends the record rounds of degree two and
   the claimed residues; the verifier draws the claim weights; the prover sends the bit rounds of
   degree two and the final bit value. The verifier checks every round against its target and
   ends with the pending query `(q, r, u)` on the logical record bits (`front.rs:451`).
2. *The auxiliary commitment* (`auxSendOStage`). The prover commits the bits of every
   nonterminal partial sum of the exponent forest at `r`; the verifier draws and checks nothing
   (`front.rs:463`).
3. *The exponent checks* (`exponentOStage`), over `F = 𝔽_{2^128}`. The prover sends the terminal
   partials (`front.rs:464`) and the verifier checks `q > 0` and the instance at the query's
   target (`front.rs:465-472`). The verifier then draws the column point, the prover sends the
   nonterminal roots, the verifier draws the slot point, and the prover and verifier run the
   Sum-check rounds of the product layers, which end in the leaf values. The verifier draws the
   combination coefficients of the leaf claims, the prover sends the source splits, and the
   verifier binds them and normalizes the leaf claims (`verify_exponent`: `front.rs:597-605` for
   the forest, `front.rs:508-531` for the combination, the splits and the normalization).

*Claims.* The front runs on the claims `x : ctx.front.Stage` before the prime choice over the
trace data, and ends with `x` beside the leaf split over the trace data beside the payload
(`ctx.front.extended`). The input claim is that the carried claims and the integer equations hold
(`IntegerStage.inputLanguage`); the output claim is that the carried claims and the normalized
claims on the record bits and the payload hold (`IntegerStage.outputLanguage`). The verifier runs
the front after the trace commitment and before `spartan.outer`
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:140-149`). Its script is the live
front of the integer development, `IntegerStage.bitzFront` (`integerFront_script`).
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def integerFront :
    OStage ctx.Bundle ctx.front.extended ctx.front.Stage (ctx.front.Stage × ctx.front.Split) :=
  ctx.bitzPrefixOStage.seq (ctx.auxSendOStage.seq ctx.exponentOStage id) id

/-- **The block is the script of the integer front**, by definition. -/
theorem integerFrontBlock_eq_script : ctx.integerFrontBlock = ctx.integerFront.script :=
  rfl

/-- **The block is three `run` lines**, by definition: the prefix at the input claims, the
commitment at the pending query, and the exponent checks at the claims that the commitment
passes on. -/
theorem integerFront_eq_bind (x : ctx.front.Stage) :
    ctx.integerFront.script x =
      (ctx.bitzPrefixOStage.script x).bind fun query =>
      (ctx.auxSendOStage.script query).bind fun sent =>
      ctx.exponentOStage.script sent :=
  rfl

/-- **The integer front of RV64IM is certified** when a fixed prime is at least `2 ^ logBound`
(`PrimePremise`). Every run keeps the trace data under the payload. From true input claims an
honest run ends with true normalized claims and the honest payload except when the prime sampler
aborts. From false input claims an accepting run ends with true normalized claims only through a
bad challenge of the prefix or of the exponent checks, whatever payload the prover committed. -/
theorem integerFront_cert (prime : ctx.PrimePremise) : ctx.integerFront.Cert :=
  (ctx.bitzPrefixOStage_cert prime).seq
    (ctx.auxSendOStage_cert.seq ctx.exponentOStage_cert (fun _ _ h => h) fun _ _ h => h)
    (fun _ _ h => h) fun _ _ h => h

/-- **The soundness error of the integer front**: the prefix's (`prefixErrorBound`) and the
exponent checks' (`exponentErrorBound`); the commitment draws nothing. -/
theorem integerFront_errBound :
    ctx.integerFront.errBound = ctx.prefixErrorBound + ctx.exponentErrorBound := by
  change ctx.prefixErrorBound + (0 + ctx.exponentErrorBound) = _
  rw [zero_add]

/-- **The completeness error of the integer front** is the probability that the prime sampler
aborts: zero for a fixed prime, and `primeAbortProbability` of the sampled source otherwise. The
commitment and the exponent checks are perfectly complete. -/
theorem integerFront_cErrBound :
    ctx.integerFront.cErrBound = primeAbortProbability ctx.source := by
  change primeAbortProbability ctx.source + (0 + 0) = _
  rw [add_zero, add_zero]

end Rv64imContext

end BinaryJoltQed.Piop.Stages
