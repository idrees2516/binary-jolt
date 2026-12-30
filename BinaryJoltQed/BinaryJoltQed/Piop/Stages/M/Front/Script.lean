import BinaryJoltQed.Piop.Stages.M.Front.Cert

/-!
# What the verifier computes in the RV64IM integer front

The integer front is three oracle stages in transcript order: the prime-field prefix, the
auxiliary commitment and the exponent checks (`M/Front/Cert.lean`). This file states what the
verifier of each stage computes on a transcript, and that the three together are the live front
of the integer development.

* The prefix (`eval_bitzPrefix`) runs the prime choice and the PIOP over `𝔽_q` on the
  record bits of the committed data, returns their checks, keeps the carried claims beside the
  pending query `(q, r, u)`, and leaves the data unchanged.
* The commitment (`eval_auxSend`) checks nothing, passes the claims on unchanged, and puts the
  committed payload beside the data.
* The exponent checks (`eval_bitzExponent`) check that `q > 0`, then run the exponent forest and
  the leaf split on the record bits and the payload, and return the split beside the carried
  claims.

## Main statements

* `Rv64imContext.integerFront_script`: the front's script is `IntegerStage.bitzFront`.
* `Rv64imContext.eval_bitzPrefix`, `Rv64imContext.eval_auxSend`,
  `Rv64imContext.eval_bitzExponent`: the verifier of each stage on a transcript.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Integer

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The front's script is the live front of the integer development**,
`IntegerStage.bitzFront` at the context's prime source `ctx.source`: the prime choice and the
PIOP over `𝔽_q`, the auxiliary commitment, then the exponent checks.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem integerFront_script :
    ctx.integerFront.script = ctx.front.bitzFront ctx.source :=
  rfl

/-- **The verifier of the prime-field prefix.** On the trace data `d` and a transcript `tr`, the
prefix runs the prime choice and the PIOP over `𝔽_q` (`Integer.bitzFront`) on the record
bits of `d`, with their checks, and outputs the carried claims `x` beside the pending query
`(q, r, u)` that the PIOP returns. The committed data does not change.
`crates/binary-jolt-verifier/src/bitz/front.rs:382`, `front.rs:451` -/
theorem eval_bitzPrefix (x : ctx.front.Stage) (d : ctx.Bundle.Data)
    (tr : OracleTranscript ctx.bitzPrefixOStage.spec) :
    (ctx.bitzPrefixOStage.script x).eval d tr =
      let piop := (bitzFront ctx.front.plan.system ctx.source ()).eval (ctx.front.bits d) tr
      (piop.1, (x, piop.2.1), d) :=
  (StageProof.prefix_eval ctx.front d ctx.source x tr).1

/-- **The verifier of the auxiliary commitment.** On the trace data `d` and the committed payload
`payload`, the verifier checks nothing, passes the claims `x` on unchanged, and outputs `d` beside
`payload`. `crates/binary-jolt-verifier/src/bitz/front.rs:463` -/
theorem eval_auxSend (x : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (d : ctx.Bundle.Data) (payload : ctx.front.levels.Payload) :
    (ctx.auxSendOStage.script x).eval d ⟨payload, ⟨⟩⟩ = ([], x, (d, payload)) :=
  rfl

/-- **The verifier of the exponent checks.** On the extended data `e` and a transcript `tr`, the
verifier checks that the modulus `q` of the pending query is positive, then runs the exponent
argument (`IntegerStage.bindRecordLeaves`: the terminal partials, the column point, the nonterminal
roots, the slot point, the product layers, the leaf values, the combination coefficients and the
source splits) on the record bits and the payload of `e`, and outputs the carried claims beside
the split. The committed data does not change.
`crates/binary-jolt-verifier/src/bitz/front.rs:464-472`, `front.rs:486` -/
theorem eval_bitzExponent (x : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (e : ctx.front.extended.Data) (tr : OracleTranscript ctx.exponentOStage.spec) :
    (ctx.exponentOStage.script x).eval e tr =
      let argument := (IntegerStage.bindRecordLeaves ctx.front.plan.system ctx.front.levels
        ctx.front.catalogue.binding x.2).eval
          ((ctx.front.projection.par ctx.front.levels.tableProjection).f e) tr
      (⟨"positive modulus", decide (0 < x.2.prime)⟩ :: argument.1, (x.1, argument.2.1), e) := by
  dsimp only [exponentOStage, IntegerStage.openPartials]
  erw [Choreo.eval_check, eval_keepOracles, Choreo.eval_mapStmt, Choreo.eval_mapBundle]
  rfl

end Rv64imContext

end BinaryJoltQed.Piop.Stages
