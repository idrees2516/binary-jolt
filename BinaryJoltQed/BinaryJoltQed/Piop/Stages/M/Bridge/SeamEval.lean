import BinaryJoltQed.Piop.Stages.M.Bridge.Seam
import BinaryJoltQed.Piop.Stages.ScopeBlock

/-!
# The verifier's checks of M registration, then `router.slots` in prefix mode

Registration sends nothing, draws the membership point `τ` and the gather coefficients `c`,
and checks nothing (`eval_registerInteger`); the outer claims of `spartan.outer` pass beside it.
So the checks of `registerThenSlots` are those of the prefix stage, run on the outer claims and
the gathers of the endpoint values (`eval_rv64imPrefixRouterSlots` states them as formulas).

## Main definitions

* `M.registerOuterOutput`: the output of registration beside the outer claims.
* `M.registerThenSlotsTranscript`: a transcript of registration, then of the prefix stage.

## Main statements

* `Stage.eval_seq_of_silent`: a first stage that checks nothing and keeps the data passes the
  second stage's checks through.
* `M.eval_registerOuterStage`: registration beside the outer claims checks nothing and outputs
  the outer claims and the gathers of the endpoint values.
* `M.eval_registerThenSlots`: the checks of registration, then the prefix stage, are those of the
  prefix stage on `registerOuterOutput`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive

/-- **A silent first stage passes the second stage's checks through**: when the first of two
stages in sequence makes no check, keeps the committed data and outputs `y`, the checks, output
claims and data of the sequence are those of the second stage run on `input y`. Stated over any
two stages, so an instance never unfolds the stages' scripts. -/
theorem Stage.eval_seq_of_silent {O : OracleBundle} {In Mid Mid' Out : Type}
    {s₁ : Stage O In Mid} (s₂ : Stage O Mid' Out) (input : Mid → Mid') {x : In} {d : O.Data}
    {tr₁ : OracleTranscript s₁.spec} {y : Mid} (h₁ : (s₁.script x).eval d tr₁ = ([], y, d))
    (tr₂ : OracleTranscript s₂.spec) :
    ((s₁.seq s₂ input).script x).eval d (s₁.seqTranscript s₂ tr₁ tr₂) =
      (s₂.script (input y)).eval d tr₂ := by
  rw [Stage.eval_seq]
  dsimp only
  rw [h₁]
  exact Prod.ext (List.nil_append _) rfl

namespace M

open Interactive
open Verifier.Transcript (F128)
open Integer.Bridge (BridgeView CoverageOutput gatherValue)

variable {O : OracleBundle} {logT : ℕ} (bridge : BridgeView O) (N : SlotsNative O logT)

/-- **The output of registration beside the outer claims** on an input `x`, at the membership
point `τ` and the gather coefficients `c`: the outer claims `(ρ₁, r₁, az, bz, cz)` of `x`, `τ`,
`c` and the gather values `G_j = ∑_{e → j} c_e v_e` (`gatherValue`) of the endpoint values
`x.endpoints` at the view's weights (`RegisterView.fixedClaims`). -/
def registerOuterOutput
    (x : RegisterInput bridge.registration.endpointCount (SlotsPrefixInput logT Unit))
    (τ : Fin bridge.logRecords → F128) (c : Fin (bridge.registration.endpointCount + 2) → F128) :
    SlotsPrefixInput logT
      (CoverageOutput bridge.logRecords bridge.sourceCount bridge.registration.endpointCount) :=
  ⟨x.arithmetic.ρ₁, x.arithmetic.r₁, x.arithmetic.values, ⟨τ, c,
    gatherValue ((RegisterView.ofBridge bridge).withClaims
        ((RegisterView.ofBridge bridge).fixedClaims x.endpoints)).registration bridge.live τ c
      (claimValues ((RegisterView.ofBridge bridge).fixedClaims x.endpoints))⟩⟩

/-- **Registration beside the outer claims checks nothing**: on the transcript of registration
with `τ` and `c`, the verifier makes no check, outputs `registerOuterOutput` and keeps the
committed data.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-134` (`RegisteredCoverage::register`) -/
theorem eval_registerOuterStage
    (x : RegisterInput bridge.registration.endpointCount (SlotsPrefixInput logT Unit))
    (d : O.Data) (τ : Fin bridge.logRecords → F128)
    (c : Fin (bridge.registration.endpointCount + 2) → F128) :
    ((registerOuterStage bridge N).script x).eval d
        (Stage.mapOutTranscript _ (registerIntegerTranscript _ _ τ c)) =
      ([], registerOuterOutput bridge x τ c, d) := by
  refine (Stage.eval_mapOut _ _ _ _ x d _).trans ?_
  dsimp only
  erw [eval_registerInteger]
  rfl

/-- **A transcript of M registration, then `router.slots` in prefix mode**: the membership point
`τ` and the gather coefficients `c` of registration, then a transcript `tr` of the prefix
stage. -/
def registerThenSlotsTranscript (τ : Fin bridge.logRecords → F128)
    (c : Fin (bridge.registration.endpointCount + 2) → F128)
    (tr : OracleTranscript (prefixRouterSlotsStage N
      (rv64imSlotsGathers (bridgeGather bridge) (bridgeGather_le bridge))).spec) :
    OracleTranscript (registerThenSlots bridge N).spec :=
  (registerOuterStage bridge N).seqTranscript (input := id) _
    (Stage.mapOutTranscript _ (registerIntegerTranscript _ _ τ c)) tr

/-- **The verifier's checks of M registration, then `router.slots` in prefix mode.** On an input
`x`, the membership point `τ`, the gather coefficients `c` and a transcript `tr` of the prefix
stage, registration checks nothing, and the verifier makes exactly the checks of the prefix
stage on `registerOuterOutput`: the outer claims and the gathers of the endpoint values at the
view's weights. `eval_rv64imPrefixRouterSlots` writes those checks out.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:330-385` (`register_integer`),
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (lines 192-223) -/
theorem eval_registerThenSlots
    (x : RegisterInput bridge.registration.endpointCount (SlotsPrefixInput logT Unit))
    (d : O.Data) (τ : Fin bridge.logRecords → F128)
    (c : Fin (bridge.registration.endpointCount + 2) → F128)
    (tr : OracleTranscript (prefixRouterSlotsStage N
      (rv64imSlotsGathers (bridgeGather bridge) (bridgeGather_le bridge))).spec) :
    ((registerThenSlots bridge N).script x).eval d (registerThenSlotsTranscript bridge N τ c tr) =
      ((prefixRouterSlotsStage N
          (rv64imSlotsGathers (bridgeGather bridge) (bridgeGather_le bridge))).script
        (registerOuterOutput bridge x τ c)).eval d tr :=
  Stage.eval_seq_of_silent _ id (eval_registerOuterStage bridge N x d τ c) tr

end M

end BinaryJoltQed.Piop.Stages
