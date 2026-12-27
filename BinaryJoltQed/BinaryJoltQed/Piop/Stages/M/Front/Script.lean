import BinaryJoltQed.Piop.Stages.M.Front.Cert

/-!
# The RV64IM integer front with the script of the integer development

`bitzFrontOStage` commits the auxiliary oracle through `commitOracleStage`, whose script ends,
whatever handle to the new oracle it is given, with the identity map on the extended oracles. The
integer development commits it through `IntegerStage.sendPartials`, whose script ends with the
pair of the input oracles and that handle. Every interpreter passes the handle to the newest slot,
where the two maps agree. As scripts, which are functions of the handle, they differ: for a
schedule with a nonterminal level, a handle whose data is a constant payload `p₀` gives the data
map `(t, p) ↦ (t, p₀)` in one and `(t, p) ↦ (t, p)` in the other. So `bitzFrontOStage.script` is
not `IntegerStage.bitzFront`.

`auxSendOStage` is the commitment with the script `IntegerStage.sendPartials`, certified from
`Integer.partials_complete` and `Integer.partials_round_by_round_sound`. The front composed with it,
`bitzFrontSentOStage`, has the script `IntegerStage.bitzFront` of the integer development, the
live front with the planner's prime source
(`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`), and the claims and
errors of `bitzFrontOStage`.

## Main definitions

* `Rv64imContext.auxSendOStage`: the auxiliary commitment with the script of the integer
  development.
* `Rv64imContext.bitzFrontSentOStage`: the integer front with that commitment.

## Main statements

* `Rv64imContext.auxSendOStage_cert`: the commitment is certified with both errors zero.
* `Rv64imContext.bitzFrontSentOStage_script`: the front's script is `IntegerStage.bitzFront`.
* `Rv64imContext.bitzFrontSentOStage_cert`: the front is certified under `PrimePremise`.
* `Rv64imContext.bitzFrontSentOStage_errBound`, `Rv64imContext.bitzFrontSentOStage_cErrBound`:
  its errors are those of `bitzFrontOStage`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Integer
open scoped ENNReal

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The auxiliary commitment with the script of the integer development**
(`IntegerStage.sendPartials`). The prover commits the bits of the nonterminal partial sums at the
point of the pending query; the claims pass on unchanged. For soundness the output claim is the
pending query on the original data, whatever the payload (`IntegerStage.sentLanguage`); for
completeness it is also that the payload is the honest one (`IntegerStage.honestLanguage`).
`crates/binary-jolt-verifier/src/bitz/front.rs:439` -/
def auxSendOStage :
    OStage ctx.Bundle ctx.front.extended (ctx.front.Stage × BitQuery ctx.front.plan.system)
      (ctx.front.Stage × BitQuery ctx.front.plan.system) where
  spec := auxiliaryProtocolSpec ctx.front.levels.Payload ctx.front.levels.payloadInterface
  script := ctx.front.sendPartials
  keep := Prod.fst
  Pre y d := (y, d) ∈ ctx.front.queryLanguage
  Post y e := (y, e) ∈ ctx.front.sentLanguage
  CompletePost y e := (y, e) ∈ ctx.front.honestLanguage
  err _ := 0
  errBound := 0

/-- The commitment returns the committed data beside the payload. -/
theorem sendPartials_keeps (x : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (d : ctx.Bundle.Data) (tr) : ((ctx.front.sendPartials x).eval d tr).2.2.1 = d := by
  obtain ⟨_, ⟨⟩⟩ := tr
  rfl

/-- An honest commitment from a true query commits the honest payload and keeps the data
(`Integer.partials_complete`). -/
theorem sendPartials_complete (x : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (d : ctx.Bundle.Data) (pre : (x, d) ∈ ctx.front.queryLanguage) :
    CompleteErrAt (ctx.front.sendPartials x) d
      (fun y e => e.1 = d ∧ (y, e) ∈ ctx.front.honestLanguage) 0 := by
  have honest := (complete_iff_honestSuccess ctx.front.sendPartials (Choreo.uniformDraw _) _ _
    0).mp ((partials_complete ctx.front).completeness _) (x, d) () pre
  have mid : CompleteErrAt (ctx.front.sendPartials x) d
      (fun y e => (y, e) ∈ ctx.front.honestLanguage) 0 := honest
  have keeps : ∀ tr, Prod.fst ((ctx.front.sendPartials x).eval d tr).2.2 = d :=
    ctx.sendPartials_keeps x d
  exact CompleteErrAt.of_keeps keeps mid

/-- No committed payload turns a false query true (`Integer.partials_round_by_round_sound`). -/
theorem sendPartials_sound (x : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (d : ctx.Bundle.Data) :
    SoundAt (ctx.front.sendPartials x) d ((x, d) ∈ ctx.front.queryLanguage)
      (fun y e => (y, e) ∈ ctx.front.sentLanguage) fun _ => 0 :=
  SoundAt.of_sound
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).mp (partials_round_by_round_sound ctx.front))
    id fun _ h => h

/-- **The auxiliary commitment is certified** with soundness and completeness errors zero. -/
theorem auxSendOStage_cert : ctx.auxSendOStage.Cert where
  keeps := ctx.sendPartials_keeps
  complete := ctx.sendPartials_complete
  sound := ctx.sendPartials_sound
  bound _ := Finset.sum_const_zero.le

/-- **The integer front of RV64IM with the commitment of the integer development**: the
prime-field prefix, `auxSendOStage`, then the exponent checks. -/
def bitzFrontSentOStage :
    OStage ctx.Bundle ctx.front.extended ctx.front.Stage (ctx.front.Stage × ctx.front.Split) :=
  ctx.bitzPrefixOStage.seq (ctx.auxSendOStage.seq ctx.exponentOStage id) id

/-- **The front's script is the live front of the integer development**,
`IntegerStage.bitzFront` at the planner's prime source: the prime choice and the PIOP over
$\mathbb{F}_q$, the auxiliary commitment, then the exponent checks.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem bitzFrontSentOStage_script :
    ctx.bitzFrontSentOStage.script = ctx.front.bitzFront ctx.source :=
  rfl

/-- **The integer front with the commitment of the integer development is certified** when a
fixed prime is at least `2 ^ logBound` (`PrimePremise`), with the claims of `bitzFrontOStage`. -/
theorem bitzFrontSentOStage_cert (prime : ctx.PrimePremise) : ctx.bitzFrontSentOStage.Cert :=
  (ctx.bitzPrefixOStage_cert prime).seq
    (ctx.auxSendOStage_cert.seq ctx.exponentOStage_cert (fun _ _ h => h) fun _ _ h => h)
    (fun _ _ h => h) fun _ _ h => h

/-- The soundness error of the front is that of `bitzFrontOStage`. -/
theorem bitzFrontSentOStage_errBound :
    ctx.bitzFrontSentOStage.errBound = ctx.bitzFrontOStage.errBound := by
  rw [ctx.bitzFrontOStage_errBound]
  change ctx.prefixErrorBound + (0 + ctx.exponentErrorBound) = _
  rw [zero_add]

/-- The completeness error of the front is that of `bitzFrontOStage`. -/
theorem bitzFrontSentOStage_cErrBound :
    ctx.bitzFrontSentOStage.cErrBound = ctx.bitzFrontOStage.cErrBound := by
  rw [ctx.bitzFrontOStage_cErrBound]
  change primeAbortProbability ctx.source + (0 + 0) = _
  rw [add_zero, add_zero]

end Rv64imContext

end BinaryJoltQed.Piop.Stages
