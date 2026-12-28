import BinaryJoltQed.Piop.Stages.M.Front.Prefix
import BinaryJoltQed.Piop.Integer.Proofs.Single

/-!
# The auxiliary commitment and the exponent checks of the RV64IM integer front

After the PIOP over $\mathbb{F}_q$ the prover commits the auxiliary oracle, the bits of the
nonterminal partial sums of the exponent forest, and the verifier checks the pending query
through the forest over $\mathbb{F}_{2^{128}}$
(`crates/binary-jolt-verifier/src/bitz/front.rs:443-478`):

* the commitment, `auxiliary::commit_stream` (`front.rs:451`): the verifier reads a WHIR
  commitment and binds it to the transcript, and reads nothing when the schedule has one level
  (`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204-221`);
* the exponent checks (`front.rs:452-460` and `verify_exponent`, `front.rs:469`): the terminal
  partials and their target, the column point $\kappa$, the nonterminal roots, the slot point
  $\sigma$, the arity-four product layers, the leaf values, the combination coefficients and the
  source splits.

`auxCommitOStage` is the commitment as an oracle stage (`commitOracleStage`): soundness says
nothing of the committed oracle, and completeness says that it is the honest one.
`exponentOStage` is the exponent script (`Integer.IntegerStage.openPartials`), sound from any
committed oracle and complete from the honest one. The model always commits the payload; with one
level the payload has no bit (`payload_subsingleton`), which matches Rust's absent commitment.

## Main definitions

* `Rv64imContext.honestPayload`: the payload an honest prover commits.
* `Rv64imContext.auxCommitOStage`: the auxiliary commitment as an oracle stage.
* `Rv64imContext.exponentErrorBound`: the largest total soundness error of the exponent checks.
* `Rv64imContext.exponentOStage`: the exponent checks as an oracle stage.

## Main statements

* `Rv64imContext.payload_subsingleton`: with one level the payload carries no information.
* `Rv64imContext.auxCommitOStage_cert`: the commitment is certified with both errors zero.
* `Rv64imContext.exponentOStage_cert`: the exponent checks are certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Integer
open scoped ENNReal

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The honest payload**: the bits of every nonterminal partial sum of the exponent forest at
the point `r` of the pending query, computed from the record bits of the committed data.
`crates/binary-jolt-prover/src/bitz/front/arithmetic.rs::IntegerRun::prove_arithmetic` -/
def honestPayload (input : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (d : ctx.Bundle.Data) : ctx.front.levels.Payload :=
  ctx.front.levels.packTables (ctx.front.levels.honestAuxiliaryTables input.2.point
    (ctx.front.bits d))

/-- **With one level the payload carries no information**: a schedule without nonterminal
levels has a payload of no bits, so every committed payload is the honest one. Rust then reads no
commitment (`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:209-211`). -/
theorem payload_subsingleton (single : ctx.front.levels.nonterminalCount = 0) :
    Subsingleton ctx.front.levels.Payload := by
  have empty : ctx.front.levels.payloadSize = 0 := by
    simp only [ExponentSchedule.payloadSize, single, ↓reduceIte]
  exact ⟨fun a b => funext fun i => (Fin.cast empty i).elim0⟩

/-- **The auxiliary commitment as an oracle stage.** The prover commits the payload; the claims
pass on unchanged. For soundness the output claim is the pending query on the original data,
whatever the payload (`IntegerStage.sentLanguage`). For completeness it is also that the payload
is the honest one (`IntegerStage.honestLanguage`). The verifier draws and checks nothing.
`crates/binary-jolt-verifier/src/bitz/front.rs:455` -/
def auxCommitOStage :
    OStage ctx.Bundle ctx.front.extended (ctx.front.Stage × BitQuery ctx.front.plan.system)
      (ctx.front.Stage × BitQuery ctx.front.plan.system) :=
  commitOracleStage ctx.front.levels.Payload ctx.front.levels.payloadInterface ctx.honestPayload
    (fun y d => (y, d) ∈ ctx.front.queryLanguage) fun y d => (y, d) ∈ ctx.front.queryLanguage

/-- **The auxiliary commitment is certified** with soundness and completeness errors zero. -/
theorem auxCommitOStage_cert : ctx.auxCommitOStage.Cert :=
  commitOracleStage_cert _ _ _ _ _

/-- **The largest total soundness error of the exponent checks** over the runs of the exponent
protocol: along each run, the errors that `IntegerStage.openingError` charges to the column point,
the slot point, each layer round and selector, and the combination coefficients
(`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::Batch::grind_sites`). -/
def exponentErrorBound : ℝ≥0∞ :=
  ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles
    (logicalArgumentProtocolSpec ctx.front.levels ctx.front.sources) path,
      ctx.front.openingError c

/-- **The exponent checks as an oracle stage.** From the pending query $(q, r, u)$ beside the
committed payload, the verifier checks $q > 0$, runs the exponent forest and the leaf split, and
outputs the split with its normalized claims on the record bits and the payload. For soundness
the input claim is the true query whatever the payload (`IntegerStage.sentLanguage`); for
completeness it is also that the payload is honest (`IntegerStage.honestLanguage`). The output
claim is that the carried claims and the normalized claims hold (`IntegerStage.outputLanguage`).
The committed data does not change.
`crates/binary-jolt-verifier/src/bitz/front.rs:456-464`, `front.rs:469` (`verify_exponent`) -/
def exponentOStage :
    OStage ctx.front.extended ctx.front.extended (ctx.front.Stage × BitQuery ctx.front.plan.system)
      (ctx.front.Stage × ctx.front.Split) where
  spec := logicalArgumentProtocolSpec ctx.front.levels ctx.front.sources
  script := ctx.front.openPartials
  keep := id
  Pre y e := (y, e) ∈ ctx.front.sentLanguage
  Post z e := (z, e) ∈ ctx.front.outputLanguage
  CompletePre y e := (y, e) ∈ ctx.front.honestLanguage
  err := ctx.front.openingError
  errBound := ctx.exponentErrorBound

/-- The exponent checks return the committed data they were given. -/
theorem openPartials_keeps (x : ctx.front.Stage × BitQuery ctx.front.plan.system)
    (e : ctx.front.extended.Data) (tr) : ((ctx.front.openPartials x).eval e tr).2.2 = e := by
  dsimp only [IntegerStage.openPartials]
  rw [Choreo.eval_check, eval_keepOracles]
  rfl

/-- **The exponent checks are certified.** They keep the committed data. From an honest payload
every honest run accepts with true normalized claims (`Integer.exponentChecks_complete`). From a
false query, whatever the payload, an accepting run ends with true claims only through a bad
challenge charged by `IntegerStage.openingError` (`Integer.exponentChecks_round_by_round_sound`).
-/
theorem exponentOStage_cert : ctx.exponentOStage.Cert where
  keeps := ctx.openPartials_keeps
  complete x e pre := CompleteErrAt.of_keeps (keep := id) (ctx.openPartials_keeps x e)
    ((complete_iff_honestSuccess _ _ _ _ 0).mp
      ((exponentChecks_complete ctx.front).completeness _) (x, e) () pre)
  sound _ _ := SoundAt.of_sound (exponentChecks_round_by_round_sound ctx.front) id fun _ h => h
  bound path := le_iSup (fun path => ∑ c ∈ challengeNodesOn oracleRoles
    (logicalArgumentProtocolSpec ctx.front.levels ctx.front.sources) path,
      ctx.front.openingError c) path

end Rv64imContext

end BinaryJoltQed.Piop.Stages
