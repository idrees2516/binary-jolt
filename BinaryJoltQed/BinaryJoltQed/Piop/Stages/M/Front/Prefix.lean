import BinaryJoltQed.Piop.Stages.M.Front.Context
import BinaryJoltQed.Piop.Stages.OracleStage
import BinaryJoltQed.Piop.Integer.Proofs.Stage
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.FrontError

/-!
# The prime-field prefix of the RV64IM integer front

The first part of the integer front chooses the prime `q` and runs the PIOP over
`𝔽_q` that reduces the integer equations of the M records to one query on their logical
bits (`crates/binary-jolt-verifier/src/bitz/front.rs:382-390`):

* the prime choice, `prime::verify_stream` (`front.rs:382`): a published Proth prime with no
  draw, or a sampled prime from the raw draws of the transcript
  (`crates/binary-jolt-verifier/src/bitz/prime/mod.rs:158-165`);
* the PIOP over `𝔽_q`, `integer_query_stream` (`front.rs:451`): the joint draw of the
  zero-check point and the equation weights, the record rounds of degree two, the claimed
  residues, the claim weights, the bit rounds of degree two and the final bit value
  (`crates/binary-jolt-verifier/src/bitz/piop/verify.rs:148`, `verify_stream`).

`bitzPrefixOStage` is this script (`Integer.IntegerStage.modularPrefix`) as an oracle stage on
the committed data of the front. It keeps the data, and an honest run fails only when the prime
sampler aborts, with probability `primeAbortProbability`. Its soundness error is the prime's
share and the atoms of the PIOP over `𝔽_q` (`Rv64imContext.prefixErrorBound`).

## Main definitions

* `Rv64imContext.prefixErrorBound`: the total soundness error of the prefix along any run.
* `Rv64imContext.bitzPrefixOStage`: the prefix as an oracle stage.

## Main statements

* `CompleteErrAt.of_keeps`: completeness carries the fact that the run keeps the data.
* `Rv64imContext.bitzPrefixOStage_cert`: the prefix is certified under `PrimePremise`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Integer
open scoped ENNReal

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}

/-- **Completeness carries the kept data.** If every evaluation of `s` at `d` returns data that
`keep` maps back to `d`, then an honest run that succeeds into `post` also returns such data:
the honest prover's output is the verifier's evaluation of the transcript. -/
theorem CompleteErrAt.of_keeps [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {post : A → M.Data → Prop}
    {ε : ℝ≥0∞} {keep : M.Data → O.Data} (keeps : ∀ tr, keep (s.eval d tr).2.2 = d)
    (h : CompleteErrAt s d post ε) :
    CompleteErrAt s d (fun y e => keep e = d ∧ post y e) ε := by
  refine h.trans (prEvent_mono_of_support _ _ _ fun o ho held => ⟨held.1, ?_, held.2⟩)
  have honest := honestOutput_eq_eval (support_simulateQ_subset _ _ ho)
  show keep (honestOutput o).2 = d
  rw [honest]
  exact keeps o.1

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The soundness error of the prefix along any run**: the share of the prime choice
(`primeShare`: zero for a fixed prime, `k/P_lower + 2^(-128)` for a sampled one), and
`m + [E > 1] + 2m + 1 + 2n` atoms of a wide draw reduced modulo `q`, for `m` record variables,
`E` equations and `n` bit variables: the joint draw, two per record round, one for the claim
weights and two per bit round (`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites`).
The prime share uses the prime count that the source's interval stores; with only the
nonemptiness bound of `Composition.idealInterval` it is at least one for a full-width class. At
the planner's source, with the published interval, it is at most `1/P + 2^(-128) < 1`
(`Rv64imContext.prefixErrorBound_le_planned`, `publishedPrimeShare_lt_one`; see the
implementation notes of `M/Front/Context.lean`). -/
def prefixErrorBound : ℝ≥0∞ :=
  primeShare ctx.source ctx.front.plan.system.logBound +
    ((ctx.front.plan.system.logRecords +
        (if 1 < ctx.front.plan.system.equationCount then 1 else 0) +
        2 * ctx.front.plan.system.logRecords + 1 + 2 * ctx.front.plan.system.logBits : ℕ) :
      ℝ≥0∞) * wideDrawAtom ctx.source.primeLow

/-- **The prime-field prefix as an oracle stage.** From the claims `x` before the prime choice,
the verifier chooses `q`, runs the PIOP over `𝔽_q` and outputs `x` beside the pending
query `(q, r, u)` on the logical record bits. The committed data does not change. The input claim
is that the carried claims hold and the integer equations hold on the record bits
(`IntegerStage.inputLanguage`); the output claim is that the carried claims hold and the query is
true, with a positive modulus that fits every exponent level (`IntegerStage.queryLanguage`). An
honest run fails only when the sampler aborts.
`crates/binary-jolt-verifier/src/bitz/front.rs:382-390` -/
def bitzPrefixOStage :
    OStage ctx.Bundle ctx.Bundle ctx.front.Stage (ctx.front.Stage × BitQuery ctx.front.plan.system)
    where
  spec := bitzFrontProtocolSpec ctx.source ctx.front.plan.system
  script := ctx.front.modularPrefix ctx.source
  keep := id
  Pre x d := (x, d) ∈ ctx.front.inputLanguage
  Post y d := (y, d) ∈ ctx.front.queryLanguage
  err := bitzFrontRoundError ctx.source ctx.front.plan.system
  errBound := ctx.prefixErrorBound
  cErrBound := primeAbortProbability ctx.source

/-- Along every run of the prefix the errors add up to `prefixErrorBound`. -/
theorem sum_bitzFrontRoundError (path) :
    ∑ c ∈ challengeNodesOn oracleRoles (bitzFrontProtocolSpec ctx.source ctx.front.plan.system)
      path, bitzFrontRoundError ctx.source ctx.front.plan.system c = ctx.prefixErrorBound := by
  refine (sum_challengeNodesOn_combineDraw _ _ _ _ path).trans ?_
  rw [sum_primeError_path, sum_modularFrontRoundError_path]
  rfl

/-- **The prime-field prefix is certified** when a fixed prime is at least `2 ^ logBound`
(`PrimePremise`). Every run keeps the committed data. From true input claims an honest run ends
with a true query except when the prime sampler aborts (`Integer.prefix_complete`). From false
input claims an accepting run ends with a true query only through a bad challenge, charged by
`bitzFrontRoundError` (`Integer.prefix_round_by_round_sound`); without `PrimePremise` a fixed
prime may divide a nonzero residual, and this fails. -/
theorem bitzPrefixOStage_cert (prime : ctx.PrimePremise) : ctx.bitzPrefixOStage.Cert where
  keeps x d tr := congrArg (fun r => r.2.2) (StageProof.prefix_eval ctx.front d ctx.source x tr).1
  complete x d pre := CompleteErrAt.of_keeps (keep := id)
    (fun tr => congrArg (fun r => r.2.2) (StageProof.prefix_eval ctx.front d ctx.source x tr).1)
    ((complete_iff_honestSuccess _ _ _ _ _).mp (prefix_complete ctx.front ctx.source ctx.fits)
      (x, d) () pre)
  sound _ _ := SoundAt.of_sound (prefix_round_by_round_sound ctx.front ctx.source prime) id
    fun _ h => h
  bound path := (ctx.sum_bitzFrontRoundError path).le

end Rv64imContext

end BinaryJoltQed.Piop.Stages
