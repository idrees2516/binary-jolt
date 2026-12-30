import BinaryJoltQed.Piop.Stages.Configured.Cycle.GatherCert
import BinaryJoltQed.Piop.Stages.M.Bridge.Cycles

/-!
# Certificate of `router.cycles` for RV64IM with registered M gathers

`M.rv64imRouterCyclesStage` is certified when the native routers satisfy their member facts and
the gather reads the true cells from their sent values (`CycleGather.ReadsNative`), and
its error is $(5t + 1)/|F|$ when the native batch has $t$ rounds of degree five: the M gather
member has degree two over the same $t$ rounds, so each round keeps the native degree five, and
the batch draws one coefficient per member. Rust's error is the same: no link phase and no bind
for RV64IM, one coefficient per member and $t$ rounds of degree five.

The pending claim of `router.slots` is the input claim of the gather member when each prefix
gather polynomial, read at $r_{\mathrm{bit}}$, is the cycle sum of its source
(`M.CycleSources.holds_of_slots`).

## Main statements

* `M.CycleSources.holds_iff`: the input claim of the gather member, per source.
* `M.CycleSources.holds_of_slots`: the output claim of prefix `router.slots` gives it.
* `M.rv64imRouterCyclesStage_cert`: the stage is certified.
* `M.rv64imRouterCyclesStage_errBound`: its error is $(5t + 1)/|F|$.

## References

* `crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::plan`
  (lines 158-163): the hosted degrees `CYCLE_DEGREE` over $\log T$ rounds.
* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 706-760).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

namespace M

namespace CycleSources

variable {O : OracleBundle} {Γ : Type} {t n : ℕ} (T : CycleSources O Γ t n)

/-- **The input claim of the M gather member**, per source: the residual `c` is
$\sum_j \alpha_j \sum_\tau W_j(\tau)\,S_j(\tau)$. -/
theorem holds_iff (y : RouterCyclesInput Γ n) (d : O.Data) (c : F128) :
    T.gather.Holds y d c ↔ c = ∑ j, y.pending.alphas j * ∑ τ, cycleTable t (T.weight y d j) τ *
      cycleTable t (fun τ => T.sourceAt y (fun e => T.cell y d e τ) (fun i => T.read y d i τ) j)
        τ := by
  refine Eq.congr_right (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **The pending claim of `router.slots` is the gather member's input claim** when the prefix
gather polynomial $G_j$ of each source, read at $r_{\mathrm{bit}}$, is the cycle sum of its
source: the output claim of prefix `router.slots` on the residual (`M.rv64imSlotsGathers_post_iff`)
then states it. -/
theorem holds_of_slots {y : RouterCyclesInput Γ n} {d : O.Data}
    (P : Fin n → MvPolynomial (Fin Integer.Bridge.wordBits) F128)
    (prefix_sum : ∀ j, MvPolynomial.eval y.pending.bitPoint (P j) =
      ∑ τ, cycleTable t (T.weight y d j) τ * cycleTable t
        (fun τ => T.sourceAt y (fun e => T.cell y d e τ) (fun i => T.read y d i τ) j) τ)
    (post : y.pending.residual =
      ∑ j, y.pending.alphas j * MvPolynomial.eval y.pending.bitPoint (P j)) :
    T.gather.Holds y d y.pending.residual :=
  (T.holds_iff y d _).mpr (post.trans (Finset.sum_congr rfl fun j _ => by rw [prefix_sum j]))

end CycleSources

variable {O : OracleBundle} {NIn NOut : Type} {N : Batch O NIn NOut} {ι : Type} (S : N.Side ι)
  {Γ : Type} {t n : ℕ} (T : CycleSources O Γ t n) (native : N.SentOut → T.Cell → F128)
  (bitOf : NIn → Fin Integer.Bridge.wordBits → F128)

/-- **`router.cycles` for RV64IM with registered M gathers is certified** when the native routers
satisfy their member facts and the cells that the terminal reads from their sent values are the
gather's true cells (`CycleGather.ReadsNative`). -/
theorem rv64imRouterCyclesStage_cert (hN : N.MemberFacts)
    (hR : T.gather.ReadsNative N native (cyclesGatherInput bitOf)) :
    (rv64imRouterCyclesStage N S T native bitOf).Cert :=
  CycleGather.stageOn_cert S hN hR _

/-- **The error of `router.cycles` for RV64IM with registered M gathers** is $(5t + 1)/|F|$ when
the native batch has $t$ rounds of degree five: $1/|F|$ at the batch coefficients and $5/|F|$ at
each of the $t$ rounds, whose degree is the native five since the gather member has degree two.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs:145` (`CYCLE_DEGREE = 2`) -/
theorem rv64imRouterCyclesStage_errBound (rounds : N.rounds = t)
    (degree : ∀ j, N.degree j = 5) :
    (rv64imRouterCyclesStage N S T native bitOf).errBound =
      ((5 * t + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 :=
  hostExtendOn_errBound_five N _ rounds degree rfl fun _ => show 2 ≤ 5 by decide

end M

end BinaryJoltQed.Piop.Stages
