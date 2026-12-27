import ArkLib.Interactive.Security.Implications.RoundByRound
import BinaryJoltQed.Piop.Chains.Defs.MergedTick

/-!
# The error of the merged tick along a path

The soundness error of a protocol is bounded by the largest sum of its round-by-round errors
along a path. The tick `tick` charges the second opening's error and $1/|\mathbb{F}|$ on two
nodes. The merged tick charges the body's error, then the point's error plus $1/|\mathbb{F}|$ on
one node. This file shows that the two sums agree.

* `tick_pathError_eq`, `mergedTick_pathError_eq`: each sum, split by the parts of the tick.
* `mergedTick_pathError_eq_tick`: the two sums are equal on paths with the same first opening and
  the same batched rounds, when the second opening's sum is the body's sum plus `pointError`.

## Main definitions

* `tickFirstPath`, `tickSecondPath`, `tickTailPath`: the parts of a path of `tick`.
* `mergedTickFirstPath`, `mergedTickBodyPath`, `mergedTickTailPath`: those of the merged tick.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction PFunctor FreeM CoreDefinitions Verifier.Transcript
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### The parts of a path -/

/-- The part of a path of `tick` in the first layer's opening. -/
def tickFirstPath (u : Layer O X) (v : Layer O Y) (path : Path (tickSpec u v)) :
    Path u.openSpec :=
  (Path.split u.openSpec (fun _ => FreeM.append v.openSpec fun _ => tickBatchSpec u v) path).1

/-- The part of a path of `tick` after the first layer's opening. -/
private def tickAfterFirst (u : Layer O X) (v : Layer O Y) (path : Path (tickSpec u v)) :
    Path (FreeM.append v.openSpec fun _ => tickBatchSpec u v) :=
  (Path.split u.openSpec (fun _ => FreeM.append v.openSpec fun _ => tickBatchSpec u v) path).2

/-- The part of a path of `tick` in the second layer's opening. -/
def tickSecondPath (u : Layer O X) (v : Layer O Y) (path : Path (tickSpec u v)) :
    Path v.openSpec :=
  (Path.split v.openSpec (fun _ => tickBatchSpec u v) (tickAfterFirst u v path)).1

/-- The part of a path of `tick` in the batched rounds, the reports and the closings. -/
def tickTailPath (u : Layer O X) (v : Layer O Y) (path : Path (tickSpec u v)) :
    Path (tickSumcheckSpec u v) :=
  (Path.split (Batching.combineClaimsProtocolSpec (Fin 2 → F128)) (fun _ => tickSumcheckSpec u v)
    (Path.split v.openSpec (fun _ => tickBatchSpec u v) (tickAfterFirst u v path)).2).2

/-- The part of a path of the merged tick in the first layer's opening. -/
def mergedTickFirstPath (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (path : Path (mergedTickSpec u v w)) : Path u.openSpec :=
  (Path.split u.openSpec (fun _ => FreeM.append w.bodySpec fun _ => mergedBatchSpec u v w)
    path).1

/-- The part of a path of the merged tick after the first layer's opening. -/
private def mergedTickAfterFirst (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (path : Path (mergedTickSpec u v w)) :
    Path (FreeM.append w.bodySpec fun _ => mergedBatchSpec u v w) :=
  (Path.split u.openSpec (fun _ => FreeM.append w.bodySpec fun _ => mergedBatchSpec u v w)
    path).2

/-- The part of a path of the merged tick in the body of the second opening. -/
def mergedTickBodyPath (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (path : Path (mergedTickSpec u v w)) : Path w.bodySpec :=
  (Path.split w.bodySpec (fun _ => mergedBatchSpec u v w) (mergedTickAfterFirst u v w path)).1

/-- The part of a path of the merged tick in the batched rounds, the reports and the closings. -/
def mergedTickTailPath (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (path : Path (mergedTickSpec u v w)) : Path (tickSumcheckSpec u v) :=
  (Path.split (oneDrawSpec (MergedChallenge w)) (fun _ => tickSumcheckSpec u v)
    (Path.split w.bodySpec (fun _ => mergedBatchSpec u v w) (mergedTickAfterFirst u v w path)).2).2

/-! ### The sums along a path -/

/-- **One draw charges its error once.** Along every path of one draw, a constant error `c` sums
to `c`. -/
theorem oneDraw_pathError (C : Type) (c : ℝ≥0∞) (path : Path (oneDrawSpec C)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (oneDrawSpec C) path, c = c := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **The error of `tick` along a path, by parts.** It is the first opening's sum, plus the second
opening's sum, plus $1/|\mathbb{F}|$ for the coefficients, plus the sum of the batched rounds, the
reports and the closings. -/
theorem tick_pathError_eq (u : Layer O X) (v : Layer O Y) (path : Path (tickSpec u v)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) path, tickError u v node =
      ∑ node ∈ challengeNodesOn oracleRoles u.openSpec (tickFirstPath u v path), u.openError node +
        ∑ node ∈ challengeNodesOn oracleRoles v.openSpec (tickSecondPath u v path),
          v.openError node + (Fintype.card F128 : ℝ≥0∞)⁻¹ +
        ∑ node ∈ challengeNodesOn oracleRoles (tickSumcheckSpec u v) (tickTailPath u v path),
          tickSumcheckError u v node := by
  simp only [tickError, tickSumcheckError, sum_challengeNodesOn_combineDraw, tickFirstPath,
    tickSecondPath, tickTailPath, tickAfterFirst]
  rw [oneDraw_pathError (Fin 2 → F128)]
  ring

/-- **The error of the merged tick along a path, by parts.** It is the first opening's sum, plus
the body's sum, plus `pointError` and $1/|\mathbb{F}|$ for the merged draw, plus the sum of the
batched rounds, the reports and the closings. -/
theorem mergedTick_pathError_eq (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (path : Path (mergedTickSpec u v w)) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v w) path, mergedTickError u v w node =
      ∑ node ∈ challengeNodesOn oracleRoles u.openSpec (mergedTickFirstPath u v w path),
          u.openError node +
        ∑ node ∈ challengeNodesOn oracleRoles w.bodySpec (mergedTickBodyPath u v w path),
          w.bodyError node + (w.pointError + (Fintype.card F128 : ℝ≥0∞)⁻¹) +
        ∑ node ∈ challengeNodesOn oracleRoles (tickSumcheckSpec u v)
          (mergedTickTailPath u v w path), tickSumcheckError u v node := by
  simp only [mergedTickError, sum_challengeNodesOn_combineDraw, mergedTickFirstPath,
    mergedTickBodyPath, mergedTickTailPath, mergedTickAfterFirst]
  rw [oneDraw_pathError (MergedChallenge w)]
  ring

/-- **The merged tick and `tick` charge the same error along matching paths.** Take a path `p`
of the merged tick and a path `q` of `tick` with the same first opening and the same batched
rounds, reports and closings. Suppose the second opening's error along `q` is the body's error
along `p` plus `pointError`. Then the two sums are equal.

The premise `second` holds for the Keccak layer on every pair of paths. Its opening charges one
constant, its body nothing, and its point that constant (`keccakMergedTick_pathError_eq_tick`). -/
theorem mergedTick_pathError_eq_tick (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (p : Path (mergedTickSpec u v w)) (q : Path (tickSpec u v))
    (first : tickFirstPath u v q = mergedTickFirstPath u v w p)
    (tail : tickTailPath u v q = mergedTickTailPath u v w p)
    (second : ∑ node ∈ challengeNodesOn oracleRoles v.openSpec (tickSecondPath u v q),
        v.openError node =
      ∑ node ∈ challengeNodesOn oracleRoles w.bodySpec (mergedTickBodyPath u v w p),
        w.bodyError node + w.pointError) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v w) p, mergedTickError u v w node =
      ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) q, tickError u v node := by
  rw [mergedTick_pathError_eq, tick_pathError_eq, first, tail, second]
  ring

end BinaryJoltQed.Piop.Chains
