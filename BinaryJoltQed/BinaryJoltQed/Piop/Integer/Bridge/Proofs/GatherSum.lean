import BinaryJoltQed.Piop.Integer.Bridge.Defs.Gather
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube

/-!
# The cube sum of the cycle gather polynomial

The cycle gather batches the prefix gathers of every source at the word-bit point. Its sum over
the cycle cube is the batched evaluation of the prefix gather polynomials at that point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open Interactive Verifier.Transcript Hosted

variable {O : OracleBundle}

/-- **The cycle gather polynomial sums to the combined prefix evaluations**: over the cycle
cube it sums to $\sum_j \alpha_j G_j(r_{\mathrm{bit}})$, the sum of the prefix gather
polynomials at the word-bit point weighted by the batching coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` -/
theorem cubeSum_cycleGatherSummand (view : BridgeView O)
    (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
    (pending : PendingCycleClaim view.sourceCount) (data : O.Data) :
    cubeSum (cycleGatherSummand view weights pending data) =
      ∑ source, pending.alphas source * MvPolynomial.eval pending.bitPoint
        (prefixGatherSummand view weights source data) := by
  rw [cubeSum_eq_sum]
  simp only [cycleGatherSummand, map_sum, map_mul, MvPolynomial.eval_C, eval_tableExtension_vertex]
  simp only [map_sum, map_mul, prefixGatherSummand, eval_tableExtension, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  rfl

end BinaryJoltQed.Piop.Integer.Bridge
