import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.ClosingFields

/-!
# The affine peel bound

The slot batch tests one sum: the residuals of every registered gather, batched under one $\alpha$
(`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`). A provider that
registers after a binary product's coefficients are drawn is separated from the earlier ones at
its own coefficient draw. Its share of the sum is $\sum_k c_k e_k$, where $e_k$ is the error of
its $k$-th claim, and the residual of the earlier providers, `rest`, is fixed before the draw. If
the earlier residual is not zero or some claim of the provider is false, uniform coefficients
make the residual through the provider vanish with chance at most one loss
(`prEvent_affine_eq_zero_le`).

## Main results

* `prEvent_affine_eq_zero_le`: the bound, from a nonzero earlier residual or a false claim.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open OracleComp
open Verifier.Transcript (F128)
open scoped ENNReal

/-- **A provider's coefficients peel one provider off the residual.** Let `rest` be the residual
of the providers registered before this one and `errors` the errors of its claims, both fixed
before its coefficients `c` are drawn. If `rest` is not zero or some claim is false, the residual
through the provider, `rest` plus $\sum_k c_k e_k$, vanishes with chance at most one loss over
uniform coefficients. When the claims are true the share is zero and the residual stays `rest`;
otherwise the bound is `Schedule.SlotHandoff.crossing_share_coefficients`.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:187-190` (`gather_lambdas::<3>`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:58-61` (`gather_lambdas::<5>`) -/
theorem prEvent_affine_eq_zero_le {n : ℕ} (rest : F128) (errors : Fin n → F128)
    (false_start : rest ≠ 0 ∨ errors ≠ 0) :
    Pr{let c ← $ᵗ (Fin n → F128)}[rest + dotProduct c errors = 0] ≤ Ledger.nodeError 1 := by
  by_cases true_claims : errors = 0
  · refine (prEvent_eq_zero_of_forall_not _ _ fun c held => ?_).trans_le zero_le
    rw [true_claims, dotProduct_zero, add_zero] at held
    exact false_start.resolve_right (not_not.mpr true_claims) held
  · exact Schedule.SlotHandoff.crossing_share_coefficients rest errors true_claims

end BinaryJoltQed.Piop.Composition.Full
