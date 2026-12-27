import BinaryJoltQed.Piop.Composition.Configured.Epoch1.Statements
import BinaryJoltQed.Piop.Composition.Epoch1.Path.Reserved

/-!
# The path bound of the epoch-1 PIOP

On every path through the protocol, the challenge errors `binaryJoltNodeError s` sum to at
most the ledger total `binaryJoltError s`. This module joins the two branches of the
placement and the shapes with no admitted instance. The path statements of
`Composition/Epoch1/Statements.lean` and `Composition/Configured/Epoch1/Statements.lean`
follow.

## Main results

* `empty_path` gives zero error on every path of a shape with no admitted instance.
* `pathError_le` is the path bound for every shape.
* `binaryJoltPathErrorLe` proves `Epoch1.BinaryJoltPathErrorLe`.
* `configured_binaryJoltPathErrorLe` proves `Configured.Epoch1.BinaryJoltPathErrorLe`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.PathBound

open scoped ENNReal
open Interactive Interaction PFunctor.FreeM
open Spec.Epoch1 (Shape Instance)

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **A shape with no admitted instance charges nothing.** On every path, the challenge
errors sum to zero.

Read `path` as one path through the protocol tree. The premise `h` says that no instance
is admitted at the shape. Then the public wire after the sheet message is empty
(`PublicVerifier.rest_empty`), and the sheet message has no challenge. Every path thus
reads no row of the compressed ledger.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem empty_path {s : Shape} (h : ¬ Nonempty (Instance s))
    (path : Path (binaryJoltProtocolSpec s)) :
    ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
      binaryJoltNodeError s node = 0 := by
  let sheets := (@SheetExtraction.withSheetsUniform s (PublicVerifier.rest s)
    (PublicVerifier.restUniform s)).uniform
  have fit : PathBudget.Fits sheets [] :=
    (fits_along (PublicVerifier.rest_empty h) (PublicVerifier.restUniform s).uniform .done
      []).mpr trivial
  obtain ⟨k, size, cost⟩ := PathBudget.path_prefix sheets [] fit path
  have same : binaryJoltNodeError s =
      PathBudget.onDraw sheets (PathBudget.lookup (compressedNodes s)) :=
    (PathBudget.withSheets_atNode s (PublicVerifier.restUniform s).uniform
      (compressedNodes s)).symm
  rw [same, cost ℝ≥0∞ (PathBudget.lookup (compressedNodes s)), Nat.le_zero.mp size,
    Finset.sum_range_zero]

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound.** On every path through the protocol, the challenge errors sum to at
most the ledger total of the shape.

Read `path` as one path through the protocol tree, with every prover message chosen
adaptively. The bound holds for every shape. The statement therefore needs no scope
premise. A shape with no admitted instance charges nothing (`empty_path`). Otherwise the
placement selects `unreserved_path_le` or `reserved_path_le`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem pathError_le (s : Shape) (path : Path (binaryJoltProtocolSpec s)) :
    ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
      binaryJoltNodeError s node ≤ binaryJoltError s := by
  by_cases h : Nonempty (Instance s)
  · obtain ⟨i⟩ := h
    by_cases off : s.placement.integer = none
    · exact unreserved_path_le i off path
    · exact reserved_path_le i off path
  · rw [empty_path h path]
    exact bot_le

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound for RV64IM_Zicclsm.** This is `pathError_le` at the shapes with mask 3.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem binaryJoltPathErrorLe : Epoch1.BinaryJoltPathErrorLe := by
  intro s _ path
  exact pathError_le s path

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound for every configuration in scope.** This is `pathError_le` at the
shapes in scope.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem configured_binaryJoltPathErrorLe : Configured.Epoch1.BinaryJoltPathErrorLe := by
  intro s _ path
  exact pathError_le s path

end BinaryJoltQed.Piop.Composition.Epoch1.PathBound
