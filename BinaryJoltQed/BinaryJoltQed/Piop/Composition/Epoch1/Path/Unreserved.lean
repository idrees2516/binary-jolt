import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CompressedBudget
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment

/-!
# The path bound of the epoch-1 PIOP without an integer reservation

On every path through the protocol, the challenge errors `binaryJoltNodeError s` sum to at
most the ledger total `binaryJoltError s`. This module proves the bound for an admitted
shape without an integer reservation. The compressed ledger has one row for each challenge
with more than one possible value, and its rows total at most the ledger total.

The statements read the wire, its uniform draws and the compressed ledger from proof
modules. This module therefore imports them.

## Main results

* `fits_along` moves a fit of ledger rows across an equality of wires.
* `binaryJoltError_eq_publicError` identifies the ledger total with the public ledger total.
* `nodeError_of_off` reads the node error from the cut of the public ledger.
* `unreserved_fits` gives every challenge with more than one possible value a separate row.
* `unreserved_total_le` bounds the compressed rows by the ledger total.
* `unreserved_path_le` is the path bound on this branch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.PathBound

open scoped ENNReal
open Interactive Interaction PFunctor.FreeM
open Spec.Epoch1 (Shape Instance)
open PathBudget (Fits atNode)
open SheetExtraction (withSheetsError)

variable {s : Shape}

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **A fit of ledger rows depends only on the wire.** Two equal wires fit the same rows,
whatever uniform draws each carries.

Read `Fits u nodes` as: every challenge of the wire with more than one possible value has a
row of `nodes` at its position. The premise `same` identifies the two wires. Positions count
challenges, not samplers. The draws `u` and `v` therefore need no relation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fits_along {p q : OracleProtocolSpec} (same : p = q) (u : Choreo.UniformChallenges p)
    (v : Choreo.UniformChallenges q) (nodes : List Ledger.Epoch1.Node) :
    Fits u nodes ↔ Fits v nodes := by
  cases same
  exact (PathBudget.uniform_independent u v nodes).1

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The ledger total of an admitted shape is the public ledger total.** Both read the
replay of one chosen admitted instance at zero auxiliary inputs.

Read `Configured.publicError s` as the sum of the errors of `Configured.publicNodes s`. The
instance `i` is needed because a shape with no admitted instance gets the base ledger, while
its public ledger is empty.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem binaryJoltError_eq_publicError (i : Instance s) :
    binaryJoltError s = Configured.publicError s := by
  have h : Nonempty (Instance s) := ⟨i⟩
  rw [Configured.publicError_eq (Classical.choice h) ⟨⟨0, 0⟩, 0, []⟩, binaryJoltError,
    Ledger.Epoch1.ReplayShape.ofShape, dite_eq_left h]

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The node error without an integer reservation.** It reads the public ledger cut at the
native row of cycle reduction.

Read the right side as the lookup of `PathBudget.atNode` in `(RowBlocks.selected s).compressed`,
after the sheet message. The premise `off` selects the branch without an integer
reservation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem nodeError_of_off (off : s.placement.integer = none) :
    binaryJoltNodeError s = withSheetsError s
      (atNode (PublicVerifier.restUniform s).uniform (RowBlocks.selected s).compressed) := by
  rw [binaryJoltNodeError, compressedNodes, ite_eq_left off]

-- CHECK: crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream
/-- **The cut ledger fits the public wire.** Each charged challenge after the sheet message
finds a row of the cut ledger at its position. A challenge is charged when it has more than
one possible value.

Read `Fits` along the public wire `PublicVerifier.rest s` with its uniform draws. The premise
`off` selects the branch without an integer reservation. On an admitted shape the wire is
`WireShape.spec s`, which `CompressedBudget.public_budget` fits. A shape with no admitted
instance has no challenge after the sheet message.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
theorem unreserved_fits (off : s.placement.integer = none) :
    Fits (PublicVerifier.restUniform s).uniform (RowBlocks.selected s).compressed := by
  by_cases h : Nonempty (Instance s)
  · obtain ⟨i⟩ := h
    exact (fits_along (PublicVerifier.rest_off off) _ (WireBudget.uniform s) _).mpr
      (CompressedBudget.public_budget i ⟨⟨0, 0⟩, 0, []⟩ off).1
  · exact (fits_along (PublicVerifier.rest_empty h) _ .done _).mpr trivial

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The cut rows total at most the ledger total.** The cut drops at most the straddle
coefficient row. That row keeps a nonnegative error.

Read `RowBlocks.total` as the sum of the errors of a list of rows. The instance `i` is
needed because the cut splits the public ledger only on an admitted shape. The premise `off`
selects the branch without an integer reservation, where `RowBlocks.selection` proves the
split.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem unreserved_total_le (i : Instance s) (off : s.placement.integer = none) :
    RowBlocks.total (RowBlocks.selected s).compressed ≤ binaryJoltError s := by
  obtain ⟨_, _, full⟩ := RowBlocks.selection i ⟨⟨0, 0⟩, 0, []⟩ off
  rw [binaryJoltError_eq_publicError i, Configured.publicError, full]
  calc RowBlocks.total (RowBlocks.selected s).compressed
      ≤ RowBlocks.total (RowBlocks.selected s).compressed + (RowBlocks.selected s).unused :=
        le_self_add
    _ = RowBlocks.total (RowBlocks.selected s).full := (RowBlocks.Cut.balance _).symm

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound without an integer reservation.** On every path of an admitted shape,
the challenge errors sum to at most the ledger total.

Read `path` as one path through the protocol tree, with every prover message chosen
adaptively. The instance `i` is needed for the total of the compressed rows. The premise
`off` selects the branch without an integer reservation. The proof combines
`PathBudget.withSheets_path_le` with `unreserved_fits` and `unreserved_total_le`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem unreserved_path_le (i : Instance s) (off : s.placement.integer = none)
    (path : Path (binaryJoltProtocolSpec s)) :
    ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
      binaryJoltNodeError s node ≤ binaryJoltError s := by
  rw [nodeError_of_off off]
  exact (PathBudget.withSheets_path_le s _ _ (unreserved_fits off) path).trans
    (unreserved_total_le i off)

end BinaryJoltQed.Piop.Composition.Epoch1.PathBound
