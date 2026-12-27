import BinaryJoltQed.Piop.Composition.Full.Embedding.Projection
import BinaryJoltQed.Piop.Composition.Full.Proofs.Typing
import BinaryJoltQed.Piop.Composition.Full.Proofs.WitnessExtraction

/-!
# The full relation at a projecting statement is the epoch-1 relation

Take a full public statement `x` at the shape `shapeOf core placement plan` that projects to an
epoch-1 instance (`Spec.Full.Epoch1.Instance.Projects`). Then the relation that full extraction
proves, `FullRelation fullTyping`, holds of a witness exactly when today's `HaltingSailRun`
holds of its step count at the projection `x.toEpoch1 h`. The witness of the full relation at
such a shape is the step count and `Unit` in place of the advice bytes, so the two witnesses
correspond by `w ↦ w.1`.

## Main results

* `fullRelation_iff_toEpoch1`: the full relation at `x` is the epoch-1 relation at its
  projection.
* `fullRelation_of_toEpoch1`: the direction that soundness transfer uses.
-/

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Full (fullSet)
open Spec.Full.Epoch1 (shapeOf)

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- The public statement of the full instance of `i` is the full instance of `i` read with no
committed table. A public program has none to drop. -/
theorem publicStatementOf_ofEpoch1 (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (admitted : (shapeOf core placement plan).Admitted) :
    publicStatementOf (Spec.Full.Epoch1.Instance.ofEpoch1
        (core := (shapeOf core placement plan).core) (placement := placement) (plan := plan)
        (Program.committedOracle (fullSet core.configuration)) i admitted) =
      Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
        (placement := placement) (plan := plan) (tableFreeOracle (fullSet core.configuration)) i
        admitted :=
  rfl

/-- **The full relation at a projecting statement is the epoch-1 relation at its projection.**
Take a full public statement `x` at `shapeOf core placement plan` that passes
`Instance.Projects`, any input oracle data (a public program has none), and a full witness `w`.
`FullRelation fullTyping` holds of `w` exactly when `HaltingSailRun` holds of the step count
`w.1` at `x.toEpoch1 h`. The advice part of `w` is `Unit`, since the shape has no advice.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem fullRelation_iff_toEpoch1 (x : PublicStatement (shapeOf core placement plan))
    (h : x.Projects) (data : (programBundle (shapeOf core placement plan)).Data)
    (w : Spec.Full.Epoch1.Witness (shapeOf core placement plan)) :
    FullRelation fullTyping (shapeOf core placement plan) (x, data) w ↔
      Spec.Epoch1.HaltingSailRun (x.toEpoch1 h) w.1 := by
  obtain ⟨n, ⟨⟩⟩ := w
  have key := fullRelation_shapeOf_iff fullTyping
    (Spec.Full.Epoch1.baseConfiguration_of_inScope h.scope)
    (fullTyping_baseTyped core.configuration) (x.toEpoch1 h) x.admitted data n
  have back : Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
      (placement := placement) (plan := plan) (tableFreeOracle (fullSet core.configuration))
      (x.toEpoch1 h) x.admitted = x :=
    Spec.Full.Epoch1.Instance.ofEpoch1_toEpoch1 x h
  rw [publicStatementOf_ofEpoch1, back] at key
  exact key

/-- **A halting run of the projection is a witness of the full relation.** This is the direction
of `fullRelation_iff_toEpoch1` that moves knowledge soundness from today's verifier to the full
one: an extracted epoch-1 witness `n` gives the full witness `(n, ())`. -/
theorem fullRelation_of_toEpoch1 (x : PublicStatement (shapeOf core placement plan))
    (h : x.Projects) (data : (programBundle (shapeOf core placement plan)).Data) (n : ℕ)
    (run : Spec.Epoch1.HaltingSailRun (x.toEpoch1 h) n) :
    FullRelation fullTyping (shapeOf core placement plan) (x, data) ((n, ()) : ℕ × Unit) :=
  (fullRelation_iff_toEpoch1 x h data (n, ())).2 run

end BinaryJoltQed.Piop.Composition.Full
