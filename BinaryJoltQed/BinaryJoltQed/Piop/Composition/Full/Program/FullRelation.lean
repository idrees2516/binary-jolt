import BinaryJoltQed.Piop.Composition.Full.Program.Relation
import BinaryJoltQed.Piop.Composition.Full.Proofs.Typing

/-!
# The full halting relation

This is the relation that the full verifier is about. It is `HaltingRun` with two choices fixed.
The committed tables are `committedOracle`, the bit tables that the verifier reads. The record
typing is `fullTyping`, which types every step of every configuration by its record class. The
relation has no other parameter.

## Main definitions

* `FullHaltingRun`: the halting relation at the committed oracle and the full typing.

## Main statements

* `fullHaltingRun_shapeOf_iff`: under a base configuration it is today's `HaltingSailRun`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (fullSet BaseConfiguration)
open BinaryJoltQed.Spec.Full.Epoch1 (Shape Instance Witness shapeOf)

/-- **The full halting relation.** The witness `w` is a halting run of the instance `i`.

Read it as `CommittedHaltingRun` at `fullTyping`. The committed tables are the verifier's bit
tables. Each step needs the record of its class, and the census bounds those records. For a
committed key, every program that the key's table encodes must halt.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def FullHaltingRun {s : Shape}
    (i : Instance (fullSet s.configuration) (committedOracle (fullSet s.configuration)) s)
    (w : Witness s) : Prop :=
  CommittedHaltingRun fullTyping i w

/-- **Under a base configuration the full halting relation is today's relation.**

Read the premises as follows. `baseCfg` says Zbc, Xgf128, Xkeccak and Xbigint are off. `admitted`
says the full shape passed admission. The witness has no advice bytes, so it is the step count
`n` alone. No typing premise is needed, since `fullTyping` agrees with today's census.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem fullHaltingRun_shapeOf_iff {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (baseCfg : BaseConfiguration core.configuration) (i : Spec.Epoch1.Instance core)
    (admitted : (shapeOf core placement plan).Admitted) (n : ℕ) :
    FullHaltingRun (s := shapeOf core placement plan)
        (Spec.Full.Epoch1.Instance.ofEpoch1 (committedOracle (fullSet core.configuration)) i
          admitted) ((n, ()) : ℕ × Unit) ↔
      Spec.Epoch1.HaltingSailRun i n :=
  Spec.Full.Epoch1.haltingRun_shapeOf_iff (committedSupplement fullTyping) baseCfg
    (fullTyping_baseTyped core.configuration) i admitted n

end BinaryJoltQed.Piop.Composition.Full.Program
