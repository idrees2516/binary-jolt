import BinaryJoltQed.Piop.Composition.Full.Defs.Typing
import BinaryJoltQed.Piop.Composition.Full.Embedding.Relation

/-!
# The record typing of a configuration agrees with today's typing

`fullTyping` types every step of a configuration's instruction set. This module shows that it
types base instructions as today's census does, at every configuration. Under a configuration
with no add-on it is `baseTyping`, the typing that the base collapse uses.

## Main statements

* `fullTyping_baseTyped`: `fullTyping` types base instructions as `rv64imTyping` does.
* `fullTyping_eq_baseTyping`: with Zbc, Xgf128, Xkeccak and Xbigint off, it is `baseTyping`.
* `carrylessOp_carrylessClass`, `gfOp_gfClass`: the class indices name the operations in the
  order that the record checks use.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (BaseConfiguration)
open BinaryJoltQed.Spec.Full.Epoch1 (BaseTyped baseTyping)

/-- **`fullTyping` agrees with today's census on base instructions.** At every configuration, a
base instruction has the record type that `rv64imTyping` gives it. -/
theorem fullTyping_baseTyped (configuration : Configuration) :
    BaseTyped (fullTyping configuration) :=
  fun _ _ => rfl

/-- **With no add-on, `fullTyping` is `baseTyping`.** The premise `base` says Zbc, Xgf128,
Xkeccak and Xbigint are off. Then every instruction is a base instruction, and the two typings
agree on those. -/
theorem fullTyping_eq_baseTyping {configuration : Configuration}
    (base : BaseConfiguration configuration) :
    fullTyping configuration = baseTyping configuration := by
  have agree : ∀ instruction state, (fullTyping configuration).recordType instruction state =
      (baseTyping configuration).recordType instruction state := by
    rintro ⟨⟨member, present⟩, instruction⟩ state
    obtain rfl := (base.present_iff member).1 present
    rfl
  unfold fullTyping RecordTyping.union baseTyping
  congr 1
  funext instruction state
  exact agree instruction state

/-- `carrylessClass` inverts `Piop.Binary.carrylessOp`: class `c` names operation
`carrylessOp c`. -/
theorem carrylessOp_carrylessClass (op : BinaryJoltQed.Full.Zbc.Op) :
    Binary.carrylessOp (carrylessClass op) = op := by
  cases op <;> rfl

/-- `gfClass` inverts `Piop.Binary.gfOp`: class `c` names operation `gfOp c`. -/
theorem gfOp_gfClass (op : Ext.Gf128.Op) : Binary.gfOp (gfClass op) = op := by
  cases op <;> rfl

end BinaryJoltQed.Piop.Composition.Full
