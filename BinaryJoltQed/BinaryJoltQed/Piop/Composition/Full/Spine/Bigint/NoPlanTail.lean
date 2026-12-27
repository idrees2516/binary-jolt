import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Contents

/-!
# No Xbigint parts exist once a shape has no joint plan

`BigintParts.tailParts` asks for a front tail at every shape, and the tail holds an exponent
forest over the bits of the ledger's front. At a shape without a joint plan that front is the
empty front, whose plan has bit logarithm zero (`logBits = 0`), and an exponent forest at bit
logarithm zero does not exist: the row logarithm of its first level would need to be at least
one and at most zero.

So `BigintParts H` has no value as soon as one shape has no joint plan, and a theorem that takes
a `BigintParts` argument holds vacuously. Rust plans no exponent forest at such a shape: the
front runs only with a joint plan
(`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`,
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level::admitted`).

## Main results

* `exponentSchedule_zero_false`: no exponent forest exists at bit logarithm zero.
* `BigintParts.false_of_plan_none`: a value of `BigintParts` and a shape without a joint plan
  give `False`.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Integer (ExponentSchedule chainLogBits)

/-- **No exponent forest exists at bit logarithm zero** (`ExponentSchedule 0`): the row
logarithm of level zero would need to be at least one and at most `chainLogBits 0 _ 0 = 0`.
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level::admitted` -/
theorem exponentSchedule_zero_false (e : ExponentSchedule 0) : False := by
  have hPos := e.logRows_pos 0 (Nat.zero_le _)
  have hLe := e.logRows_le 0 (Nat.zero_le _)
  simp only [chainLogBits] at hLe
  omega

/-- **The Xbigint parts have no value at a shape without a joint plan.** The tail that
`tailParts` gives there is an exponent forest at the empty front's bit logarithm zero. -/
theorem BigintParts.false_of_plan_none {H : HostObjects} (C : BigintParts H) {s : Shape}
    (h : s.plan = none) : False := by
  have e := (C.tailParts s).schedule
  simp only [xbigintArithmeticFront, Spec.Full.Epoch1.Shape.arithmeticInput, h, Option.map_none,
    Option.getD_none, Spec.Full.Epoch1.emptyFront] at e
  exact exponentSchedule_zero_false e

end BinaryJoltQed.Piop.Composition.Full.Spine
