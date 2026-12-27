import BinaryJoltQed.Piop.Ledger.Defs.Full.Arithmetic

/-!
# The BitZ front under Xbigint: sizes and the M case

The front under Xbigint reads $E$ and $D$ from the Xbigint version. This file checks its joint
draw against Rust's coverage row and shows that it is the M front when no Xbigint class is
occupied.

## Main statements

* `ArithmeticFront.coordinates_jointGroups`, `ArithmeticFront.phaseLoss_jointGroups`: the joint
  draw has $m + E - 1$ elements and loss $m + [E > 1]$, as Rust's `FqJoint` row.
* `ArithmeticFront.two_le_equations`, `ArithmeticFront.bigint_le_defectBits`: an occupied
  Xbigint class forces $E \ge 2$ and $D \ge 512$.
* `ArithmeticFront.events_of_unoccupied`: with no Xbigint class occupied, the front is the
  M front of the same inputs.
-/

namespace BinaryJoltQed.Piop.Ledger.Full

open BinaryJoltQed.Piop.Ledger.Epoch1 (FrontShape coordinates)
open BinaryJoltQed.Piop.Integer (BitzVersion FrontClasses)

namespace ArithmeticFront

variable (arithmetic : ArithmeticFront)

/-- Every front has at least one equation slot. -/
theorem one_le_equations : 1 ≤ arithmetic.equations :=
  le_max_left _ _

/-- **The joint draw has $m + E - 1$ elements**, the version's `jointDrawCount`.
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::arithmetic_rows` -/
theorem coordinates_jointGroups :
    coordinates arithmetic.jointGroups =
      BitzVersion.xbigint.jointDrawCount arithmetic.classes arithmetic.front.plan.logSlots := by
  simp only [jointGroups, group, coordinates, BitzVersion.jointDrawCount, equations]
  split_ifs <;> simp_all [GroupKind.len]

/-- **The joint draw's loss is $m + [E > 1]$**, the version's `jointDrawDegree`, whenever the
draw is not empty. An empty draw is left out of the schedule.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::outer_draw_loss` -/
theorem phaseLoss_jointGroups (nonempty : 0 < coordinates arithmetic.jointGroups) :
    phaseLoss arithmetic.jointGroups =
      BitzVersion.xbigint.jointDrawDegree arithmetic.classes arithmetic.front.plan.logSlots := by
  have one := arithmetic.one_le_equations
  have slots : BitzVersion.xbigint.frontEquations arithmetic.classes = arithmetic.equations := rfl
  simp only [jointGroups, group, coordinates] at nonempty ⊢
  simp only [BitzVersion.jointDrawDegree, BitzVersion.drawsEta, slots]
  split_ifs at nonempty ⊢ <;>
    simp_all [phaseLoss, GroupKind.loss, GroupKind.len, relationBit]
  omega

/-- **An occupied Xbigint class needs two equation slots**: its main equation and its guard. -/
theorem two_le_equations (occupied : arithmetic.mulmod || arithmetic.invmod) :
    2 ≤ arithmetic.equations := by
  have : BitzVersion.xbigint.coversBigint arithmetic.classes = true := by
    simpa [BitzVersion.coversBigint, BitzVersion.includesXbigint, classes] using occupied
  simp only [equations, BitzVersion.frontEquations, this, ite_true, Integer.bigintEquationCount]
  exact le_max_of_le_right (le_max_right _ _)

/-- **An occupied Xbigint class raises the defect bound to at least 512 bits.** -/
theorem bigint_le_defectBits (occupied : arithmetic.mulmod || arithmetic.invmod) :
    512 ≤ arithmetic.defectBits := by
  simp only [Bool.or_eq_true] at occupied
  rcases occupied with occupied | occupied <;>
    simp [defectBits, BitzVersion.frontDefectBits, BitzVersion.includesXbigint, classes,
      Integer.bigintDefectBits, occupied, le_max_iff]

variable {arithmetic}

/-- With no Xbigint class occupied, $E$ is the M layout's equation count. -/
theorem equations_of_unoccupied (mulmod : arithmetic.mulmod = false)
    (invmod : arithmetic.invmod = false) : arithmetic.equations = arithmetic.front.equations := by
  simp [equations, BitzVersion.frontEquations, BitzVersion.coversBigint,
    BitzVersion.includesXbigint, classes, mulmod, invmod, FrontShape.equations,
    Integer.Records.MLayout.equationCount]

/-- With no Xbigint class occupied, $D$ is the M layout's defect bound. -/
theorem defectBits_of_unoccupied (mulmod : arithmetic.mulmod = false)
    (invmod : arithmetic.invmod = false) : arithmetic.defectBits = arithmetic.front.layout.logBound := by
  simp [defectBits, BitzVersion.frontDefectBits, BitzVersion.includesXbigint, classes, mulmod,
    invmod]

/-- With no Xbigint class occupied, the prime phase is the M front's. -/
theorem primeEvents_of_unoccupied (mulmod : arithmetic.mulmod = false)
    (invmod : arithmetic.invmod = false) :
    arithmetic.primeEvents = arithmetic.front.primeEvents := by
  simp only [primeEvents, FrontShape.primeEvents, defectBits_of_unoccupied mulmod invmod]
  rfl

/-- With no Xbigint class occupied, the integer argument is the M front's. -/
theorem arithmeticEvents_of_unoccupied (mulmod : arithmetic.mulmod = false)
    (invmod : arithmetic.invmod = false) :
    arithmetic.arithmeticEvents = arithmetic.front.arithmeticEvents := by
  have lambda : BitzVersion.xbigint.lambdaCount arithmetic.classes = 3 * arithmetic.equations :=
    rfl
  simp only [arithmeticEvents, FrontShape.arithmeticEvents, jointGroups, lambda,
    equations_of_unoccupied mulmod invmod]

/-- **With no Xbigint class occupied, the front is the M front** of the same inputs. -/
theorem events_of_unoccupied (mulmod : arithmetic.mulmod = false)
    (invmod : arithmetic.invmod = false) : arithmetic.events = arithmetic.front.events := by
  simp only [events, openingEvents, FrontShape.events, primeEvents_of_unoccupied mulmod invmod,
    arithmeticEvents_of_unoccupied mulmod invmod]

end ArithmeticFront

end BinaryJoltQed.Piop.Ledger.Full
