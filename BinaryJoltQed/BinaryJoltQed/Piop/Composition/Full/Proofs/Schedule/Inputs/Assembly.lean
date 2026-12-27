import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Assembly
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Derived

/-!
# The stage table's facts at the ledger's inputs from the shape

The stage table reads two facts that the ledger also computes: shared ticks and the auxiliary
commitment. `sharedTicks_agrees` and `auxiliary_agrees` prove that both agree, given the premise
`FrontMatches`. This file restates them at `Shape.ledgerInputs`.

The premise `FrontMatches` reads only the Xbigint front, which is `Shape.arithmeticInput`. It
reduces to two facts about that front, and it holds without Xbigint. `Arithmetic.lean` and
`MFormSchedule.lean` prove it under Xbigint from the plan's checks
(`Shape.frontMatches_arithmeticInput_of_planShaped`).

## Main results

* `Shape.frontMatches_ledgerInputs_iff`: the premise as two facts about the front.
* `Shape.ledgerInputs_sharedTicks`, `Shape.ledgerInputs_auxiliary`: the restated agreements.
* `Shape.ledgerInputs_sharedTicks_of_xbigint_eq_false`,
  `Shape.ledgerInputs_auxiliary_of_xbigint_eq_false`: the agreements without Xbigint.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Epoch1 (FrontShape)

variable (s : Shape) (parts : LedgerInputParts)

/-- **The front premise at the ledger's inputs is a premise on `Shape.arithmeticInput`.** Under
Xbigint the front has the joint plan's forest layers, and an auxiliary commitment exactly when
the joint plan has several levels. -/
theorem Shape.frontMatches_ledgerInputs_iff :
    FrontMatches s (s.ledgerInputs parts) ↔
      (s.configuration.xbigint = true →
        Piop.Ledger.Full.forestLayers s.arithmeticInput = (s.plan.map (·.forestLayers)).getD 0) ∧
      (s.configuration.xbigint = true →
        s.arithmeticInput.auxiliary = (s.plan.map (·.multilevel)).getD false) :=
  ⟨fun front => ⟨front.layers, front.auxiliary⟩, fun front => ⟨front.1, front.2⟩⟩

/-- **The ledger's shared ticks are the fact `sharedTicks`** at the ledger's inputs, when the
front matches the shape. -/
theorem Shape.ledgerInputs_sharedTicks (front : FrontMatches s (s.ledgerInputs parts)) :
    (s.ledgerShape (s.ledgerInputs parts)).sharedTicks = s.derivedFacts.sharedTicks :=
  sharedTicks_agrees s _ front

/-- **The ledger's auxiliary commitment is the fact `auxiliary`** at the ledger's inputs, when
the front matches the shape. -/
theorem Shape.ledgerInputs_auxiliary (front : FrontMatches s (s.ledgerInputs parts)) :
    (((s.ledgerShape (s.ledgerInputs parts)).front.map FrontShape.auxiliary).getD false) =
      s.derivedFacts.auxiliary :=
  auxiliary_agrees s _ front

/-- **Without Xbigint the ledger's shared ticks are the fact `sharedTicks`**, for every value of
the parameters. -/
theorem Shape.ledgerInputs_sharedTicks_of_xbigint_eq_false
    (off : s.configuration.xbigint = false) :
    (s.ledgerShape (s.ledgerInputs parts)).sharedTicks = s.derivedFacts.sharedTicks :=
  s.ledgerInputs_sharedTicks parts (frontMatches_of_xbigint_eq_false s _ off)

/-- **Without Xbigint the ledger's auxiliary commitment is the fact `auxiliary`**, for every
value of the parameters. -/
theorem Shape.ledgerInputs_auxiliary_of_xbigint_eq_false (off : s.configuration.xbigint = false) :
    (((s.ledgerShape (s.ledgerInputs parts)).front.map FrontShape.auxiliary).getD false) =
      s.derivedFacts.auxiliary :=
  s.ledgerInputs_auxiliary parts (frontMatches_of_xbigint_eq_false s _ off)

end BinaryJoltQed.Spec.Full.Epoch1
