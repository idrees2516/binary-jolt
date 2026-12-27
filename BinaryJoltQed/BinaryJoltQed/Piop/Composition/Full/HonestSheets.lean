import BinaryJoltQed.Piop.Composition.Full.PlainVerifier
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Honest

/-!
# The full honest input at today's shapes gives today's honest input

Completeness of the full protocol starts from `HonestRun`. Completeness of the epoch-1 protocol
starts from `HonestProverInput`: a halting Sail run, the ladder header, the trace exponent of the
sheets, and an honest encoding in the sheets. This file links the two at the shape
`shapeOf core placement plan`.

## What the full honest input gives, and what it does not

At a `shapeOf` shape the program is public. There `HonestRun` gives the relation's run, and the
relation is today's `HaltingSailRun` (`fullRelation_shapeOf_iff`). The rest of
`HonestProverInput` speaks about the sheets and the ladder header. The full honest input fixes
neither. So the parts' sheets must be today's honest sheets (`SheetsAreTodays`), and the ladder
header stays a premise.

## Main definitions

* `FullProtocolParts.SheetsAreTodays`: on a halting run with its ladder header, the parts' sheets
  meet the sheet conditions of `HonestProverInput`.

## Main results

* `FullProtocolParts.honestProverInput_of_honestRun`: the full honest input, the ladder header
  and today's sheets give `HonestProverInput`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape shapeOf)
open BinaryJoltQed.Full (BaseConfiguration fullSet)

namespace FullProtocolParts

variable (P : FullProtocolParts) {core : Spec.Epoch1.Shape}
  {placement : _root_.BinaryJoltQed.Full.Placement} {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- **The parts' sheets are today's honest sheets**, at the shape `shapeOf core placement plan`.
Take today's instance `i`, input oracle data, and a step count `n`. Suppose `n` gives a halting
Sail run of `i` with the ladder header of `i`. Then the parts' honest sheets on that input have
the trace exponent of the shape and encode the run as `HonestTable` asks.

This is a property of the field `sheets`. The prover package that builds the sheets proves it.
`crates/binary-jolt-prover/src/plane.rs::BinaryJoltWitness::prepare_with_ram` -/
def SheetsAreTodays (admitted : (shapeOf core placement plan).Admitted) : Prop :=
  ∀ (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (data : (programBundle (shapeOf core placement plan)).Data) (n : ℕ),
    Spec.Epoch1.HaltingSailRun i n →
    Spec.Epoch1.IndexedHonest.header i n = some i.header →
      let sheets := P.sheets (shapeOf core placement plan) (todayStatement admitted i, data)
        ((n, ()) : ℕ × Unit)
      Spec.honestTraceExponent (Spec.cycleCount sheets) =
          some (shapeOf core placement plan).core.logT ∧
        Epoch1.HonestTable i n sheets

/-- **The full honest input gives today's honest input.** Take a base configuration, today's
instance `i` and an admission. Suppose the full honest input `HonestRun` holds of `(n, ())` at the
public statement of `i`. Suppose `n` has the ladder header of `i`, and the parts' sheets are
today's (`todays`). Then the parts' sheets on that input are an `HonestProverInput` of `i`.

Why the header premise: the full honest input fixes the header of the shape, not the ladder's.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem honestProverInput_of_honestRun (baseCfg : BaseConfiguration core.configuration)
    (admitted : (shapeOf core placement plan).Admitted) (todays : P.SheetsAreTodays admitted)
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (data : (programBundle (shapeOf core placement plan)).Data) (n : ℕ)
    (honest : HonestRun (Program.committedSupplement fullTyping)
      (semanticInstance (todayStatement admitted i) data) ((n, ()) : ℕ × Unit))
    (header : Spec.Epoch1.IndexedHonest.header i n = some i.header) :
    Nonempty (Epoch1.HonestProverInput i (P.sheets (shapeOf core placement plan)
      (todayStatement admitted i, data) ((n, ()) : ℕ × Unit))) :=
  have run : Spec.Epoch1.HaltingSailRun i n :=
    (fullRelation_shapeOf_iff fullTyping baseCfg (fullTyping_baseTyped core.configuration) i
      admitted data n).mp (runsTo_of_honestProgramRun_publicProgram honest)
  ⟨⟨n, run, header, (todays i data n run header).1, (todays i data n run header).2⟩⟩

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
