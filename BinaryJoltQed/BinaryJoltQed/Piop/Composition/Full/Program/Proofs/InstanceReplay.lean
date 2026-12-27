import BinaryJoltQed.Piop.Composition.Full.Program.DecodedReplay

/-!
# The base family's replay premise at an admitted instance

`familyReplayedOnAccept_of_identities` takes the key's names and extent, and the shape's
admission. An admitted instance gives all three. This module restates the base family's replay
premise at an instance (`familyReplayedOnAccept_of_instance`).

The layout facts of the replay come from the placed header that acceptance supplies
(`HeaderAtFrame`). No premise here is the projection's placement check `s.core.Placed`, which
can fail for an admitted shape.

## Main statements

* `familyReplayedOnAccept_of_instance`: the base family's replay premise at an instance.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Full (fullSet BaseConfiguration InstructionSet)
open BinaryJoltQed.Full.InstructionSet (CodeAt)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata Shape CommittedSource AdviceBytes
  memoryOf Instance CommittedOracle)

variable {s : Shape}

/-- **The base family's replay premise at an admitted instance.** This is
`familyReplayedOnAccept_of_identities` at the instance's frame. The key's names and extent come
from `Instance.keyMatches`, and the shape's admission from `Instance.admitted`.

Why each premise is there:
* `committed`: the instance's program is the committed table of `key`.
* `base`, `scope`, `codeBytes`, `onAccept`: as in `familyReplayedOnAccept_of_identities`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem familyReplayedOnAccept_of_instance {I : InstructionSet} {oracle : CommittedOracle I}
    (inst : Instance I oracle s) (base : BaseConfiguration s.configuration)
    (scope : s.configuration.InScope = true)
    {bytes : AdviceBytes s.adviceRegion} {run : RunView s} {key : ValidMetadata s.configuration}
    (committed : s.index = .committed key)
    {table : CommittedTable (StaticShape.ofKey key)} {Accepts : Prop}
    (codeBytes : ∀ source : CommittedSource (fullSet s.configuration),
      EncodesSource key table source → ∀ pc i, source.code pc = some i →
        CodeAt (inst.frame.ramImage (memoryOf s.adviceRegion source.imageWord bytes)) pc i)
    (onAccept : IdentitiesOnAccept inst.frame bytes run key (inst.keyMatches key committed).1
      table Accepts) :
    FamilyReplayedOnAccept ⟨.base, rfl⟩ inst.frame run key table Accepts :=
  familyReplayedOnAccept_of_identities base scope inst.admitted (inst.keyMatches key committed).1
    (inst.keyMatches key committed).2 codeBytes onAccept

end BinaryJoltQed.Piop.Composition.Full.Program
