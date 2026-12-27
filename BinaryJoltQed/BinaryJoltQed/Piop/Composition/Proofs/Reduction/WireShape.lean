import BinaryJoltQed.Piop.Composition.Defs.Epoch1.WireShape

/-!
# Transport laws for the public wire without an integer reservation

`Defs/Epoch1/WireShape.lean` defines the public wire and the transport of transcripts
and scripts. This module proves that the transports are inverse to each other and that
an aligned script evaluates as the original script on the pulled transcript.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.WireShape

open Interactive Interaction
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle)
open CrossingRegistration

variable {s : Shape}

/-- An uninhabited shape has the empty wire. -/
theorem spec_empty (h : ¬ Nonempty (Instance s)) : spec s = OracleProtocolSpec.done := by
  rw [spec, dite_eq_right h]

private theorem pull_cancel {p q : OracleProtocolSpec} (h : p = q) (tr : OracleTranscript p) :
    GroupedSlots.pull h.symm (GroupedSlots.pull h tr) = tr := by
  cases h
  rfl

/-- Pushing a pulled public transcript gives it back. -/
theorem push_pull (i : Instance s) (tr : OracleTranscript (spec s)) :
    push i (pull i tr) = tr :=
  pull_cancel (spec_eq i) tr

/-- Pulling a pushed local transcript gives it back. -/
theorem pull_push (i : Instance s) (tr : OracleTranscript (localWire i)) :
    pull i (push i tr) = tr :=
  pull_cancel (spec_eq i).symm tr

variable {B D : OracleBundle} {Y : Type}

/-- The complete ordered checks, return and output datum agree on every play. -/
theorem align_eval (i : Instance s) (script : Script B D Y (localWire i))
    (d : B.Data) (tr : OracleTranscript (spec s)) :
    (align i script).eval d tr = script.eval d (pull i tr) :=
  GroupedSlots.align_eval (spec_eq i) script d tr

/-- The remaining verifier evaluates the script of the actual instance on the pulled
transcript. -/
theorem remaining_eval (scripts : ∀ i : Instance s, Script (Bundle s) .empty Unit (localWire i))
    (i : Instance s) (d : (Bundle s).Data) (tr : OracleTranscript (spec s)) :
    (remaining scripts i).eval d tr = (scripts i).eval d (pull i tr) :=
  align_eval i (scripts i) d tr

end BinaryJoltQed.Piop.Composition.Epoch1.WireShape
