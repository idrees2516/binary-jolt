import BinaryJoltQed.Piop.Composition.Defs.Epoch1.CommonSchedule

/-!
# Transport laws for the public wire with an integer reservation

`Defs/Epoch1/CommonSchedule.lean` defines the reserved wire and the transport of
transcripts and scripts. This module proves that the transports are inverse to each other
and that an aligned script evaluates as the original script on the pulled transcript.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CommonSchedule

open Interactive Interaction PFunctor Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open PackedInput (Input)
open CrossingRegistration
open CrossingRegistration.IntegerHost

variable {s : Shape} {i : Instance s}

variable (on : s.placement.integer ≠ none)

private theorem pull_cancel {p q : OracleProtocolSpec} (h : p = q) (tr : OracleTranscript p) :
    GroupedSlots.pull h.symm (GroupedSlots.pull h tr) = tr := by
  cases h
  rfl

/-- Pushing a pulled public transcript gives it back. -/
theorem push_pull (k : Input i) (tr : OracleTranscript (reservedSpec s on)) :
    push on k (pull on k tr) = tr :=
  pull_cancel (spec_eq on k) tr

/-- Pulling a pushed local transcript gives it back. -/
theorem pull_push (k : Input i) (tr : OracleTranscript (SparseReport.moves k.host).spec) :
    pull on k (push on k tr) = tr :=
  pull_cancel (spec_eq on k).symm tr

variable {B D : OracleBundle} {Y : Type}

/-- The same local script receives the pulled transcript and the original datum. -/
theorem align_eval (k : Input i) (script : Script B D Y (SparseReport.moves k.host).spec)
    (d : B.Data) (tr : OracleTranscript (reservedSpec s on)) :
    (align on k script).eval d tr = script.eval d (pull on k tr) :=
  GroupedSlots.align_eval (spec_eq on k) script d tr

end BinaryJoltQed.Piop.Composition.Epoch1.CommonSchedule
