import BinaryJoltQed.Piop.Composition.Defs.Epoch1.WireShape
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RunSlots

/-!
# The public epoch-1 verifier without an integer reservation

The first message fixes the entire sheet oracle. Only the dimensions of the remaining
wire come from the shape representative. The actual instance supplies the reader, and the
pointer function is fixed before the first message.

The reader of one instance is built from proof modules. Those modules define its batches
together with their evaluation lemmas. This module therefore imports them.

## Main definitions

* `Route` is a pointer function for the crossing families, fixed before the first message.
* `spec` is the protocol shape: the sheet message, then the public wire.
* `remaining` and `run` are the verifier after the sheet message and the whole verifier.
* `defaultRun` is the whole verifier at the zero route.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.UnreservedVerifier

open Interactive Interaction PFunctor Hosted Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle reader)
open Choreo (VerifierCheck)
open CrossingRegistration
open Router.Slots.Virtual (configuredProtocolSpec)

variable {s : Shape}

/-- A pointer function for the crossing families: a number for each family and record index.
The verifier fixes it before the first message. `zeroRoute` is the public choice. -/
abbrev Route := Straddle.Family → ℕ → ℕ

/-- A fixed choice of pointers. Agreement with the cycles of the records is a separate property. -/
def zeroRoute : Route := fun _ _ => 0

/-- The protocol shape: the sheet message, then the public wire without a reservation. -/
abbrev spec (s : Shape) := SheetExtraction.withSheetsSpec s (WireShape.spec s)

variable (off : s.placement.integer = none) (route : Route)

/-- Transport the whole script, including the stop on a bad registration. -/
def remaining : SheetExtraction.Remaining s (WireShape.spec s) :=
  WireShape.remaining (s := s) fun i => RunSlots.run off i route

/-- Commit before the empty-front check and the outer challenge.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def run : Choreo.OracleScript (Instance s) .empty Unit .empty (spec s) s.Sheets Unit :=
  SheetExtraction.withSheets (remaining off route)

/-- The verifier after the sheet message at the zero route. -/
def defaultRemaining : SheetExtraction.Remaining s (WireShape.spec s) :=
  remaining off zeroRoute

/-- The verifier at the zero route. -/
def defaultRun : Choreo.OracleScript (Instance s) .empty Unit .empty (spec s) s.Sheets Unit :=
  run off zeroRoute

end BinaryJoltQed.Piop.Composition.Epoch1.UnreservedVerifier
