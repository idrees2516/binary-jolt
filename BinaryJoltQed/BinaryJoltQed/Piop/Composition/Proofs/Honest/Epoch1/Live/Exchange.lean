import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Live.Machine

/-!
# The honest crossing exchange with active records

After the sheet message, the verifier samples one load point and one store point when
those families are reserved. The honest prover answers each with the message decoded
from the committed sheets. This module shows that every supported play of the outer
sumcheck, the exchange and the slot batch reaches a ready slot return. The replies
pass the slot checks, and the slot return gives the cycle batch its input.

The fixed crossing route enters only the prover's registration. It must agree with the
committed cycles on the active ranks, which is the premise `UnreservedVerifier.Live`.

## Main results

* `supported`: every supported local play passes the slot prefix.
* `run_prefix`: the same on the public wire, with the first message equal to the sheets.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.LiveExchange

open Interactive Interaction OracleComp PFunctor Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed)
open CrossingRegistration
open UnreservedVerifier (Route Live)
open private PublicTransfer.attachment from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.DecisionTransfer

variable {s : Shape} (off : s.placement.integer = none) (i : Instance s) (route : Route)
    (d : (Bundle s).Data)

/-- **Honest crossing exchange.** On committed sheets, every supported play of the
local script reaches the slot return with honest replies and a ready cycle input.
This holds with active load and store records.

In Lean, `RunSlots.run off i route` is the outer sumcheck, the exchange and the slot
continuation at the fixed crossing route `route`. `SlotPrefix.ThroughSlots` records the
selected replies, the slot verdict, the cycle input and the remaining tail of the play.

The premise `committed` says that the sheets encode an honest execution. The premise
`live` says that `route` names the committed cycle of every active crossing record. Without
it the registered weights land on other cycles, and the slot sumcheck can reject.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem supported (committed : Committed i d) (live : Live i d.2 route) :
    ∀ obs ∈ support ((RunSlots.run off i route).jointRunAux () d true),
      SlotPrefix.ThroughSlots off i route d obs.1 obs.2 :=
  SlotPrefix.supported off i route d committed (LiveMachine.lanes off i d committed) live
    (LiveMachine.keyFacts off i d committed)

/-- **Honest crossing exchange on the public wire.** Every supported play of the
unreserved verifier sends the committed sheets first. Its local part then passes the
slot prefix as in `supported`.

In Lean, `UnreservedVerifier.run off route` attaches the sheet message to the local
script. `WireShape.pull` reads the local transcript back from the public wire.

The premises `committed` and `live` are those of `supported`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem run_prefix (committed : Committed i d) (live : Live i d.2 route) :
    ∀ obs ∈ support ((UnreservedVerifier.run off route i).jointRunAux d.2 d.1 true),
      obs.1.1 = d.2 ∧
      SlotPrefix.ThroughSlots off i route d (WireShape.pull i obs.1.2) obs.2 := by
  intro obs h
  obtain ⟨mid, hm, last, hl, eq⟩ :=
    (Choreo.mem_support_jointRunAux_bindPath_iff (p₂ := fun _ => WireShape.spec s)
      (Choreo.attachWitness (In := .empty) (SheetExtraction.sheetInterface s) i)
      (fun _ => UnreservedVerifier.remaining off route) d.2 d.1 true obs).mp h
  obtain ⟨sent, claim, ok⟩ := PublicTransfer.attachment i d.1 d.2 mid hm
  have unit : mid.2.1.2 = () := Subsingleton.elim _ _
  rw [ok, Option.isSome_some, claim, unit] at hl
  have localRun := (UnreservedVerifier.remaining_support off route i d true last).mp hl
  rw [eq]
  exact ⟨sent, supported off i route d committed live _ localRun⟩

end BinaryJoltQed.Piop.Composition.Epoch1.LiveExchange
