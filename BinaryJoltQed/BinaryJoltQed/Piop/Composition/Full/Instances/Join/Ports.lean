import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Reads

/-!
# True ported exit claims are the honest port fields, from two facts

`PrefixHandoff.PortedExitHonest` says that true claims of the ported exit make the batch
output's port fields honest: $\alpha$ times the routed sums of the handoff's gathers at
$r_{\mathrm{bit}}$, memory target first. It is two facts about different components:

* `PortsSent`: the claims sent before the join (`sent`) are the batch output's port fields, in
  absorb order. The handoff's `toPre` and the link's `sent` are parameters, so this is not a
  consequence of their types: with `toPre` constant, two outputs that differ only in their port
  fields store the same claims, and at most one of them is honest.
* `GathersRoutePorts`: the gathers' products on the memory route sum to the readers' old words
  under the port inventory's weights, and those on each increment route to that provider's
  increment part. This relates the inventory (`PortInventory`) to the routed gathers.

With both, `portedExitHonest_of` proves `PortedExitHonest` field by field.

## Main definitions

* `portedFields`: the port fields that ported claims give, memory claim first.
* `Schedule.SlotHandoff.PrefixHandoff.PortsSent`
* `Schedule.SlotHandoff.PrefixHandoff.GathersRoutePorts`

## Main results

* `Schedule.SlotHandoff.PrefixHandoff.portedExitHonest_of`: the two facts give
  `PortedExitHonest`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Verifier.Transcript (F128)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (PortedClaims)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (KeccakShape)
open VirtualOperands (routedSum honestExit)
open Router.Slots.Virtual (gatherParts honestPortFields)

/-- **The port fields that ported claims give**, in absorb order: the memory claim, then the
increment claims in provider order.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit` -/
def portedFields {n : ℕ} (claims : PortedClaims n) : List F128 :=
  claims.memory :: List.ofFn claims.increments

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type} {d : Schedule.CycleJoinStage I (committedBundle s) σ}
  (p : Schedule.SlotHandoff.PrefixHandoff d)
  (sent : d.link.Pre → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported : d.host.Joined → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
    reported ((d.link.after u out).eval data tr).2.1 = sent u)

/-- **The claims sent before the join are the batch output's port fields.** When the exit has
the memory field, the claims that the step before the join stores for every batch output are
its port fields in absorb order: the memory claim, then the increment claims. Unproved here:
the step before the join is abstract (`d.link.pre`), and so is the handoff's `toPre`.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit` (the memory
target and the deltas in provider order) -/
def Schedule.SlotHandoff.PrefixHandoff.PortsSent : Prop :=
  p.exit.memory = true → ∀ y sigma lambdas out,
    List.ofFn out.port = portedFields (sent (p.toPre y sigma lambdas out))

/-- **The gathers' port routes are the port inventory's weights.** When the exit has the memory
field, at every batch output: the gathers' products on the memory route, at the output's
$\alpha$ and $r_{\mathrm{bit}}$, sum to the old words that the inventory's virtual readers read
under the router prefix of the stored claims; and the products on the increment route of each
provider sum to that provider's increment part. Unproved here: the handoff's gathers other than
the binary product's are parameters (M's, Xbigint's, Keccak's and the crossings'), so their RAM
products are not known to be the inventory's old-word and increment weights.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortView::includes`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortWeights::evaluate_pushed` -/
def Schedule.SlotHandoff.PrefixHandoff.GathersRoutePorts : Prop :=
  p.exit.memory = true → ∀ y sigma lambdas out data,
    let claims := sent (p.toPre y sigma lambdas out)
    let parts := gatherParts d.view.logT (p.gathersOf y sigma lambdas) out.alpha out.prefixPoint
      data
    routedSum parts .memory = BinaryJoltQed.Piop.Memory.Read.Epoch1.virtualTarget
        ((committedInventory admitted hlogs mirrors config sameT).ram data) claims.router.point
        (List.ofFn fun reader =>
          (committedInventory admitted hlogs mirrors config sameT).reads claims.router reader
            data) ∧
      (List.range p.exit.increments).map (fun k => routedSum parts (.increment k)) =
        List.ofFn fun slot =>
          ((committedInventory admitted hlogs mirrors config sameT).provider claims.router slot
            data).incrementPart claims.router.point

/-- **True ported exit claims are the honest port fields**, from the two facts. True claims
are the readers' old words and the providers' increment parts (`PortInventory.MemoryHolds`,
`PortInventory.IncrementsHold`). By `GathersRoutePorts` these are the routed sums of the honest
port exit, and by `PortsSent` the claims are the output's port fields. Without the memory field
the exit has no field. -/
theorem Schedule.SlotHandoff.PrefixHandoff.portedExitHonest_of
    (ports : p.PortsSent admitted hlogs mirrors config sameT sent)
    (routes : p.GathersRoutePorts admitted hlogs mirrors config sameT sent) :
    p.PortedExitHonest admitted hlogs mirrors config sameT sent reported reported_after := by
  intro u data held y sigma lambdas out stored
  subst stored
  obtain ⟨memory, increments⟩ := held
  funext field
  cases hm : p.exit.memory with
  | false =>
    have empty : p.exit.fieldCount = 0 := by simp [VirtualOperands.ExitShape.fieldCount, hm]
    exact (Fin.cast empty field).elim0
  | true =>
    obtain ⟨routedMemory, routedIncrements⟩ := routes hm y sigma lambdas out data
    have fields : (honestExit p.exit (gatherParts d.view.logT (p.gathersOf y sigma lambdas)
        out.alpha out.prefixPoint data)).fields =
        portedFields (sent (p.toPre y sigma lambdas out)) := by
      simp only [honestExit, hm, ↓reduceIte, VirtualOperands.PortExit.fields, Option.toList_some,
        List.singleton_append, portedFields]
      rw [routedMemory, routedIncrements, memory]
      exact congrArg _ (congrArg List.ofFn (funext fun slot => (increments slot).symm))
    show out.port field = (honestExit p.exit _).fields.getD field 0
    rw [fields, ← ports hm y sigma lambdas out, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
