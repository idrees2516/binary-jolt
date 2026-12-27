import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.OpenBatch
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinSteps

/-!
# The step at `router.slots` without a closing gather, with the epoch-1 prefix

Without a closing gather the step at `router.slots` is the whole slot batch, which draws its own
lane pair and mix (`JoinSlots.SlotsSound.open`). When that step is the epoch-1 batch of a
`SlotHandoff.PrefixHandoff` (`PrefixHandoff.OpenShape`), its soundness for the ported exit
(`BinaryHost.CycleJoin.PreSound`) follows from the handoff's split soundness, with the lane pair
and the mix charged one loss each (`PrefixHandoff.checked_open`). The premises left are two facts
about the join (`PrefixHandoff.GathersCarry`, `PrefixHandoff.JoinInputReadsBatch`). Without a
closing gather no product and no crossing registers
(`Ledger.Epoch1.ReplayShape.gathered`), so no gather is drawn after a product's coefficients and
the gathers are those at the outer output and the gather draw.

The outer facts of the start condition are the native slot claims: the batch's lane pair tests
those claims and nothing else, so no other outer fact can be certified by this step.

## Main results

* `Schedule.SlotHandoff.PrefixHandoff.preSound_open`: the step before the join is sound for the
  ported exit at the rows of `router.slots`.
* `Schedule.JoinSlots.slotsSound_prefixHandoff_open`: `SlotsSound` without a closing gather.
* `Schedule.HostBatches.withJoinSteps_openBlock_checkedAt_prefix`: the registration stages and
  the step at `router.slots` are certified as one block at the slot section's rows.
* `Schedule.SlotHandoff.PrefixHandoff.gathersCarry_of_split`: the gathers' registered sum gives
  the join's gathered part once the binary gathers sit between the other providers' gathers
  (`PrefixHandoff.GathersSplit`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (PortedClaims DigitPointer)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (FullShape KeccakShape)
open Router.Slots.Virtual (RoutedGather)
open Schedule (Step HostBatches JoinSlots)

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type} {d : Schedule.CycleJoinStage I (committedBundle s) σ}
  {p : Schedule.SlotHandoff.PrefixHandoff d}
  (sent : d.link.Pre → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported : d.host.Joined → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
    reported ((d.link.after u out).eval data tr).2.1 = sent u)
  (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)

/-- **Without a closing gather the epoch-1 slot batch is sound for the ported exit** at the rows
of `router.slots`, with the native slot claims as the outer facts.

Why each premise is there:
* `noClosing`, `shape`: the step before the join is the whole epoch-1 batch.
* `carry`: the gathers' registered sum gives the join's gathered part.
* `reads`: a true join input and true port exit claims give a true batch output.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem Schedule.SlotHandoff.PrefixHandoff.preSound_open (full : FullShape)
    (noClosing : full.base.gathered = false) (shape : p.OpenShape)
    (carry : p.GathersCarry digits data)
    (reads : p.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after) :
    d.link.PreSound
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after) digits data (fun y => p.handoff.NativeClaimsHold data y)
      (ledgerError (FullShape.routerSlotsRows full) d.preSpec) :=
  fun y sigma lambdas => p.checked_open full noClosing shape carry
    (fun u data' held => reads u data' held) y sigma lambdas

/-- **`SlotsSound` at the epoch-1 handoff, without a closing gather.** The step at
`router.slots` is the epoch-1 slot batch, certified from `JoinStart` with the native slot claims
as the outer facts.

Why each premise is there:
* `gather`: the batch reads a gather. Without one Rust runs the native rounds, not the prefix
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::mode`), and the wire is not
  that of the batch with gathers.
* the others: those of `preSound_open`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem Schedule.JoinSlots.slotsSound_prefixHandoff_open (full : FullShape)
    (noClosing : full.base.gathered = false) (shape : p.OpenShape)
    (gather : RoutedGather (committedBundle s)) (i : I)
    (carry : p.GathersCarry digits data)
    (reads : p.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after) :
    Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent reported
      reported_after digits data (fun y => p.handoff.NativeClaimsHold data y) i none
      fun v => JoinStart d.host digits data (fun y => p.handoff.NativeClaimsHold data y)
        (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) :=
  .open (shape.slotBatch gather) noClosing
    (p.preSound_open admitted hlogs mirrors config sameT sent reported reported_after digits data
      full noClosing shape carry reads)

/-- **Without a closing gather, the registration stages and the step at `router.slots` of the
epoch-1 handoff are certified as one block at the slot section's rows**, from the registrations'
start condition to a true join input and true port exit claims. The registrations must end in
`JoinStart` with the native slot claims as the outer facts; the step at `router.slots` is
certified from there (`slotsSound_prefixHandoff_open`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations, and line 251, the slot batch) -/
theorem Schedule.HostBatches.withJoinSteps_openBlock_checkedAt_prefix (full : FullShape)
    (hb : HostBatches I (committedBundle s) σ) (r : JoinSlots d)
    (ext : Schedule.Extensions I (committedBundle s) σ) (i : I)
    (noClosing : full.base.gathered = false) (shape : p.OpenShape)
    (gather : RoutedGather (committedBundle s))
    (carry : p.GathersCarry digits data)
    (reads : p.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after) {regStart : σ → Prop}
    (regChecked : ((stageStep (hb.withJoinSteps d r none) ext.withJoinSteps
          .mRegistration).andThen
        ((stageStep (hb.withJoinSteps d r none) ext.withJoinSteps .productRegistration).andThen
          (stageStep (hb.withJoinSteps d r none) ext.withJoinSteps .crossingValues))).CheckedAt
      (FullShape.slotRegistrationRows full) i data regStart
      fun v => JoinStart d.host digits data (fun y => p.handoff.NativeClaimsHold data y)
        (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)) :
    (((stageStep (hb.withJoinSteps d r none) ext.withJoinSteps .mRegistration).andThen
        ((stageStep (hb.withJoinSteps d r none) ext.withJoinSteps .productRegistration).andThen
          (stageStep (hb.withJoinSteps d r none) ext.withJoinSteps .crossingValues))).andThen
      (stageStep (hb.withJoinSteps d r none) ext.withJoinSteps .routerSlots)).CheckedAt
      full.slotEvents i data regStart
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) := by
  rw [FullShape.slotEvents_eq, HostBatches.stageStep_withJoinSteps_routerSlots]
  exact regChecked.andThen (r.slotStep_checkedAt admitted hlogs mirrors config sameT full sent
    reported reported_after digits data i
    (Schedule.JoinSlots.slotsSound_prefixHandoff_open admitted hlogs mirrors config sameT sent
      reported reported_after digits data full noClosing shape gather i carry reads))

/-- **The handoff's gathers are the binary gathers between the other providers' gathers.** When
the digits encode the view's pointers, with cycle zero at every dead record, the gathers that
the slot batch reads at the outer output `y` and the gather draw $(\sigma, \lambda)$ are some
gathers `before`, then the binary product's gathers at the view's pointers, then some gathers
`after`, and the residuals of `before` and `after` add up to the prior term. Rust appends M's
coverage gathers and the binary products' gathers, then Xbigint's, Keccak's and the crossings'
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`), so the
binary gathers need not come last. `Schedule.SlotHandoff.PrefixHandoff.registered` builds a
handoff at which this holds.
`bitz/bridge/coverage/gf.rs::RegisteredProduct::register` (the binary gathers),
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` (the sum over every registered
gather) -/
def Schedule.SlotHandoff.PrefixHandoff.GathersSplit (p : Schedule.SlotHandoff.PrefixHandoff d) :
    Prop :=
  ∀ y sigma lambdas, digits.Encodes data d.view.logRecords (d.view.pointer data) ∧
      (∀ record, d.view.live ≤ record → d.view.pointer data record = 0) →
    ∃ before after : List (RoutedGather (committedBundle s)),
      p.gathersOf y sigma lambdas = before ++ d.view.binaryGathers (d.host.endpoint y) sigma
        (BinaryJoltQed.Piop.Binary.BinaryView.gatheredValues (d.host.values y)) lambdas
        (d.view.pointer data) ++ after ∧
      ((before ++ after).map fun g => g.residual d.view.logT data).sum = d.host.prior y sigma data

/-- **The gathers' registered sum gives the join's gathered part, once the gathers split.** The
registered sum holds exactly when the gathers' residuals add up to zero
(`Router.Slots.Virtual.registeredSum_iff`). Split as `GathersSplit` says, that sum is the prior
term plus the binary gather residual. -/
theorem Schedule.SlotHandoff.PrefixHandoff.gathersCarry_of_split
    (split : p.GathersSplit digits data) : p.GathersCarry digits data := by
  intro y sigma lambdas held encoded
  obtain ⟨before, after, gathers_eq, prior_eq⟩ := split y sigma lambdas encoded
  have zero := (Router.Slots.Virtual.registeredSum_iff d.view.logT _ data).1 held
  rw [gathers_eq, List.map_append, List.map_append, List.sum_append, List.sum_append] at zero
  rw [List.map_append, List.sum_append] at prior_eq
  rw [← prior_eq]
  exact (add_right_comm _ _ _).trans zero

end BinaryJoltQed.Piop.Composition.Full
