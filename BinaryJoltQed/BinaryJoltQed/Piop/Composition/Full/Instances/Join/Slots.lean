import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Oracles
import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Prior
import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Reads
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.TraceRouting
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.OpenSlots

/-!
# The epoch-1 slot handoff of the full configuration with the registered gathers

With a closing gather the slot batch is read at a state (`SlotHandoff.StateBatch`), and its
gathered part is the gathers' registered sum, which the later providers' steps reach from the
join's gathered part (`CycleJoinStage.laterPeel_checkedAt`). Without one, the slot handoff is
sound once the gathers' registered sum gives the join's gathered part
(`PrefixHandoff.GathersCarry`). That holds when the handoff's
gathers are the binary product's gathers between the other registered gathers, and the binary
host's prior term is those others' residual sum (`PrefixHandoff.GathersSplit`).

This file builds such a pair. The cycle join stage is `CycleJoinStage.withRegisteredPrior`, and
the handoff (`PrefixHandoff.ofRegistered`) is the one at the routing of the epoch-1 trace of the
full configuration's cycle source (`CommittedCycleSource`, `PrefixHandoff.ofSource`), whose gathers
are the registered list in Rust's order
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`). The
binary gathers push their weights through the record table's pointer. The handoff is taken at
the committed pointers of the data it is checked on, so the split holds by construction
(`PrefixHandoff.gathersSplit_ofRegistered`), and `SlotsSound` follows without `GathersCarry`.

## Main definitions

* `Schedule.CycleJoinStage.slotGathers`: the gathers that `router.slots` reads, the binary
  gathers between the others.
* `Schedule.SlotHandoff.PrefixHandoff.ofRegistered`: the epoch-1 slot handoff of the full
  configuration with those gathers.

## Main results

* `registered_fits_of_others`: every registered gather fits once the gathers of M, Xbigint and
  Keccak do.
* `Schedule.SlotHandoff.PrefixHandoff.gathersSplit_ofRegistered`: the gathers split as
  `GathersSplit` says.
* `Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_ofRegistered`: `JoinInputReadsBatch`
  at the handoff, from a registration with its gathers and the premises of
  `joinInputReadsBatch_of_registered` (`PlacedHostJoin`, `JoinReadsJoined`, `PortedExitHonest`).
* `Schedule.JoinSlots.slotsSound_registered`, `slotsSound_registered_open`: `SlotsSound` at the
  handoff, with and without a closing gather, with those three the join premises left.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Verifier.Transcript (F128)
open Spec.Full.Epoch1 (Shape)
open VirtualOperands (ExitShape)
open BinaryJoltQed.Piop.Binary (PortedClaims DigitPointer)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (FullShape KeccakShape)
open Router.Slots.Virtual (Weights RoutedGather VirtualOutput)

/-- **The gathers that `router.slots` reads**, at the outer output `y` and the gather draw
$(\sigma, \lambda)$: the gathers `before`, then the binary product's gathers with the record
table's pointer `pointer`, then the gathers `after`. Rust appends M's coverage gathers and the
binary products' gathers, then Xbigint's prefix claims, Keccak's RAM gathers and the crossings'
trace and RAM gathers.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def Schedule.CycleJoinStage.slotGathers {I : Type} {B : OracleBundle} {σ : Type}
    (d : Schedule.CycleJoinStage I B σ)
    (before after : d.host.Outer → (Fin d.view.logRecords → F128) → List (RoutedGather B))
    (pointer : ℕ → ℕ) (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128)
    (lambdas : Fin 5 → F128) : List (RoutedGather B) :=
  before y sigma ++ d.view.binaryGathers (d.host.endpoint y) sigma
    (BinaryJoltQed.Piop.Binary.BinaryView.gatheredValues (d.host.values y)) lambdas pointer ++
    after y sigma

/-- **Every registered gather fits once the gathers of M, Xbigint and Keccak do.** The binary
products push only trace products (`Join.Registered.products_trace`), which fit every exit, and
the crossings' gathers always fit (`registered_fits_of_products`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem registered_fits_of_others {B : OracleBundle} {logT : ℕ}
    {families : Router.Cycles.Join.Families}
    (r : Router.Cycles.Join.Registered B logT families)
    (others : ∀ g ∈ (r.integer.toList ++ r.bigint.toList).flatMap
      Router.Cycles.Join.Provider.gathers ++ r.hash, g.Fits families.exitShape) :
    ∀ g ∈ r.gathers, g.Fits families.exitShape := by
  refine registered_fits_of_products r (fun g hg q hq => ?_) others
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.mp hg
  rw [r.products_trace p hp g hg q hq]
  exact True.intro

section Registered

variable {s : Shape} {joinAdmitted : Verifier.Admitted} {traceT : joinAdmitted.logT = s.logT}
  (source : CommittedCycleSource s joinAdmitted traceT)
  {I σ : Type} {d : Schedule.CycleJoinStage I (committedBundle s) σ}
  (before after : d.host.Outer → (Fin d.view.logRecords → F128) →
    List (RoutedGather (committedBundle s)))
  (logT : joinAdmitted.logT = d.view.logT) (exit : ExitShape)
  (lanesOf : I → σ → Fin 2 → F128) (mixOf : I → σ → Weights)
  (inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩)
  (toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    VirtualOutput ⟨d.view.logT⟩ exit → d.link.Pre)

/-- **The epoch-1 slot handoff of the full configuration with the registered gathers.** It is
the handoff at the routing of the full configuration's cycle source `source`
(`CommittedCycleSource.routing`, `PrefixHandoff.ofSource`), on the stage whose prior term is the
residual sum of `before` and `after` (`CycleJoinStage.withRegisteredPrior`). Its gathers are
`before`, the binary product's gathers with the record table's pointer `pointer`, then `after`
(`CycleJoinStage.slotGathers`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream` on the gather list) -/
def Schedule.SlotHandoff.PrefixHandoff.ofRegistered (pointer : ℕ → ℕ) :
    Schedule.SlotHandoff.PrefixHandoff (d.withRegisteredPrior before after) :=
  Schedule.SlotHandoff.PrefixHandoff.ofSource source.placement source.native
    (d := d.withRegisteredPrior before after) logT exit lanesOf mixOf inputOf
    (d.slotGathers before after pointer) toPre

/-- **At the committed pointers the registered gathers split.** With the record table's pointer
the committed pointer of `data`, the handoff's gathers are `before`, the binary gathers at the
view's pointers and `after`, and the prior term is the residual sum of `before` and `after`. -/
theorem Schedule.SlotHandoff.PrefixHandoff.gathersSplit_ofRegistered
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data) :
    Schedule.SlotHandoff.PrefixHandoff.GathersSplit (d := d.withRegisteredPrior before after)
      digits data (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
        lanesOf mixOf inputOf toPre (d.view.pointer data)) :=
  fun y sigma _ _ => ⟨before y sigma, after y sigma, rfl, rfl⟩

variable (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  (sent : d.link.Pre → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported : d.host.Joined → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
    reported (((d.withRegisteredPrior before after).link.after u out).eval data tr).2.1 = sent u)
  (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
  {families : Router.Cycles.Join.Families}
  (regOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    Router.Cycles.Join.Registered (committedBundle s) d.view.logT families)
  (gathers : ∀ y sigma lambdas, (regOf y sigma lambdas).gathers =
    d.slotGathers before after (d.view.pointer data) y sigma lambdas)
  (sameExit : exit = families.exitShape)
  (providers : ∀ y sigma lambdas, ∀ g ∈ ((regOf y sigma lambdas).integer.toList ++
    (regOf y sigma lambdas).bigint.toList).flatMap Router.Cycles.Join.Provider.gathers ++
      (regOf y sigma lambdas).hash, g.Fits families.exitShape)
  (placed : (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
    lanesOf mixOf inputOf toPre (d.view.pointer data)).PlacedHostJoin)
  (joined : (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
    lanesOf mixOf inputOf toPre (d.view.pointer data)).JoinReadsJoined regOf)
  (ports : (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
    lanesOf mixOf inputOf toPre (d.view.pointer data)).PortedExitHonest admitted hlogs mirrors
    config sameT sent reported reported_after)

include gathers sameExit providers placed joined ports

/-- **A true join input gives a true slot batch output at the registered handoff.** The
registration `regOf` has the handoff's gathers in Rust's order (`registered_gathers_eq`): M's,
the binary products' at the committed pointers of `data`, then Xbigint's, Keccak's and the
crossings'. Its binary products push only trace products, which fit every exit, and the
crossings' gathers always fit (`registered_fits_of_others`). Its exit shape is the handoff's,
and the gathers of M, Xbigint and Keccak fit it (`providers`):
`Join.Registered` does not fix their routes. The other premises are the three facts of
`joinInputReadsBatch_of_registered`: `placed`, `joined` and `ports`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_ofRegistered :
    (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit lanesOf mixOf
      inputOf toPre (d.view.pointer data)).JoinInputReadsBatch admitted hlogs mirrors config
      sameT sent reported reported_after :=
  Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_of_registered admitted hlogs mirrors
    config sameT (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
      lanesOf mixOf inputOf toPre (d.view.pointer data)) sent reported reported_after regOf
    gathers
    (fun y sigma lambdas g hg => by
      show g.Fits exit
      rw [sameExit]
      exact registered_fits_of_others (regOf y sigma lambdas) (providers y sigma lambdas) g
        ((congrArg (g ∈ ·) (gathers y sigma lambdas)).mpr hg))
    placed joined ports

/-- **`SlotsSound` at the registered handoff, with a closing gather.** The step at
`router.slots` is the prefix rounds on the carried lane pair and mix, read at the triple
(`PrefixHandoff.atTriple`), certified from the batch's state after them. The gathered part is
the registered sum at the triple, so no premise ties it to the join's gathered part; the join
input reads the batch at the registration `regOf` (`joinInputReadsBatch_ofRegistered`). The
premises left are `placed`, `joined` and `ports`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
theorem Schedule.JoinSlots.slotsSound_registered (full : FullShape)
    (closing : full.base.gathered = true)
    {outerOk : d.host.Outer → Prop} (i : I) :
    Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full
      (d.withRegisteredPrior before after) sent reported reported_after digits data outerOk i
      (some ((Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit lanesOf
          mixOf inputOf toPre (d.view.pointer data)).atTriple.slotRounds fun i v =>
        (d.outerOf i v, d.sigmaOf i v, d.lambdasOf i v))) fun v =>
        ((Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit lanesOf
          mixOf inputOf toPre (d.view.pointer data)).atTriple.joinSound
          (d := d.withRegisteredPrior before after) admitted hlogs mirrors config sameT sent
          reported reported_after data full closing fun u data' held =>
          ((Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit lanesOf
          mixOf inputOf toPre (d.view.pointer data)).batchOutputHolds_atTriple u data').2
          (Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_ofRegistered source before
            after logT exit lanesOf mixOf inputOf toPre admitted hlogs mirrors config sameT sent
            reported reported_after data regOf gathers sameExit providers placed joined
            ports u data' held)).afterMix
          (d.outerOf i v, d.sigmaOf i v, d.lambdasOf i v) (lanesOf i v) (mixOf i v) :=
  .closing _ _ closing _

/-- **`SlotsSound` at the registered handoff, without a closing gather.** The step at
`router.slots` is the epoch-1 slot batch, certified from `JoinStart` with the native slot claims
as the outer facts. The gathers' part is proved (`gathersSplit_ofRegistered`); the premises
left are `shape` (the step before the join is the epoch-1 batch,
`PrefixHandoff.OpenShape`), the gather `gather` that the batch reads, and `placed`, `joined`
and `ports` (`joinInputReadsBatch_ofRegistered`).
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem Schedule.JoinSlots.slotsSound_registered_open (full : FullShape)
    (noClosing : full.base.gathered = false)
    (shape : (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
      lanesOf mixOf inputOf toPre (d.view.pointer data)).OpenShape)
    (gather : RoutedGather (committedBundle s)) (i : I) :
    Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full
      (d.withRegisteredPrior before after) sent reported reported_after digits data
      (fun y => (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT exit
        lanesOf mixOf inputOf toPre (d.view.pointer data)).handoff.NativeClaimsHold data y) i
      none fun v => JoinStart (d.withRegisteredPrior before after).host digits data
        (fun y => (Schedule.SlotHandoff.PrefixHandoff.ofRegistered source before after logT
          exit lanesOf mixOf inputOf toPre (d.view.pointer data)).handoff.NativeClaimsHold
          data y)
        (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) :=
  Schedule.JoinSlots.slotsSound_prefixHandoff_open (d := d.withRegisteredPrior before after)
    admitted hlogs mirrors config sameT sent reported reported_after digits data full noClosing
    shape gather i
    (Schedule.SlotHandoff.PrefixHandoff.gathersCarry_of_split
      (d := d.withRegisteredPrior before after) digits data
      (Schedule.SlotHandoff.PrefixHandoff.gathersSplit_ofRegistered source before after logT exit
        lanesOf mixOf inputOf toPre digits data))
    (Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_ofRegistered source before after
      logT exit lanesOf mixOf inputOf toPre admitted hlogs mirrors config sameT sent
      reported reported_after data regOf gathers sameExit providers placed joined ports)

end Registered

end BinaryJoltQed.Piop.Composition.Full
