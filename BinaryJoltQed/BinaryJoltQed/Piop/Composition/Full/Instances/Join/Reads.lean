import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Host
import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Oracles
import BinaryJoltQed.Piop.Composition.Full.Instances.Join.Output
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.TraceRouting
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinSteps

/-!
# A true join input gives a true slot batch output, at a registration

`PrefixHandoff.JoinInputReadsBatch` says that true join input claims and true port exit claims
make every batch output stored before the join true. This file derives it from the output
language at a registration (`registered_output_of_sums`) and three facts about the components
around the slot batch:

* `JoinReadsFolds`: the join's native routers read the five folds of the stored batch output, so
  true join input claims make those folds true. It is proved (`joinReadsFolds_of_host`) when the
  join is that of a join host whose routers are a placement's (`PlacedHostJoin`) and the join's
  statement at each stored output reads that output (the field `stored`, unproved).
* `JoinReadsJoined`: the registration splits the stored output's pending claim, and the joined
  member's claim is its sum over the cycle cube when the join input claims are true.
* `PortedExitHonest`: true claims of the ported exit are the honest port fields of the batch
  output.

`JoinReadsJoined` stays a premise: a join host registers one fixed list of providers, while the
registration of the full configuration depends on the outer output and the gather draw through
the binary products' gathers. The third relates the port inventory to the routed gathers, which
no lemma does yet.

## Main definitions

* `Schedule.SlotHandoff.PrefixHandoff.JoinReadsFolds`
* `Schedule.SlotHandoff.PrefixHandoff.JoinReadsJoined`
* `Schedule.SlotHandoff.PrefixHandoff.PortedExitHonest`
* `hostSlotOutput`, `Schedule.SlotHandoff.PrefixHandoff.PlacedHostJoin`: the join of a placed
  join host and the slot output it reads.

## Main results

* `Schedule.SlotHandoff.PrefixHandoff.joinReadsFolds_of_host`: `JoinReadsFolds` at a placed join
  host.
* `Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_of_registered`: a placed join host,
  `JoinReadsJoined`, `PortedExitHonest`, a registration with the handoff's gathers and gathers
  that fit the exit give `JoinInputReadsBatch`.
* `Schedule.SlotHandoff.PrefixHandoff.joinedClaim_of_joinInputReadsBatch`: the converse for the
  joined member, where the split exists and the port exit claims hold.
* `Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_iff_atTriple`: `JoinInputReadsBatch`
  is the batch's read at the triple.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Verifier.Transcript (F128)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (PortedClaims)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (KeccakShape)
open Router.Cycles
open Router.Slots.Virtual (honestPortFields)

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

/-- **The join reads the slot batch's five folds.** At every stored output `u`, true join input
claims make the native folds of every batch output stored as `u` true under the handoff's
routing. It holds at a placed join host (`joinReadsFolds_of_host`).
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def Schedule.SlotHandoff.PrefixHandoff.JoinReadsFolds : Prop :=
  ∀ u data, d.stage.InputHolds (d.link.statement u) data →
    ∀ y sigma lambdas out, p.toPre y sigma lambdas out = u →
      (out.toOutput, data) ∈ Router.Slots.outputLanguage p.routing

/-- **The join reads the joined member of a registration.** At every stored output `u` with
true join input claims, the registration `regOf` at the outer output and the gather draw splits
the pending claim of every batch output stored as `u`, and the joined claim is its sum over the
cycle cube. Unproved here: the join stage of the full configuration is abstract, and the claim
says that its joined member is the registration's.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def Schedule.SlotHandoff.PrefixHandoff.JoinReadsJoined {families : Join.Families}
    (regOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      Join.Registered (committedBundle s) d.view.logT families) : Prop :=
  ∀ u data, d.stage.InputHolds (d.link.statement u) data →
    ∀ y sigma lambdas out, p.toPre y sigma lambdas out = u →
      ∃ joined, (regOf y sigma lambdas).ofOutput out = some joined ∧
        Join.claimValue joined = Hosted.cubeSum (Join.joinSummand d.view.logT joined data)

/-- **True ported exit claims are the honest port fields.** At every stored output `u` whose
ported claims hold (the memory claim is the readers' old words and each increment claim is its
provider's increment part), every batch output stored as `u` carries the honest port fields:
$\alpha$ times the routed sums of the handoff's gathers at $r_{\mathrm{bit}}$, memory target
first. Unproved here: it says that the claims sent before the join are the output's port fields
and that the port inventory's old-word and increment weights are the gathers' memory and
increment products.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortView::includes` -/
def Schedule.SlotHandoff.PrefixHandoff.PortedExitHonest : Prop :=
  ∀ u data, (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
      sent reported reported_after).Holds (sent u) data →
    ∀ y sigma lambdas out, p.toPre y sigma lambdas out = u →
      out.port = honestPortFields d.view.logT (p.gathersOf y sigma lambdas) p.exit out.alpha
        out.prefixPoint data

section Host

variable {joinAdmitted : Verifier.Admitted} {traceT : joinAdmitted.logT = s.logT}

/-- **The slot output that a join host's join reads** at a statement of a stage equal to the
host's (`joinHostStage`): `Join.slotOutput` of the host's slot field, moved to the trace exponent
`logT` of the join's reader.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (which
splits the stored slot output before the cycle batch) -/
def hostSlotOutput
    (host : Integer.Bridge.JoinHost joinAdmitted (committedOracles s joinAdmitted traceT))
    {stage : BinaryJoltQed.Piop.Binary.CycleStage (committedBundle s)}
    (same : stage = joinHostStage host) {logT : ℕ} (toJoin : joinAdmitted.logT = logT)
    (stmt : stage.Stmt) : Router.Slots.Output ⟨logT⟩ :=
  cast (congrArg (fun n => Router.Slots.Output ⟨n⟩) toJoin)
    (Join.slotOutput host.registered.gathers
      (host.slots (cast (congrArg BinaryJoltQed.Piop.Binary.CycleStage.Stmt same) stmt)))

/-- At a placed join host, true join input claims make the slot output it reads true under the
placement's routing, moved to the reader's trace exponent. -/
theorem hostSlotOutput_folds
    (host : Integer.Bridge.JoinHost joinAdmitted (committedOracles s joinAdmitted traceT))
    {view : Reduce.Cycles.TableView joinAdmitted (committedOracles s joinAdmitted traceT).bundle}
    (placement : Epoch1.Placement view) (native : Memory.Bytecode.NativeConfiguration joinAdmitted)
    (placed : PlacedRouters host placement native)
    {stage : BinaryJoltQed.Piop.Binary.CycleStage (committedBundle s)}
    (same : stage = joinHostStage host) {logT : ℕ} (toJoin : joinAdmitted.logT = logT)
    (stmt : stage.Stmt) (data : (committedBundle s).Data) (holds : stage.InputHolds stmt data) :
    (hostSlotOutput host same toJoin stmt, data) ∈
      Router.Slots.outputLanguage (routingAt toJoin (placement.routing native)) := by
  subst same toJoin
  exact joinHostStage_folds host placement native placed stmt data holds

/-- **The join of the handoff's stage is a placed join host's.** The stage of `d` is the stage of
the join host `host` (`joinHostStage`), whose five native routers are those of the placement
`placement` and the native configuration `native`; the handoff's routing is that placement's
routing at the join's trace exponent, as `PrefixHandoff.ofSource` builds it.

The field `stored` is unproved here: the step before the join and the stored outputs `toPre` are
parameters of the stage and the handoff. It says that the join's statement at the output stored
from a batch output `out` carries `out`: the routers read the stored slot output.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` (which
reads `pending`), `verifier/lanes.rs::RouterSession::read_cycles` (which
splits the stored slot output into `pending`) -/
structure Schedule.SlotHandoff.PrefixHandoff.PlacedHostJoin where
  /-- The admitted configuration of the join. -/
  joinAdmitted : Verifier.Admitted
  /-- The join's admitted trace exponent is the shape's. -/
  traceT : joinAdmitted.logT = s.logT
  /-- The join host. -/
  host : Integer.Bridge.JoinHost joinAdmitted (committedOracles s joinAdmitted traceT)
  /-- The table view of the placement. -/
  view : Reduce.Cycles.TableView joinAdmitted (committedOracles s joinAdmitted traceT).bundle
  /-- The placement of the committed sheets. -/
  placement : Epoch1.Placement view
  /-- The native bytecode configuration. -/
  native : Memory.Bytecode.NativeConfiguration joinAdmitted
  /-- The host's routers are the placement's. -/
  placed : PlacedRouters host placement native
  /-- The stage's join is the host's. -/
  same : d.stage = joinHostStage host
  /-- The join's trace exponent is the component's. -/
  toJoin : joinAdmitted.logT = d.view.logT
  /-- The handoff's routing is the placement's. -/
  routing : p.routing = routingAt toJoin (placement.routing native)
  /-- The join's statement at the stored output of `out` reads `out`. Unproved here. -/
  stored : ∀ y sigma lambdas out,
    hostSlotOutput host same toJoin (d.link.statement (p.toPre y sigma lambdas out)) = out.toOutput

/-- **The join of a placed join host reads the slot batch's five folds.** -/
theorem Schedule.SlotHandoff.PrefixHandoff.joinReadsFolds_of_host (h : p.PlacedHostJoin) :
    p.JoinReadsFolds := by
  intro u data held y sigma lambdas out stored
  subst stored
  rw [h.routing, ← h.stored y sigma lambdas out]
  exact hostSlotOutput_folds h.host h.placement h.native h.placed h.same h.toJoin _ data held

end Host

/-- **A true join input gives a true slot batch output, at a registration.** Let the
registration `regOf` at each outer output and gather draw have the handoff's gathers, and let
those gathers fit the exit shape. Then a placed join host (`PlacedHostJoin`, which gives
`JoinReadsFolds`), the join reading the joined member, and the ported exit giving the honest port
fields make the batch output true (`registered_output_of_sums`). -/
theorem Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_of_registered
    {families : Join.Families}
    (regOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      Join.Registered (committedBundle s) d.view.logT families)
    (gathers : ∀ y sigma lambdas, (regOf y sigma lambdas).gathers = p.gathersOf y sigma lambdas)
    (fits : ∀ y sigma lambdas, ∀ g ∈ p.gathersOf y sigma lambdas, g.Fits p.exit)
    (placed : p.PlacedHostJoin) (joined : p.JoinReadsJoined regOf)
    (ports : p.PortedExitHonest admitted hlogs mirrors config sameT sent reported
      reported_after) :
    p.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported reported_after := by
  intro u data held y sigma lambdas out stored
  obtain ⟨j, split, joint⟩ := joined u data held.1 y sigma lambdas out stored
  have fit : ∀ g ∈ (regOf y sigma lambdas).gathers, g.Fits p.exit := by
    rw [gathers]
    exact fits y sigma lambdas
  have honest : out.port = honestPortFields d.view.logT (regOf y sigma lambdas).gathers p.exit
      out.alpha out.prefixPoint data := by
    rw [gathers]
    exact ports u data held.2 y sigma lambdas out stored
  have h := registered_output_of_sums (domain := ⟨d.view.logT⟩) (regOf y sigma lambdas)
    p.routing out data (p.joinReadsFolds_of_host placed u data held.1 y sigma lambdas out stored)
    split joint fit honest
  rwa [gathers] at h

/-- **A true slot batch output gives the joined claim, at a registration.** This is the converse
of `joinInputReadsBatch_of_registered` for the joined member. Let the registration `regOf` have
the handoff's gathers, let those gathers fit the exit shape, and let true ported exit claims give
the honest port fields. If a true join input with true port exit claims gives a true batch output
(`JoinInputReadsBatch`), then wherever the registration splits a batch output stored as `u` into
`joined`, the joined claim is its sum over the cycle cube: in characteristic two it is the
output's gather residual claim (`Join.join_claim_iff`).

So the two statements agree where the split exists and the port exit claims hold.
`JoinReadsJoined` asks more in two places. It asserts that the split exists, which the output
language does not give, since `Join.Registered.ofOutput` may return none. It also assumes only
the join input, not the port exit claims.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced` -/
theorem Schedule.SlotHandoff.PrefixHandoff.joinedClaim_of_joinInputReadsBatch
    {families : Join.Families}
    (regOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      Join.Registered (committedBundle s) d.view.logT families)
    (gathers : ∀ y sigma lambdas, (regOf y sigma lambdas).gathers = p.gathersOf y sigma lambdas)
    (fits : ∀ y sigma lambdas, ∀ g ∈ p.gathersOf y sigma lambdas, g.Fits p.exit)
    (ports : p.PortedExitHonest admitted hlogs mirrors config sameT sent reported
      reported_after)
    (reads : p.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after)
    (u : d.link.Pre) (data : (committedBundle s).Data)
    (held : d.stage.InputHolds (d.link.statement u) data ∧
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after).Holds (sent u) data)
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128)
    (out : Router.Slots.Virtual.VirtualOutput ⟨d.view.logT⟩ p.exit)
    (stored : p.toPre y sigma lambdas out = u)
    {joined : Join.Joined (committedBundle s) d.view.logT}
    (split : (regOf y sigma lambdas).ofOutput out = some joined) :
    Join.claimValue joined = Hosted.cubeSum (Join.joinSummand d.view.logT joined data) := by
  have fit : ∀ g ∈ (regOf y sigma lambdas).gathers, g.Fits p.exit := by
    rw [gathers]
    exact fits y sigma lambdas
  have honest : out.port = honestPortFields d.view.logT (regOf y sigma lambdas).gathers p.exit
      out.alpha out.prefixPoint data := by
    rw [gathers]
    exact ports u data held.2 y sigma lambdas out stored
  have batch : (out, data) ∈ Router.Slots.Virtual.outputLanguage p.routing
      (p.gathersOf y sigma lambdas) p.exit := reads u data held y sigma lambdas out stored
  rw [← gathers] at batch
  obtain ⟨-, residual⟩ := batch
  exact (Join.join_claim_iff (domain := ⟨d.view.logT⟩) (fun x => CharTwo.add_self_eq_zero x)
    (regOf y sigma lambdas) out data split fit honest).mpr residual

/-- **At the triple, the two forms of "a true join input gives a true batch output" agree**: the
triple-indexed handoff's and that of the batch read at the triple (`batchOutputHolds_atTriple`).
-/
theorem Schedule.SlotHandoff.PrefixHandoff.joinInputReadsBatch_iff_atTriple :
    p.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported reported_after ↔
      p.atTriple.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
        reported_after :=
  ⟨fun reads u data held => (p.batchOutputHolds_atTriple u data).2 (reads u data held),
    fun reads u data held => (p.batchOutputHolds_atTriple u data).1 (reads u data held)⟩

end BinaryJoltQed.Piop.Composition.Full
