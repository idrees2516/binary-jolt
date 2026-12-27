import BinaryJoltQed.Piop.Binary.Defs.Component
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReverseJoin

/-!
# The cycle join of a join host whose routers are a placement's

A join host (`Integer.Bridge.JoinHost`) is the epoch-1 cycle batch: the five native routers,
the port links, the joined member of the registered providers and the straddle links. This file
takes the join of the cycle stage to be the host's configured batch (`joinHostStage`) and names
the condition that the host's five native routers are those of a placement and a native
configuration (`PlacedRouters`): the cycle products of `Epoch1.Placement.factors` with
the five folds of the router input as claims. Under that condition, true input claims of the
join make the slot output it reads true under the placement's routing (`joinHostStage_folds`),
by `Epoch1.Placement.folds_of_sums`.

## Main definitions

* `placedRouter`: router `index` of a placement and a native configuration, as a cycle member.
* `joinHostStage`: the cycle stage whose join is a host's configured batch.
* `PlacedRouters`: the host's five native routers are the placed ones.

## Main results

* `placedRouters_native`: the epoch-1 crossing-only host has the placed routers.
* `joinHostStage_folds`: true join input claims give a true slot output.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open Reduce.Cycles (TableView)

variable {admitted : Admitted} {oracles : ConfiguredOracles admitted}
  {view : TableView admitted oracles.bundle}

/-- **Router `index` of a placement and a native configuration**, as a cycle member: the
product of `Epoch1.Placement.factors` at the router input `input`, which has degree at most five
in each cycle coordinate.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::term` -/
def placedRouter (placement : Epoch1.Placement view)
    (native : Memory.Bytecode.NativeConfiguration admitted) (input : Input admitted)
    (index : Fin 5) : CycleMember admitted oracles.bundle where
  poly fixed data := cycleProduct fixed (placement.factors native input index data)
  degreeOf_le fixed data :=
    cycleProduct_degreeOf_le fixed (placement.factors native input index data)
  partialEvalFirst_poly fixed data :=
    partialEvalFirst_cycleProduct fixed (placement.factors native input index data)

/-- **The cycle stage whose join is a join host's configured batch**: the host's statement and
link phase, its configured native batch (the routers, port links, the joined member when some
provider joins, then the straddle links) and no further hosted member.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def joinHostStage (host : JoinHost admitted oracles) : Binary.CycleStage oracles.bundle where
  admitted := admitted
  trace := oracles.trace
  Stmt := host.Statement
  phase := host.phase
  native := host.configured.toNativeConfiguration
  hosted := none

/-- **The host's five native routers are those of a placement and a native configuration.**
At every linked statement, native member `index` (the first five, in catalogue order) is
`placedRouter` at the host's router input, and its claim is the input's fold `index`.
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream` -/
def PlacedRouters (host : JoinHost admitted oracles) (placement : Epoch1.Placement view)
    (native : Memory.Bytecode.NativeConfiguration admitted) : Prop :=
  ∀ (linked : LinkedStatement host.Statement host.phase) (index : Fin 5),
    host.native.batch.member linked (Fin.castLE host.native.batch.routers_le index) =
        placedRouter placement native (host.native.view linked.statement) index ∧
      host.native.batch.claim linked (Fin.castLE host.native.batch.routers_le index) =
        (host.native.view linked.statement).folds index

/-- **The epoch-1 crossing-only host has the placed routers**: its native routers are the
products of its placement and native bytecode configuration, with the router input's folds as
claims. -/
theorem placedRouters_native {placement : Epoch1.Placement view}
    (plan : Epoch1.Native oracles placement) : PlacedRouters plan.host placement plan.program :=
  fun _ _ => ⟨rfl, rfl⟩

/-- With link draws the configured input relation holds at every draw, so the all-zero draw
gives one linked statement whose member sums hold. -/
private theorem linked_witness {S : Type} {phase : Option LinkPhase}
    (native : NativeConfiguration admitted oracles S phase) (stmt : S)
    (data : oracles.bundle.Data)
    (h : (stmt, data) ∈ configuredInputLanguage phase native none) :
    ∃ linked : LinkedStatement S phase, linked.statement = stmt ∧
      (linked, data) ∈ native.batch.toMemberBatch.inputLanguage := by
  cases phase with
  | none => exact ⟨stmt, rfl, h.1⟩
  | some phase =>
    let draws := fun _ : Fin phase.draws => (0 : F128)
    exact ⟨LinkedInput.mk stmt draws (native.linkClaimsAt stmt draws data), rfl, (h.2 draws).1⟩

/-- A true input of the configured batch makes each native member's claim its cycle sum: the
native members come first, with or without the joined member. -/
private theorem native_sum (host : JoinHost admitted oracles)
    (linked : LinkedStatement host.Statement host.phase) (data : oracles.bundle.Data)
    (h : (linked, data) ∈ host.configured.batch.toMemberBatch.inputLanguage)
    (k : Fin host.native.batch.count) :
    ((host.native.batch.claim linked k, FixedCycleCoordinates.initial admitted), data) ∈
      (host.native.batch.member linked k).toSummand.language ![0, 1] admitted.logT := by
  unfold JoinHost.configured at h
  split at h
  · have hk := h (Fin.castAdd _ (Fin.castAdd _ k))
    dsimp only [JoinHost.withJoin, attachStraddles, JoinHost.gatherBatch] at hk
    rwa [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left] at hk
  · have hk := h (Fin.castAdd _ (Fin.castAdd _ k))
    dsimp only [JoinHost.withoutJoin, attachStraddles, JoinHost.portBatch] at hk
    rwa [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left] at hk

open CPoly in
/-- **True join input claims give a true slot output.** Let the host's five native routers be
those of the placement `placement` and the native configuration `native`. If the input claims of
the join of `joinHostStage` are true at a statement, then the slot output that the routers read
there (`Join.slotOutput` of the host's slot field) is in the output language of the placement's
routing: its five folds are the true folds of the committed cycle sources.
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem joinHostStage_folds (host : JoinHost admitted oracles) (placement : Epoch1.Placement view)
    (native : Memory.Bytecode.NativeConfiguration admitted)
    (placed : PlacedRouters host placement native) (stmt : host.Statement)
    (data : oracles.bundle.Data) (holds : (joinHostStage host).InputHolds stmt data) :
    (Join.slotOutput host.registered.gathers (host.slots stmt), data) ∈
      Router.Slots.outputLanguage (placement.routing native) := by
  obtain ⟨linked, rfl, members⟩ :=
    linked_witness host.configured.toNativeConfiguration stmt data holds
  refine placement.folds_of_sums native _ data fun index => ?_
  have sum := native_sum host linked data members (Fin.castLE host.native.batch.routers_le index)
  rw [(placed linked index).1, (placed linked index).2, host.sharedInput] at sum
  exact sum

end BinaryJoltQed.Piop.Composition.Full
