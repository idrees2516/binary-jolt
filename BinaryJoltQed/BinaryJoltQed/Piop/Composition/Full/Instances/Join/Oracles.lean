import BinaryJoltQed.Piop.Composition.Defs.Reduction.Prefix
import BinaryJoltQed.Piop.Composition.Full.Defs.PortedTables
import BinaryJoltQed.Piop.Router.Cycles.Defs.Native

/-!
# The cycle join's oracles in the full configuration

The router's cycle batch reads an oracle bundle and the trace table inside its data
(`Router.Cycles.ConfiguredOracles`). In the full configuration the bundle is every committed
oracle the verifier reads after the message (`committedBundle`): the program's input oracle, the
trace sheets and the advice table. The five base routers read sheet zero, at the cycles of the
admitted trace exponent. This file names those oracles, so that a cycle join of the full
configuration and the epoch-1 slot handoff at its trace routing
(`Schedule.SlotHandoff.PrefixHandoff.ofSource`) read the same committed data.

The epoch-1 cycle source (`Epoch1.CycleSource`) fixes the host's families to the crossing-only
ones, which have no binary product or Keccak provider, so it does not describe the full
configuration. Its slot routing reads only the native configuration and the placement
(`Epoch1.Placement.routing`), and `CommittedCycleSource` keeps exactly those.

## Main definitions

* `committedOracles`: the full configuration's committed bundle with sheet zero as the trace.
* `CommittedCycleSource`: the placement and native configuration of the full configuration's
  cycle join, and `CommittedCycleSource.routing`, their slot routing.

## Main results

* `committedOracles_bundle`: the bundle is the full configuration's committed bundle.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape)

/-- **The cycle join's oracles in the full configuration.** The bundle is the committed bundle
of the shape. The trace table is sheet zero of the committed trace sheets, read at the admitted
trace exponent, which must be the shape's.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` (the sheets in the
witness message), `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
(the base routers on the trace) -/
def committedOracles (s : Shape) (admitted : Verifier.Admitted) (logT : admitted.logT = s.logT) :
    Router.Cycles.ConfiguredOracles admitted where
  bundle := committedBundle s
  trace data cycle column :=
    committedSheets data ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) logT) cycle) column

/-- The bundle of the full configuration's cycle join oracles is the committed bundle. -/
@[simp] theorem committedOracles_bundle (s : Shape) (admitted : Verifier.Admitted)
    (logT : admitted.logT = s.logT) :
    (committedOracles s admitted logT).bundle = committedBundle s :=
  rfl

/-- **The cycle source of the full configuration.** It is the part of the epoch-1 cycle source
(`Epoch1.CycleSource`) that does not name the cycle host: a table view of the committed bundle,
an admitted epoch-1 placement over it, and the native bytecode configuration, on the same
instruction set as the placement's registration. The providers the host registers (M, the
binary products, Xbigint, Keccak, the crossings) are not part of it.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles` -/
structure CommittedCycleSource (s : Shape) (admitted : Verifier.Admitted)
    (logT : admitted.logT = s.logT) where
  /-- The table view of the committed bundle. -/
  view : Reduce.Cycles.TableView admitted (committedOracles s admitted logT).bundle
  /-- The admitted epoch-1 placement of the committed sheets. -/
  placement : Epoch1.Placement view
  /-- The native columns for the kind and address. -/
  native : Memory.Bytecode.NativeConfiguration admitted
  /-- The registration and the native bytecode use the same instruction set. -/
  configuration : native.configuration = placement.frame.registration.configuration

/-- **The slot routing of the full configuration**: the routing of the source's placement and
native configuration (`Epoch1.Placement.routing`). -/
def CommittedCycleSource.routing {s : Shape} {admitted : Verifier.Admitted}
    {logT : admitted.logT = s.logT} (source : CommittedCycleSource s admitted logT) :
    Router.Slots.NativeRouting ⟨admitted.logT⟩ (committedBundle s) :=
  source.placement.routing source.native

end BinaryJoltQed.Piop.Composition.Full
