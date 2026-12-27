import BinaryJoltQed.Piop.Composition.Full.Interface.Exchange
import BinaryJoltQed.Piop.Composition.Full.Interface.Semantics
import BinaryJoltQed.Spec.Defs.PortId
import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Family
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Members
import BinaryJoltQed.Piop.Router.Cycles.Defs.Join

/-!
# What an add-on puts into the verifier

An add-on acts at fixed places of the verifier. At some places it runs a short exchange of its
own. At others it puts members, gathers, providers or claims into a shared batch. This file
lists those places as the fields of `SlotContents`. `ExtensionSlots` adds the add-on's meaning
and the rule that a disabled add-on fills nothing.

The exchanges run in this order. Each returns a value that later fields read, together with
the transcript after it. The host's next view continues from that transcript, so all values of
one honest run come from one execution.

1. `beforeOuter` returns `Early`: Xbigint's registration and Keccak's GKR stream.
2. `beforeSlots` returns `Registered`: the gather registrations of M, Zbc, Xgf128 and Zicclsm.
3. `afterCycles` returns `Certified`: the pointer certificate, the Xbigint record phase, and the
   binary product counts and column claims.
4. `beforeBytecode` returns `Recorded`: the record phases of Keccak, Zbc and Xgf128.

Each exchange runs over the spec `spec s p`, fixed by the shape and the position. Three typed
projections hand values to the host: `closingDraw` from `Registered`, `cycleExports` from
`Certified` and `portAddresses` from `Recorded`.

## Which add-on fills which field

The table lists the fields each add-on fills. A dash means the field stays empty or zero. The
citations below the table give the Rust place of every filled entry.

| field | M | Zicclsm | Zbc | Xgf128 | Xkeccak | Xbigint |
|---|---|---|---|---|---|---|
| `beforeOuter` | - | - | - | - | (a) | (b) |
| `outerMembers` | (c) | - | (d) | (d) | - | (c) |
| `beforeSlots` | (e) | (f) | (g) | (g) | - | - |
| `registrations` | (k) | (h) | (l) | (l) | (i) | (j) |
| `adviceCount` | (m) | - | (m) | (m) | (m) | (m) |
| `portIds` | - | (n) | - | - | (o) | (p) |
| `closingDraw` | (w) | (w) | (w) | (w) | - | - |
| `afterCycles` | (q) | - | (x) | (x) | - | (q) |
| `cycleExports` | (z) | - | (x) | (x) | - | (q) |
| `portAddresses` | - | - | - | - | (y) | - |
| `beforeBytecode` | - | - | (r) | (r) | (s) | - |
| `bytecodeMembers` | (t) | - | (t) | (t) | (t) | (t) |
| `cycleClaims` | (u) | - | (u) | (u) | (u) | (u) |
| `events` | (v) | (v) | (v) | (v) | (v) | (v) |

* (a) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:173-180` (`verify_native_stream`) and `:181` (`register_ram`).
* (b) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:164-167` (`RegisteredBigint::register`).
* (c) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`
  (`SparsePrologue::verify`). The front of M, or of Xbigint when it is on, adds the sparse
  prologue members.
* (d) `crates/binary-jolt-verifier/src/verifier/outer.rs::outer_groups` (`gf::rounds`).
* (e) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`.
* (f) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:234-236` (`ValuePoint::draw`) and `:241-243` (`register`).
* (g) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:213-215` (`RegisteredProduct::register`).
* (h) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:244` and `:245` (`prefix_claim`). Each straddle family registers a trace gather and a RAM
  gather. Its provider reads the trace gathers
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::Gather::pairs`, the straddle scalar's
  `cycle_pairs`). No provider reads the RAM gather.
* (i) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:225` (`OffsetGather::prefix_claim`). No provider reads these gathers.
* (j) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:222` (`OffsetGather::prefix_claim`) and
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs`.
  One provider owns the gathers, and `cycle_pairs` reads the same list.
* (k) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:208` (coverage gathers) and
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::Gather::pairs` (M's `cycle_pairs`).
  M's provider reads its coverage gathers.
* (l) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:219` (`RegisteredProduct::gathers`) and
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::Gather::pairs` (each product's
  `cycle_pairs`). Each binary product's provider reads its gathers.
* (m) `stages/router/cycles/ports/coverage.rs::check_port_advice_coverage`.
* (n) `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::port_families`.
* (o) `crates/binary-jolt-verifier/src/statement/keccak.rs::FamilyDescriptor::keccak_ports`.
* (p) `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:155` (`bigint_placement`).
* (q) `crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule`, `:463`.
  M draws the pointer certificate, and Xbigint draws its record phase.
* (r) `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:150` (`prepare`).
* (s) `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:130`
  (`draw_records`).
* (t) `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:191-196`. The host
  members come in the order Keccak, M, binary products, Xbigint, then the ports.
* (u) `stages/reduce/cycles/family/claims.rs::FamilyTerminalPlan::compile`.
* (v) `crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule`.
* (w) `crates/binary-jolt-verifier/src/grinding.rs::PlanEntry::binary_gathers` and
  `crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::straddle_gather`. The last
  registering add-on draws the lane pair and slot multipliers. The shape decides which it is.
* (x) `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
  (`column_claim`). Each product reads its count and reduces its columns.
* (y) `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:161`
  (`LateInputs`). The Keccak addresses feed the shared port preparation.
* (z) `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:773`
  (`prepare`) and `:775` (`column_claim`). M's exchange after `router.cycles` draws the pointer
  certificate. It then reduces its read plan to a column claim.

## One registration, two views

Rust registers each gather once, in `router.slots`. A provider of `router.cycles` reads the
gathers it owns from that registration. So an add-on lists its gathers once, in
`registrations`, each marked with whether a provider reads it, and lists its providers apart.
A provider's gathers need not be adjacent: Zicclsm's two trace gathers sit on either side of a
RAM gather. `router.slots` reads `SlotContents.slotGathers`, and `router.cycles` reads
`SlotContents.cycleProviders`. Both keep Rust's order.

Both stages read the add-ons in one order: M, the binary products, Xbigint, Xkeccak, then
Zicclsm. `router.slots` reads their gathers in that order
(`commitments/stream.rs::read_body`, `:206` to `:245`). `router.cycles` reads the values of M,
the products, Xbigint, then Zicclsm, and joins their providers in that order
(`lanes.rs::Cycles::outputs` reads the values, `lanes.rs::Gather::pairs` joins the providers).
Xkeccak has no provider. So the assembly lists the add-ons once, in this order, for both stages.

The host reads M's column claim from M's `cycleExports`, after M's exchange after
`router.cycles`. It merges that claim with the binary products' column claims, as Rust does.

Zicclsm's members in `memory.bytecode` and `reduce.ports` come from the shared port families,
so it reaches them through `portIds` only.

## Main definitions

* `SlotEntry`: one gather of `router.slots`, with whether a provider reads it.
* `GatherRegistrations`: the gathers in slot order and the providers, which read exactly the
  provided gathers.
* `registeredGathers`, `registeredProviders`, `freeGathers`: the two stage views.
* `SlotContents`: the exchanges, members, registrations and claims of an add-on.
* `EmptySlots`: an add-on fills nothing at a shape.
* `ExtensionSlots`: the add-on's meaning, its contents, and the rule for a disabled add-on.

## Main results

* `registeredGathers_perm`: `router.slots` reads each free gather and each provider's gathers
  once.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Spec.Full.Epoch1 (Shape)
open Reduce.Ports (HostedClaim)
open Router.Slots.Virtual (RoutedGather)
open Router.Cycles.Join (Provider)
open Verifier.Transcript (F128)


/-- **One gather in the list that `router.slots` reads.** `provided` says whether a provider of
`router.cycles` reads the gather. A Keccak RAM gather or a crossing's RAM gather has none.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure SlotEntry (O : OracleBundle) where
  /-- The gather. -/
  gather : RoutedGather O
  /-- A provider of `router.cycles` reads the gather. -/
  provided : Bool

/-- **The gather registrations of an add-on.** Rust registers each gather once, in
`router.slots`, and lists the providers of `router.cycles` apart. So the two lists are kept
apart here too.

* `slots` is the list of gathers that `router.slots` reads, in Rust's order.
* `providers` is the list of providers that `router.cycles` joins, in Rust's order.
* `provided_eq` says that the gathers marked as provided, in slot order, are the providers'
  gathers, in provider order. So no gather is read twice, and none is lost.

A provider's gathers need not be adjacent in `slots`. With both crossings occupied, Rust
registers the load trace gather, the load RAM gather, the store trace gather, then the store RAM
gather. Zicclsm's one scalar provider reads both trace gathers.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
structure GatherRegistrations (O : OracleBundle) (logT : ℕ) where
  /-- The gathers of `router.slots`, in order, each with whether a provider reads it. -/
  slots : List (SlotEntry O)
  /-- The providers of `router.cycles`, in order. -/
  providers : List (Provider O logT)
  /-- The provided gathers, in slot order, are the providers' gathers, in provider order. -/
  provided_eq : (slots.filter (·.provided)).map (·.gather) = providers.flatMap (·.gathers)

namespace GatherRegistrations

variable {O : OracleBundle} {logT : ℕ}

/-- No registration. -/
def nil : GatherRegistrations O logT := ⟨[], [], rfl⟩

/-- One gather that no provider reads. -/
def free (g : RoutedGather O) : GatherRegistrations O logT := ⟨[⟨g, false⟩], [], rfl⟩

/-- One provider, with its gathers next to each other in slot order. -/
def provider (p : Provider O logT) : GatherRegistrations O logT where
  slots := p.gathers.map (⟨·, true⟩)
  providers := [p]
  provided_eq := by simp [List.filter_map, Function.comp_def]

/-- The registrations of `a`, then those of `b`. -/
def append (a b : GatherRegistrations O logT) : GatherRegistrations O logT where
  slots := a.slots ++ b.slots
  providers := a.providers ++ b.providers
  provided_eq := by simp [List.filter_append, a.provided_eq, b.provided_eq]

instance : Append (GatherRegistrations O logT) := ⟨append⟩

@[simp] theorem slots_append (a b : GatherRegistrations O logT) :
    (a ++ b).slots = a.slots ++ b.slots := rfl

@[simp] theorem providers_append (a b : GatherRegistrations O logT) :
    (a ++ b).providers = a.providers ++ b.providers := rfl

end GatherRegistrations

section Registrations

variable {O : OracleBundle} {logT : ℕ}

/-- **The gathers that `router.slots` reads**, in order. -/
def registeredGathers (l : GatherRegistrations O logT) : List (RoutedGather O) :=
  l.slots.map (·.gather)

/-- **The providers that `router.cycles` reads**, in order. -/
def registeredProviders (l : GatherRegistrations O logT) : List (Provider O logT) :=
  l.providers

/-- The gathers that no provider reads, in slot order. -/
def freeGathers (l : GatherRegistrations O logT) : List (RoutedGather O) :=
  (l.slots.filter fun e => !e.provided).map (·.gather)

/-- **Each registered gather is read once.** The gathers of `router.slots` are the free gathers
and the providers' gathers, each once, up to order. -/
theorem registeredGathers_perm (l : GatherRegistrations O logT) :
    (registeredGathers l).Perm
      (freeGathers l ++ (registeredProviders l).flatMap (·.gathers)) := by
  rw [registeredGathers, freeGathers, registeredProviders, ← l.provided_eq, ← List.map_append]
  exact ((List.filter_append_perm (·.provided) l.slots).symm.trans
    List.perm_append_comm).map _

end Registrations

/-- **What an add-on puts into the verifier, relative to the host `H`.** Every field reads the
shape `s` and the public instance. Later fields also read the results of earlier exchanges and
the values the host exposes at their position.

Read the exchanges as functions of the transcript `t` and the host view before them. Each
returns its result with the transcript after it. The spec of each exchange is `spec s p`, so it
depends only on the shape and the position. A route steers the honest prover of each exchange.
The contents read only the host's objects, so a host whose verifier is built from them is not
defined in terms of itself.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure SlotContents (H : HostObjects) where
  /-- The protocol spec of the exchange at each position. -/
  spec : Shape → ExchangePosition → OracleProtocolSpec
  /-- **Every challenge of each spec is a uniform draw.** Each exchange value also carries this
  fact, but the schedule needs it before any instance exists. It builds the wire from the spec
  alone. -/
  specUniform : ∀ s p, Choreo.HasUniformChallenges (spec s p)
  /-- The result of the exchange before `spartan.outer`. -/
  Early : Shape → Type
  /-- The exchange before `spartan.outer`. -/
  beforeOuter : (s : Shape) → H.Instance s → H.Transcript s → H.Draws s .beforeOuter →
    StageExchange (H.Bundle s) (H.Route s) (Early s × H.Transcript s) (spec s .beforeOuter)
  /-- The members of `spartan.outer`. -/
  outerMembers : (s : Shape) → H.Instance s → Early s → H.Draws s .outer →
    List (HostedClaim (H.Bundle s))
  /-- The result of the exchange before `router.slots`. -/
  Registered : Shape → Type
  /-- The exchange before `router.slots`. -/
  beforeSlots : (s : Shape) → H.Instance s → Early s → H.Transcript s →
    H.Draws s .beforeSlots →
    StageExchange (H.Bundle s) (H.Route s) (Registered s × H.Transcript s)
      (spec s .beforeSlots)
  /-- The lane pair and slot multipliers, when this add-on closes the gather. -/
  closingDraw : (s : Shape) → Registered s → Option (H.ClosingDraw s)
  /-- The gather registrations of `router.slots` and the providers of `router.cycles`, each
  once, in Rust's order. -/
  registrations : (s : Shape) → H.Instance s → Early s → Registered s →
    GatherRegistrations (H.Bundle s) s.core.logT
  /-- The add-on's term of the advice coverage equation at a cycle point. -/
  adviceCount : (s : Shape) → H.Instance s → (H.Bundle s).Data → (Fin s.core.logT → F128) → F128
  /-- The port families of the add-on. -/
  portIds : Shape → List Ports.PortId
  /-- The result of the exchange after `router.cycles`. -/
  Certified : Shape → Type
  /-- The exchange after `router.cycles`. -/
  afterCycles : (s : Shape) → H.Instance s → Early s → Registered s → H.Transcript s →
    H.Draws s .afterCycles →
    StageExchange (H.Bundle s) (H.Route s) (Certified s × H.Transcript s)
      (spec s .afterCycles)
  /-- The post-cycle values that the host reads from the add-on. -/
  cycleExports : (s : Shape) → Certified s → List (H.CycleExport s)
  /-- The result of the exchange before `memory.bytecode`. -/
  Recorded : Shape → Type
  /-- The exchange before the batch of `memory.bytecode`. -/
  beforeBytecode : (s : Shape) → H.Instance s → Early s → Registered s → Certified s →
    H.Transcript s → H.Draws s .bytecode →
    StageExchange (H.Bundle s) (H.Route s) (Recorded s × H.Transcript s)
      (spec s .beforeBytecode)
  /-- The early port addresses that the shared port preparation reads. -/
  portAddresses : (s : Shape) → Recorded s → List (H.PortAddress s)
  /-- The members of `memory.bytecode`. -/
  bytecodeMembers : (s : Shape) → H.Instance s → Early s → Registered s → Certified s →
    Recorded s → H.Draws s .bytecode → List (HostedClaim (H.Bundle s))
  /-- The tensor claims of `reduce.cycles`. -/
  cycleClaims : (s : Shape) → (i : H.Instance s) → Early s → Registered s → Certified s →
    Recorded s → H.Draws s .reduce → List (Reduce.Cycles.TensorClaim (H.table s))
  /-- The ledger rows of the exchange at each position, in transcript order. -/
  events : Shape → ExchangePosition → List Ledger.Full.Event

namespace SlotContents

variable {H : HostObjects} (c : SlotContents H)

/-- **The gathers that `router.slots` reads from the add-on**, in registration order. -/
def slotGathers (s : Shape) (i : H.Instance s) (e : c.Early s) (r : c.Registered s) :
    List (RoutedGather (H.Bundle s)) :=
  registeredGathers (c.registrations s i e r)

/-- **The providers that `router.cycles` reads from the add-on**, in registration order. -/
def cycleProviders (s : Shape) (i : H.Instance s) (e : c.Early s) (r : c.Registered s) :
    List (Provider (H.Bundle s) s.core.logT) :=
  registeredProviders (c.registrations s i e r)

/-- **The exchange at the position `p` is the empty one at every input.** It returns the
transcript it was given, with a result that may depend on its inputs. -/
def Skips (s : Shape) : ExchangePosition → Prop
  | .beforeOuter => ∀ i t v, (c.beforeOuter s i t v).SkipsAt t
  | .beforeSlots => ∀ i e t v, (c.beforeSlots s i e t v).SkipsAt t
  | .afterCycles => ∀ i e r t v, (c.afterCycles s i e r t v).SkipsAt t
  | .beforeBytecode => ∀ i e r x t v, (c.beforeBytecode s i e r x t v).SkipsAt t

end SlotContents

/-- **The add-on fills nothing at the shape `s`.** Every exchange has the empty spec and is the
empty one. It returns the transcript it was given, so it cannot replace the transcript that
the next step reads. Every list is empty, nothing closes the gather, and the advice term is
zero. -/
structure EmptySlots {H : HostObjects} (c : SlotContents H) (s : Shape) : Prop where
  spec : ∀ p, c.spec s p = OracleProtocolSpec.done
  beforeOuter : ∀ i t v, (c.beforeOuter s i t v).SkipsAt t
  outerMembers : ∀ i e v, c.outerMembers s i e v = []
  beforeSlots : ∀ i e t v, (c.beforeSlots s i e t v).SkipsAt t
  closingDraw : ∀ r, c.closingDraw s r = none
  registrations : ∀ i e r, c.registrations s i e r = .nil
  adviceCount : ∀ i d r, c.adviceCount s i d r = 0
  portIds : c.portIds s = []
  afterCycles : ∀ i e r t v, (c.afterCycles s i e r t v).SkipsAt t
  cycleExports : ∀ x, c.cycleExports s x = []
  beforeBytecode : ∀ i e r x t v, (c.beforeBytecode s i e r x t v).SkipsAt t
  portAddresses : ∀ x, c.portAddresses s x = []
  bytecodeMembers : ∀ i e r x y v, c.bytecodeMembers s i e r x y v = []
  cycleClaims : ∀ i e r x y v, c.cycleClaims s i e r x y v = []
  events : ∀ p, c.events s p = []

/-- An add-on that fills nothing has the empty exchange at every position. -/
theorem EmptySlots.skips {H : HostObjects} {c : SlotContents H} {s : Shape} (h : EmptySlots c s) :
    ∀ p, c.Skips s p
  | .beforeOuter => h.beforeOuter
  | .beforeSlots => h.beforeSlots
  | .afterCycles => h.afterCycles
  | .beforeBytecode => h.beforeBytecode

/-- **An add-on, as the verifier sees it.** It has a meaning, the contents it puts into the
verifier, and the rule that it fills nothing where it is disabled.

Some entries of an add-on run inside a host stage, not at their anchor position: M's
registration (before `router.slots`) and pointer certificate (after `router.cycles`), and
Zicclsm's crossing values and weights at the same two positions. At such a position the
verifier runs the host stage's step and no exchange of the add-on. So the add-on's exchange
there is the empty one (`SlotContents.Skips`), and its rows at the position are the host stage's
rows. `AddonPricesMatch` asks both.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::Straddles::bind` -/
structure ExtensionSlots (H : HostObjects) where
  /-- The add-on's meaning. -/
  semantics : ExtensionSemantics H
  /-- What the add-on puts into the verifier. -/
  contents : SlotContents H
  /-- A disabled add-on fills nothing. -/
  disabled_empty : ∀ s, semantics.enabled s.configuration = false → EmptySlots contents s

end BinaryJoltQed.Piop.Composition.Full
