import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.HostedEntries
import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets
import BinaryJoltQed.Piop.Composition.Full.Interface.Slots
import BinaryJoltQed.Piop.Composition.Full.Interface.Support
import BinaryJoltQed.Piop.Integer.Defs.PrimePlan

/-!
# What an add-on must prove

An add-on proves five things against the host.

* **Soundness.** The verifier after the commitments certifies the add-on's identities, given a
  premise that other blocks certify. The certificate is one block of the soundness chain.
* **Completeness.** On an honest input (`HonestRun`), the add-on's identities hold and its
  exchanges accept. Every member, gather and claim it adds is true.
* **Ledger fit.** The ledger prices every challenge of its exchanges by position, and an
  exchange that does not run has no rows.
* **Contracts with the host.** The honest commitment encodes its records, its providers' source
  values agree with their tables, and its advice term is its live-record evaluation.

## Main definitions

* `HostedClaimHolds`, `GatherHolds`, `TensorClaimHolds`: a member, gather or tensor claim is
  true on committed data.
* `HostStep`, `AddonSlice`: one honest step of the host, and what one add-on sees of an honest
  run.
* `AddonSlice.KeepsAt`: the slice's exchange at a position ends at the transcript it started at.
* `HonestAddonPasses`: the add-on's part of the honest run passes.
* `AssembledRun`: the one honest run of all add-ons, with transcripts chained in order.
* `Schedule.Addon.runsAt`: whether the exchange of an add-on at a position runs.
* `Schedule.Addon.hostedAt`: whether the add-on's entry at a position runs in a host stage.
* `AddonPricedAt`: the ledger prices the add-on's entry at one position: exactly at the anchor,
  and by the host stage where the entry runs there.
* `AddonPricesMatch`: the ledger prices the add-on's exchanges, and idle exchanges have no rows.
* `LowerTierIdentities`: the core identities and the identities of earlier add-ons.
* `ExtensionProof`: the proofs of one add-on.
* `ExtensionProof.block`: the add-on's soundness block.

## Main results

* `AddonPricesMatch.deterministic_of_nil`: an exchange without ledger rows draws nothing.
* `AddonPricesMatch.exactlyPricedBy_callAt`: the pricing premise of the step certificate.
* `AssembledRun.passes`: each add-on's honest pass holds on its slice of the assembled run.
* `AssembledRun.output_eq_input_of_disabled`: a disabled add-on keeps the transcript.
* `ExtensionProof.sound_of_checked`: a `Checked` certificate of the verifier gives the soundness
  field.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Schedule (Addon)
open Integer.Bridge (wordBits)
open Spec.Full.Epoch1 (Shape)
open Reduce.Ports (HostedClaim)
open Router.Slots.Virtual (RoutedGather)
open Verifier.Transcript (F128)

/-- **A hosted claim is true on the data `d`.** Its target is the sum of its summand over the
Boolean cube. The batch's Sum-check tests exactly this sum.
`crates/binary-jolt-verifier/src/stages/engine.rs::Hosted` -/
def HostedClaimHolds {O : OracleBundle} (c : HostedClaim O) (d : O.Data) : Prop :=
  c.target = Hosted.cubeSum (c.member.summand d)

/-- **A gather is true on the data `d`.** Its registered share equals the sum of its routed
pairings, so its residual is zero. `logT` is the trace length exponent.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceGather` -/
def GatherHolds {O : OracleBundle} (logT : ℕ) (g : RoutedGather O) (d : O.Data) : Prop :=
  g.residual logT d = 0

/-- **A tensor claim is true on the data `d`.** Its value is the weighted sum of the committed
cells, over every cycle `j` and committed column `z`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorClaim` -/
def TensorClaimHolds {logT : ℕ} {O : OracleBundle}
    {view : Reduce.Cycles.SizedTable logT O} (t : Reduce.Cycles.TensorClaim view) (d : O.Data) :
    Prop :=
  t.value = ∑ j, ∑ z, t.weight j z * view.cells d j z

/-- **One host step of an honest run** at the position `p`. From the transcript `before`, the
honest host exposes `view` and moves to the transcript `after`. -/
structure HostStep (H : Host) (s : Shape) (x : H.Input s) (w : H.Witness s)
    (p : HostPosition) where
  /-- The transcript before the step. -/
  before : H.Transcript s
  /-- The values the host exposes to add-ons at `p`. -/
  view : H.Draws s p
  /-- The transcript after the step. -/
  after : H.Transcript s
  /-- The step is one honest step of the host. -/
  honest : H.HonestView s x w p before view after

/-- **What one add-on sees of an honest run.** It holds the host's six honest steps, the
transcripts at which the add-on's four exchanges start, and their results. Each result is a
possible output of the honest run of its exchange, on the honest data and route.

A slice alone does not tie its views and results to one execution: each could come from a
different run. So `HonestAddonPasses` asks only about the slices of an assembled run
(`AssembledRun.slice`), where every transcript chains. Other add-ons' exchanges run between the
host's steps and this add-on's, so an add-on proof cannot fix its start transcripts.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure AddonSlice (H : Host) (ext : ExtensionSlots H.toHostObjects) (s : Shape)
    (x : H.Input s) (w : H.Witness s) where
  /-- The host's honest step at each position. -/
  host : (p : HostPosition) → HostStep H s x w p
  /-- The host's first step starts after the commitments. -/
  start : (host .beforeOuter).before = H.start s x.1
  /-- The transcript at which each exchange of the add-on starts. -/
  input : ExchangePosition → H.Transcript s
  /-- The result of the exchange before `spartan.outer`, with the transcript after it. -/
  early : ext.contents.Early s × H.Transcript s
  /-- The result of the exchange before `router.slots`, with the transcript after it. -/
  registered : ext.contents.Registered s × H.Transcript s
  /-- The result of the exchange after `router.cycles`, with the transcript after it. -/
  certified : ext.contents.Certified s × H.Transcript s
  /-- The result of the exchange before `memory.bytecode`, with the transcript after it. -/
  recorded : ext.contents.Recorded s × H.Transcript s
  /-- The result before `spartan.outer` is an output of its exchange. -/
  early_reaches : (ext.contents.beforeOuter s x.1 (input .beforeOuter)
    (host .beforeOuter).view).Reaches (H.commit s x w) (H.honestRoute s x w) early
  /-- The result before `router.slots` is an output of its exchange. -/
  registered_reaches : (ext.contents.beforeSlots s x.1 early.1 (input .beforeSlots)
    (host .beforeSlots).view).Reaches (H.commit s x w) (H.honestRoute s x w) registered
  /-- The result after `router.cycles` is an output of its exchange. -/
  certified_reaches : (ext.contents.afterCycles s x.1 early.1 registered.1 (input .afterCycles)
    (host .afterCycles).view).Reaches (H.commit s x w) (H.honestRoute s x w) certified
  /-- The result before `memory.bytecode` is an output of its exchange. -/
  recorded_reaches : (ext.contents.beforeBytecode s x.1 early.1 registered.1 certified.1
    (input .beforeBytecode) (host .bytecode).view).Reaches (H.commit s x w)
      (H.honestRoute s x w) recorded

namespace AddonSlice

variable {H : Host} {ext : ExtensionSlots H.toHostObjects} {s : Shape} {x : H.Input s}
  {w : H.Witness s}

/-- **Every exchange of the slice accepts and keeps the data.** Each of the add-on's four
exchanges, at its start transcript and earlier results, completes on the honest data and route.
So every run of it accepts and ends with the committed data unchanged. -/
def Accepts (y : AddonSlice H ext s x w) : Prop :=
  let c := ext.contents
  let d := H.commit s x w
  let r := H.honestRoute s x w
  (c.beforeOuter s x.1 (y.input .beforeOuter) (y.host .beforeOuter).view).Completes d r
      (fun _ => True) ∧
    (c.beforeSlots s x.1 y.early.1 (y.input .beforeSlots) (y.host .beforeSlots).view).Completes
      d r (fun _ => True) ∧
    (c.afterCycles s x.1 y.early.1 y.registered.1 (y.input .afterCycles)
      (y.host .afterCycles).view).Completes d r (fun _ => True) ∧
    (c.beforeBytecode s x.1 y.early.1 y.registered.1 y.certified.1 (y.input .beforeBytecode)
      (y.host .bytecode).view).Completes d r (fun _ => True)

/-- **Every claim of the slice is true on the honest data.** The members of `spartan.outer` and
`memory.bytecode`, the gathers of `router.slots` and the tensor claims of `reduce.cycles` are
built from the slice's results and the host's views. Each is true. -/
def ClaimsHold (y : AddonSlice H ext s x w) : Prop :=
  let c := ext.contents
  let d := H.commit s x w
  (∀ m ∈ c.outerMembers s x.1 y.early.1 (y.host .outer).view, HostedClaimHolds m d) ∧
    (∀ g ∈ c.slotGathers s x.1 y.early.1 y.registered.1, GatherHolds s.core.logT g d) ∧
    (∀ m ∈ c.bytecodeMembers s x.1 y.early.1 y.registered.1 y.certified.1 y.recorded.1
      (y.host .bytecode).view, HostedClaimHolds m d) ∧
    ∀ t ∈ c.cycleClaims s x.1 y.early.1 y.registered.1 y.certified.1 y.recorded.1
      (y.host .reduce).view, TensorClaimHolds t d

/-- **The slice's exchange at `p` ends at the transcript it started at.** The verifier calls
no exchange of an add-on at a position where Rust's order does not list it, so such an exchange
must leave the transcript as it found it: it is the empty one there.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def KeepsAt (y : AddonSlice H ext s x w) : ExchangePosition → Prop
  | .beforeOuter => y.early.2 = y.input .beforeOuter
  | .beforeSlots => y.registered.2 = y.input .beforeSlots
  | .afterCycles => y.certified.2 = y.input .afterCycles
  | .beforeBytecode => y.recorded.2 = y.input .beforeBytecode

end AddonSlice

/-- **The transcript threads through a list of exchanges.** Start at `t`. Each exchange of the
list starts where the one before it ended. The last one ends at `t'`. An empty list ends where it
starts. `input k` and `output k` are the transcripts before and after the exchange of `k`. -/
def Threads {ι T : Type} (input output : ι → T) : T → List ι → T → Prop
  | t, [], t' => t' = t
  | t, k :: l, t' => input k = t ∧ Threads input output (output k) l t'

/-- **The one assembled honest run** of the add-ons `ext`, at the shape `s`. The add-ons run
their exchanges at each position in the order `order p`.

It holds the host's six honest steps and every add-on's start transcripts and results, as in
`AddonSlice`. The transcripts chain in the verifier's order. The host's step before `spartan.outer`
comes first. The add-ons' exchanges at that position follow, each from where the last ended. The
host then continues from the last exchange's transcript. The same holds at the other three
positions. So every view and every result comes from one execution.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure AssembledRun (H : Host) {ι : Type} (ext : ι → ExtensionSlots H.toHostObjects)
    (order : ExchangePosition → List ι) (s : Shape) (x : H.Input s) (w : H.Witness s) where
  /-- The host's honest step at each position. -/
  host : (p : HostPosition) → HostStep H s x w p
  /-- The host's first step starts after the commitments. -/
  start : (host .beforeOuter).before = H.start s x.1
  /-- The transcript at which each add-on's exchange starts. -/
  input : ι → ExchangePosition → H.Transcript s
  /-- Each add-on's result before `spartan.outer`. -/
  early : (k : ι) → (ext k).contents.Early s × H.Transcript s
  /-- Each add-on's result before `router.slots`. -/
  registered : (k : ι) → (ext k).contents.Registered s × H.Transcript s
  /-- Each add-on's result after `router.cycles`. -/
  certified : (k : ι) → (ext k).contents.Certified s × H.Transcript s
  /-- Each add-on's result before `memory.bytecode`. -/
  recorded : (k : ι) → (ext k).contents.Recorded s × H.Transcript s
  /-- Each result before `spartan.outer` is an output of its exchange. -/
  early_reaches : ∀ k, ((ext k).contents.beforeOuter s x.1 (input k .beforeOuter)
    (host .beforeOuter).view).Reaches (H.commit s x w) (H.honestRoute s x w) (early k)
  /-- Each result before `router.slots` is an output of its exchange. -/
  registered_reaches : ∀ k, ((ext k).contents.beforeSlots s x.1 (early k).1 (input k .beforeSlots)
    (host .beforeSlots).view).Reaches (H.commit s x w) (H.honestRoute s x w) (registered k)
  /-- Each result after `router.cycles` is an output of its exchange. -/
  certified_reaches : ∀ k, ((ext k).contents.afterCycles s x.1 (early k).1 (registered k).1
    (input k .afterCycles) (host .afterCycles).view).Reaches (H.commit s x w)
      (H.honestRoute s x w) (certified k)
  /-- Each result before `memory.bytecode` is an output of its exchange. -/
  recorded_reaches : ∀ k, ((ext k).contents.beforeBytecode s x.1 (early k).1 (registered k).1
    (certified k).1 (input k .beforeBytecode) (host .bytecode).view).Reaches (H.commit s x w)
      (H.honestRoute s x w) (recorded k)
  /-- The exchanges before `spartan.outer` run between the host's first two steps. -/
  thread_beforeOuter : Threads (input · .beforeOuter) (early · |>.2) (host .beforeOuter).after
    (order .beforeOuter) (host .outer).before
  /-- The host's step before `router.slots` follows its step at `spartan.outer`. -/
  thread_outer : (host .beforeSlots).before = (host .outer).after
  /-- The exchanges before `router.slots` run before the host's step through `router.cycles`. -/
  thread_beforeSlots : Threads (input · .beforeSlots) (registered · |>.2)
    (host .beforeSlots).after (order .beforeSlots) (host .afterCycles).before
  /-- The exchanges after `router.cycles` run before the host's step at `memory.bytecode`. -/
  thread_afterCycles : Threads (input · .afterCycles) (certified · |>.2)
    (host .afterCycles).after (order .afterCycles) (host .bytecode).before
  /-- The exchanges before the batch of `memory.bytecode` run before `reduce.cycles`. -/
  thread_beforeBytecode : Threads (input · .beforeBytecode) (recorded · |>.2)
    (host .bytecode).after (order .beforeBytecode) (host .reduce).before

namespace AssembledRun

variable {H : Host} {ι : Type} {ext : ι → ExtensionSlots H.toHostObjects}
  {order : ExchangePosition → List ι} {s : Shape} {x : H.Input s} {w : H.Witness s}

/-- **The slice of one add-on.** It keeps the host's steps, and the add-on's start transcripts
and results. It forgets the other add-ons and the chaining. -/
def slice (g : AssembledRun H ext order s x w) (k : ι) : AddonSlice H (ext k) s x w where
  host := g.host
  start := g.start
  input := g.input k
  early := g.early k
  registered := g.registered k
  certified := g.certified k
  recorded := g.recorded k
  early_reaches := g.early_reaches k
  registered_reaches := g.registered_reaches k
  certified_reaches := g.certified_reaches k
  recorded_reaches := g.recorded_reaches k

end AssembledRun

/-- **The add-on's part of one honest run passes.** Take a witness `w` for the relation input
`x`, its committed data `d` and its honest route.

* The add-on's identities hold on `d`.
* Take any assembled run of a list of add-ons `exts` and an add-on `k` of it that is this one.
  At each position, either the run places `k` there, or `k`'s exchange there ends at the
  transcript it started at (`AddonSlice.KeepsAt`). On `k`'s slice, each of the add-on's
  exchanges accepts and keeps `d`.
* Every member, gather and tensor claim built from that slice is true.

The slice comes from one assembled run, so its views and results come from one execution. The
other add-ons and the order are arbitrary, so this covers every place the run can start the
add-on's exchanges. Rust's order (`ExchangePosition.addons`) places each add-on only where it
has an exchange, and its exchange elsewhere is the empty one, which keeps the transcript. So
the obligation covers a run in Rust's order.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def HonestAddonPasses (H : Host) (ext : ExtensionSlots H.toHostObjects) (s : Shape)
    (x : H.Input s) (w : H.Witness s) : Prop :=
  ext.semantics.Identities s x.1 (H.commit s x w) ∧
    ∀ {ι : Type} (exts : ι → ExtensionSlots H.toHostObjects) (order : ExchangePosition → List ι)
      (g : AssembledRun H exts order s x w) (k : ι), exts k = ext →
        (∀ p, k ∈ order p ∨ (g.slice k).KeepsAt p) → (g.slice k).Accepts ∧ (g.slice k).ClaimsHold

namespace AssembledRun

variable {H : Host} {ι : Type} {ext : ι → ExtensionSlots H.toHostObjects}
  {order : ExchangePosition → List ι} {s : Shape} {x : H.Input s} {w : H.Witness s}

/-- **Every add-on passes on the one assembled run.** Suppose each add-on's part of an honest
run passes. Then on any assembled run, every exchange of an add-on that is placed at each
position or keeps the transcript there accepts and keeps the data, and every claim of that
add-on is true. -/
theorem passes (g : AssembledRun H ext order s x w)
    (h : ∀ k, HonestAddonPasses H (ext k) s x w) (k : ι)
    (placed : ∀ p, k ∈ order p ∨ (g.slice k).KeepsAt p) :
    (g.slice k).Accepts ∧ (g.slice k).ClaimsHold :=
  (h k).2 ext order g k rfl placed

/-- **A disabled add-on keeps the transcript.** On the assembled run, each exchange of a disabled
add-on ends at the transcript where it started. So it cannot replace what the next step reads. -/
theorem output_eq_input_of_disabled (g : AssembledRun H ext order s x w) {k : ι}
    (off : (ext k).semantics.enabled s.configuration = false) :
    (g.early k).2 = g.input k .beforeOuter ∧ (g.registered k).2 = g.input k .beforeSlots ∧
      (g.certified k).2 = g.input k .afterCycles ∧
      (g.recorded k).2 = g.input k .beforeBytecode :=
  let empty := (ext k).disabled_empty s off
  ⟨(empty.beforeOuter _ _ _).reaches_eq (empty.spec _) (g.early_reaches k),
    (empty.beforeSlots _ _ _ _).reaches_eq (empty.spec _) (g.registered_reaches k),
    (empty.afterCycles _ _ _ _ _).reaches_eq (empty.spec _) (g.certified_reaches k),
    (empty.beforeBytecode _ _ _ _ _ _).reaches_eq (empty.spec _) (g.recorded_reaches k)⟩

end AssembledRun

/-- **The add-on's entry at a position runs in a host stage**, not at the position's anchor.
M's registration and pointer certificate, and Zicclsm's crossing values and weights, are such
entries (`Schedule.Stage.hostedEntry`, and `hostedAt_iff` below).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::Straddles::bind` -/
def Schedule.Addon.hostedAt : Addon → ExchangePosition → Bool
  | .m, .beforeSlots | .m, .afterCycles | .zicclsm, .beforeSlots | .zicclsm, .afterCycles => true
  | _, _ => false

/-- **The hosted entries are the schedule's.** An add-on's entry at a position runs in a host
stage exactly when some stage of the schedule names that entry. -/
theorem Schedule.Addon.hostedAt_iff (a : Addon) (p : ExchangePosition) :
    a.hostedAt p = true ↔ ∃ st : Schedule.Stage, st.hostedEntry = some (a, p) := by
  constructor
  · intro h
    cases a <;> cases p <;> simp [Schedule.Addon.hostedAt] at h <;>
      first
        | exact ⟨.mRegistration, rfl⟩ | exact ⟨.pointerCertificate, rfl⟩
        | exact ⟨.crossingValues, rfl⟩ | exact ⟨.crossingWeights, rfl⟩
  · rintro ⟨st, h⟩
    rcases (Schedule.Stage.hostedEntry_eq_some_iff st a p).1 h with
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl

/-- **The exchange of `a` at `p` runs.** The configuration enables `a`, and some stage of the
exchange has a part that runs (`Addon.callStage?`). `facts` are the stage table's facts about
the statement. `crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def Schedule.Addon.runsAt (facts : Schedule.DerivedFacts) (s : Shape) (a : Addon)
    (p : ExchangePosition) : Bool :=
  a.enabled s.configuration && (a.callStage? facts s p).isSome

/-- **The ledger prices the add-on's entry at one position.**

* At a position where the entry runs at the anchor, the rows of the add-on price its exchange
  exactly: each priced draw has a row at its position, and every path uses all the rows. The
  schedule's step certificate (`SlotContents.checkedAt_callAt`) asks this, because the next
  segment's draws start right after these rows.
* At a position whose entry runs in a host stage (`Schedule.Addon.hostedAt`), the verifier runs
  the host stage's step and no exchange of the add-on. So the add-on's exchange there is the
  empty one. Its rows at the position are the host stage's rows, and the host stage's
  certificate prices them.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
structure AddonPricedAt (H : Host) (a : Addon) (c : SlotContents H.toHostObjects) (s : Shape)
    (p : ExchangePosition) : Prop where
  /-- At the anchor, the rows price the exchange exactly. -/
  exact : a.hostedAt p = false → ExactlyPricedBy (c.events s p) (c.spec s p)
  /-- In a host stage, the add-on's exchange is the empty one. -/
  hosted : a.hostedAt p = true → c.Skips s p

/-- **The ledger prices the add-on's exchanges, and an idle exchange has no rows.** At every
exchange position the add-on's entry is priced (`AddonPricedAt`). If the exchange does not run
at the shape, it has no rows.

The second clause places the rows. With it, the rows the host reserves at a position are the
add-ons' rows in body order (`EventsAssemble`). It exempts the entries that run in a host stage.
Those have no exchange at the anchor, but they have rows in their host stage. An active exchange
cannot pass with no rows (`AddonPricesMatch.deterministic_of_nil`).
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
def AddonPricesMatch (H : Host) (a : Addon) (c : SlotContents H.toHostObjects) (s : Shape) :
    Prop :=
  ∀ p, AddonPricedAt H a c s p ∧
    (a.hostedAt p = false → a.runsAt s.derivedFacts s p = false → c.events s p = [])

namespace AddonPricesMatch

variable {H : Host} {a : Addon} {c : SlotContents H.toHostObjects} {s : Shape}

/-- **An exchange at its anchor without ledger rows draws nothing.** Each of its challenges has
a single possible value. -/
theorem deterministic_of_nil (h : AddonPricesMatch H a c s) {p : ExchangePosition}
    (anchor : a.hostedAt p = false) (nil : c.events s p = []) :
    ∀ n : ChallengeNode oracleRoles (c.spec s p),
      Subsingleton ((challengeSpec oracleRoles (c.spec s p)).Range n) :=
  (pricedBy_nil_iff _).1 (nil ▸ ((h p).1.exact anchor).priced)

/-- **The rows price the call at an anchor exactly.** This is the pricing premise of the
schedule's step certificate (`SlotContents.checkedAt_callAt`) for the call of the exchange. -/
theorem exactlyPricedBy_callAt (h : AddonPricesMatch H a c s) {σ : Type}
    (acc : Schedule.SlotAccess H.toHostObjects c s σ) {p : ExchangePosition}
    (anchor : a.hostedAt p = false) :
    ExactlyPricedBy (c.events s p) (c.callAt s acc p).spec := by
  cases p <;> exact (h _).1.exact anchor

end AddonPricesMatch

/-- **The identities below an add-on.** These are the core identities and the identities of the
add-ons placed before it. A premise that follows from them is certified by earlier blocks. -/
def LowerTierIdentities (H : HostObjects) (earlier : List (ExtensionSlots H)) (s : Shape)
    (i : H.Instance s) (d : (H.Bundle s).Data) : Prop :=
  H.CoreIdentities s i d ∧ ∀ e ∈ earlier, e.semantics.Identities s i d

/-- **The proofs of one add-on**, for the shapes that `support` covers.

* `premise` is what the add-on assumes. Blocks before it in the soundness chain certify it.
* `sound` is the soundness block. The verifier after the commitments, at the default route,
  certifies `premise → Identities` at the ledger's error per challenge.
* `honest` is completeness: an honest input passes the add-on's part of one honest run.
* `prices` says that the ledger prices the add-on's exchanges, and an idle one has no rows.
* `encodes` says that the honest commitment holds the add-on's records.
* `sources_agree` is the provider contract on source values, given true native openings.
* `advice` says that the add-on's advice term is its live-record evaluation.

The position in the chain replaces a fixed tier number. `sound` assumes the published prime
counts, as every proof with a sampled prime does.

`honest` and `encodes` start from `HonestRun`, not from the relation `HaltingRun`. For a committed
key, `HaltingRun` holds with no execution when the table encodes no program. `HonestRun` names an
encoded program and its halting run, so an honest prover has records to commit. -/
structure ExtensionProof (H : Host) (ext : ExtensionSlots H.toHostObjects) (support : SupportFlags)
    where
  /-- What the add-on assumes on committed data. -/
  premise : (s : Shape) → H.Instance s → (H.Bundle s).Data → Prop
  /-- The verifier certifies the add-on's identities wherever the premise holds. -/
  sound : Integer.PublishedPrimeCountBound → ∀ s, SupportedShape support s →
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise s i d → ext.semantics.Identities s i d
  /-- An honest input passes the add-on's part of one honest run. -/
  honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
    HonestAddonPasses H ext s x w
  /-- The ledger prices the add-on's exchanges, and an idle one has no rows. -/
  prices : ∀ s, SupportedShape support s →
    AddonPricesMatch H ext.semantics.addon ext.contents s
  /-- The honest commitment holds the add-on's records. -/
  encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
    H.EncodesRecords s x w ext.semantics.addon
  /-- **Source agreement.** With true native openings, every provider's source values are its
  source tables at the common points. Rust leaves this to each provider.
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
  sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128) (native : List F128),
    H.NativeTrue s d bitPoint cyclePoint native →
    ∀ p ∈ ext.contents.cycleProviders s i e r, p.SourcesAgree d bitPoint cyclePoint native
  /-- **The advice term is the live-record evaluation** of the add-on's record classes.
  `stages/router/cycles/ports/coverage.rs::check_port_advice_coverage` -/
  advice : ∀ s, SupportedShape support s → ∀ i d r,
    ext.contents.adviceCount s i d r = H.coverageTerm s i d ext.semantics.addon r

namespace ExtensionProof

variable {H : Host} {ext : ExtensionSlots H.toHostObjects} {support : SupportFlags}

/-- **The add-on's soundness block** at a supported shape. Its premise is the add-on's premise,
and its claim is the add-on's identities. -/
def block (proof : ExtensionProof H ext support) (bound : Integer.PublishedPrimeCountBound)
    (s : Shape) (hs : SupportedShape support s) : H.Block s where
  premise := proof.premise s
  claim := ext.semantics.Identities s
  sound := proof.sound bound s hs

/-- **The soundness field from a `Checked` certificate.** An add-on component proves a `Checked`
certificate for the verifier at the default route, on every instance and data. Its start state
is the add-on's premise implying its identities. That certificate is the `sound` field.

The certificate must cover the whole verifier at the ledger's error. Lifting a certificate of one
segment to the whole verifier is the schedule's composition, through `Router.Slots.Checked.bind`.
-/
theorem sound_of_checked {s : Shape} {premise : H.Instance s → (H.Bundle s).Data → Prop}
    (cert : ∀ i d, Router.Slots.Checked (H.remaining s (H.defaultRoute s) i) d
      (premise i d → ext.semantics.Identities s i d) (fun _ _ => True) (H.error s)) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d → ext.semantics.Identities s i d :=
  cert

end ExtensionProof

end BinaryJoltQed.Piop.Composition.Full
