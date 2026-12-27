import BinaryJoltQed.Piop.Composition.Full.Defs.PublicStatement
import BinaryJoltQed.Piop.Composition.Full.Interface.HonestRun
import BinaryJoltQed.Piop.Composition.Full.Interface.Pricing
import BinaryJoltQed.Piop.Composition.Full.Interface.Run
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Defs
import BinaryJoltQed.Piop.Composition.Full.Sound.BlockChain
import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Table
import BinaryJoltQed.Piop.Router.Cycles.Defs.Join

/-!
# What every add-on reads from the whole verifier

An add-on, such as M or Xkeccak, adds instructions, records and checks to the verifier. It is
stated against objects that the whole verifier defines once for all configurations. These are
the full relation, the committed oracles, the verifier after the commitments and its ledger. They
also include the honest transcript, the run that the data encodes, and the identities that the
core of the verifier certifies.

This file collects those objects in two layers. `HostObjects` holds what add-on slots read: the
relation, the oracles, the threaded values and the core. `Host` adds the verifier, its wire,
its ledger and its honest run. A host whose verifier is a schedule of stages reads the add-ons'
slots, and the split keeps that definition from reading itself. Each field's docstring says which
part of the development supplies it. The laws tie the fields together: the verifier does not
depend on the prover's route, an honest transcript always continues, and the core turns valid
add-on steps into the full relation. The ledger's pricing of the wire is no law: a theorem asks
for it at the shapes it covers, which Rust admits.

## The public statement and the semantic instance

The verifier reads the public statement, `PublicStatement s`, which holds no committed table. A
committed key's table is the input oracle's data, and the committed data of the host contains it
(`HostObjects.inputData`). The relation reads the instance that the two make,
`semanticInstance`. So a field that only the verifier reads takes the statement. A field about
the relation takes the statement with the committed data, or the pair `FullInput s` of the
statement and the input oracle's data, and reads the semantic instance.

## Main definitions

* `HostPosition`: the places of the verifier where add-ons read host values.
* `ExchangePosition`: the places where add-ons run exchanges of their own.
* `FullInput`: the public statement with the input oracle's data, the input of the relation.
* `HostObjects`: the objects of the whole verifier that add-on slots read.
* `HostObjects.semantic`: the semantic instance of a statement and committed data.
* `HostObjects.HonestInput`: the honest input of completeness, an encoded program's halting run.
* `Host`: those objects with the verifier, its ledger and its honest run.
* `Host.error`: the error of each challenge of the verifier, read from the ledger at the wire's
  span map.
* `Host.respan`: the host with another span map of its wire.
* `Host.Block`: a soundness block of the verifier after the commitments.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open BinaryJoltQed.Bytecode (Configuration)
open Spec.Full.Epoch1 (Shape RecordTyping)
open BinaryJoltQed.Full (fullSet)
open Schedule (Addon)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)

/-- **A place in the verifier where add-ons read host values.** At each place the host draws
challenges or receives prover values. Add-ons read them through `Host.Draws`.

`beforeOuter` follows the arithmetic front. `outer` is `spartan.outer`. `beforeSlots` precedes
`router.slots`. `afterCycles` follows `router.cycles`. `bytecode` is the start of
`memory.bytecode`. `reduce` is `reduce.cycles`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
inductive HostPosition
  | beforeOuter
  | outer
  | beforeSlots
  | afterCycles
  | bytecode
  | reduce
  deriving DecidableEq, Repr

/-- **A place where an add-on runs an exchange of its own.** Each sits between two shared
batches. The ledger prices the exchange's draws at that place.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
inductive ExchangePosition
  /-- After the arithmetic front, before `spartan.outer`. -/
  | beforeOuter
  /-- Before `router.slots`. -/
  | beforeSlots
  /-- After `router.cycles`. -/
  | afterCycles
  /-- At the start of `memory.bytecode`, before its batch. -/
  | beforeBytecode
  deriving DecidableEq, Repr

/-- **The input of the full relation at shape `s`.** It is the public statement with the input
oracle's data, which holds a committed key's table. The relation `FullRelation` reads this pair
through `semanticInstance`. The verifier sees only the statement and oracle access to the data.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
abbrev FullInput (s : Shape) : Type := PublicStatement s × (programBundle s).Data

/-- **The objects of the whole verifier that every add-on reads.** The full relation, the
commitment phase and the core packages supply them. Add-on slots read only these fields.

Read the fields in three groups.
* The relation: the record typing `typing`, the oracles `Bundle` with the input oracle's data
  `inputData` inside them, the honest commitment `commit` and the prover's `Route`.
* The values threaded through the verifier: `Transcript`, `start` and `Draws`.
* What the core certifies and reads: `CoreIdentities`, `decodeRun`, `table` and the typed values
  that add-ons hand to the host.

The verifier itself is not here. A host built from a schedule of stages reads the add-ons' slots,
so the slots must not read the verifier. `Host` adds the verifier fields.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure HostObjects where
  /-- The record typing of the full relation. The full relation supplies it. Its committed tables
  are the committed bit tables, `Program.committedSupplement typing`. -/
  typing : (configuration : Configuration) → RecordTyping (fullSet configuration)
  /-- The committed oracles of a shape, the input oracle among them. The commitment phase
  supplies them. -/
  Bundle : Shape → OracleBundle
  /-- The input oracle's data inside the committed data. With the statement it gives the
  semantic instance. -/
  inputData : (s : Shape) → (Bundle s).Data → (programBundle s).Data
  /-- The honest commitment of a relation input and witness. The commitment phase supplies it. -/
  commit : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → (Bundle s).Data
  /-- **The honest commitment keeps the input oracle.** Its input oracle data is that of the
  relation input. The prover cannot swap the committed table. -/
  commit_inputData : ∀ s x w, inputData s (commit s x w) = x.2
  /-- The prover's choices that the verifier does not see, such as hints. The spine supplies
  them. -/
  Route : Shape → Type
  /-- The route that the soundness statements fix. -/
  defaultRoute : (s : Shape) → Route s
  /-- The route of the honest prover. -/
  honestRoute : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → Route s
  /-- The public transcript so far. The host's later draws are functions of it. The spine
  supplies it. -/
  Transcript : Shape → Type
  /-- The transcript after the commitments. -/
  start : (s : Shape) → PublicStatement s → Transcript s
  /-- The challenges and prover values that the host exposes to add-ons at a position. Examples
  are the front's outputs and the outer point. The spine supplies them. -/
  Draws : Shape → HostPosition → Type
  /-- The identities that the core of the verifier certifies. The core package supplies them. -/
  CoreIdentities : (s : Shape) → PublicStatement s → (Bundle s).Data → Prop
  /-- The program and run that the committed data encodes. The core package supplies it. -/
  decodeRun : (s : Shape) → PublicStatement s → (Bundle s).Data → RunView s
  /-- The witness that the committed data encodes: the step count and the advice bytes. The
  extractor returns it. The core package supplies it. -/
  decodeWitness : (s : Shape) → PublicStatement s → (Bundle s).Data → Spec.Full.Epoch1.Witness s
  /-- The decoded run has the decoded step count. -/
  decodeRun_length : ∀ s i d, (decodeRun s i d).length = (decodeWitness s i d).1
  /-- **The core closes the relation with the decoded witness.** Take a statement `i` and
  committed data `d`. Suppose the core identities hold and every enabled add-on's steps are valid
  on the decoded run. Then the decoded witness is a halting run of the semantic instance, at the
  typing `typing`. So it witnesses `FullRelation` at `i` and the input oracle's data in `d`.
  Naming the witness ties extraction to the decoded length and advice. The core package proves
  it. -/
  extracts : ∀ s i d, CoreIdentities s i d →
    (∀ a : Addon, a.enabled s.configuration = true →
      AddonStepValid (Program.committedSupplement typing) a
        (semanticInstance i (inputData s d)) (decodeRun s i d)) →
    Program.CommittedHaltingRun typing (semanticInstance i (inputData s d)) (decodeWitness s i d)
  /-- The committed table that `reduce.cycles` reads, at the shape's trace length exponent. The
  shape alone fixes it, so a committed program and a multi-sheet shape have one too. The
  commitment phase supplies it. -/
  table : (s : Shape) → Reduce.Cycles.SizedTable s.core.logT (Bundle s)
  /-- The lane pair and slot multipliers that the add-on closing the gather draws. -/
  ClosingDraw : Shape → Type
  /-- A post-cycle value that the host reads from an add-on, such as a product count, a column
  claim or the Xbigint increment. -/
  CycleExport : Shape → Type
  /-- An early port address that the shared port preparation reads, such as a Keccak address. -/
  PortAddress : Shape → Type
  /-- The native openings at a bit point and cycle point are true on the data. The router package
  supplies it. -/
  NativeTrue : (s : Shape) → (Bundle s).Data → (Fin wordBits → F128) →
    (Fin s.core.logT → F128) → List F128 → Prop
  /-- The live-record evaluation of an add-on's record classes at a cycle point. The advice
  coverage package supplies it.
  `stages/router/cycles/ports/coverage.rs::check_port_advice_coverage` -/
  coverageTerm : (s : Shape) → PublicStatement s → (Bundle s).Data → Addon →
    (Fin s.core.logT → F128) → F128
  /-- The honest commitment holds an add-on's records in the placement the shape declares. The
  placement package supplies it. -/
  EncodesRecords : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → Addon → Prop

/-- **The objects and the verifier of the whole verifier.** The full verifier supplies one value
of this structure.

The fields beyond `HostObjects` are the verifier after the commitments, its `wire` with the
span map `wireSpan`, the ledger `schedule`, and the honest run `HonestView`. The laws
`remaining_public` and `honestView_exists` keep them honest. Without them, a route could change
the verifier, or the honest run could be empty.

That the ledger prices every challenge of the wire is no field. It may fail at a shape that Rust
rejects before it verifies, so a theorem that needs it asks for it at the shapes it covers
(`SpanPricedBy`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure Host extends HostObjects where
  /-- The protocol spec of the verifier after the commitments. The spine supplies it. -/
  wire : Shape → OracleProtocolSpec
  /-- Every challenge of the wire is a uniform draw. -/
  wireUniform : ∀ s, Choreo.HasUniformChallenges (wire s)
  /-- The verifier after the commitments, on route `r`. The spine supplies it. -/
  remaining : (s : Shape) → Route s → PublicStatement s →
    Choreo .oracle (.base (Bundle s)) .empty Unit Unit Unit (wire s)
  /-- **The route changes no public step.** Every route gives the same challenges, checks and
  outputs. Only the prover's messages differ. -/
  remaining_public : ∀ s r i, (remaining s r i).toPublic = (remaining s (defaultRoute s) i).toPublic
  /-- The full ledger of a shape, in transcript order. The ledger package supplies it.
  `crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
  schedule : Shape → List Ledger.Full.Event
  /-- **The number of ledger rows that each challenge of the wire takes.** A challenge that Rust
  draws as several consecutive ledger rows, with no prover message between them, takes all of
  them: the member coefficients of the cycle reduction take the native row and one row per family
  group with a claim. Every other priced challenge takes one row (`unitSpan`).
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
  draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131` (the family
  draws) -/
  wireSpan : ∀ s, SpanMap (wire s)
  /-- The ledger rows reserved for the add-ons' exchanges at a position, in add-on order. -/
  slotEvents : Shape → ExchangePosition → List Ledger.Full.Event
  /-- The reserved rows sit inside the ledger. -/
  slotEvents_infix : ∀ s p, slotEvents s p <:+: schedule s
  /-- **One honest step of the host.** On the relation input `x` and witness `w`, from transcript
  `t` at position `p`, the honest run can expose `v` and continue with transcript `t'`. -/
  HonestView : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s →
    (p : HostPosition) → Transcript s → Draws s p → Transcript s → Prop
  /-- **An honest transcript always continues.** On an honest input every transcript has an
  honest next view. The input is `HonestRun` at the semantic instance of `x`: for a committed key
  it names an encoded program and its run. -/
  honestView_exists : ∀ s x w,
    HonestRun (Program.committedSupplement typing) (semanticInstance x.1 x.2) w →
      ∀ p t, ∃ v t', HonestView s x w p t v t'

attribute [instance] Host.wireUniform

namespace HostObjects

variable (H : HostObjects)

/-- The supplement of the relation: the host's typing at the committed bit tables. -/
abbrev sup : Spec.Full.Epoch1.Supplement := Program.committedSupplement H.typing

/-- The input of the verifier at a shape: the public statement. -/
abbrev Instance (_H : HostObjects) (s : Shape) : Type := PublicStatement s

/-- The input of the relation at a shape: the statement and the input oracle's data. -/
abbrev Input (_H : HostObjects) (s : Shape) : Type := FullInput s

/-- **The semantic instance of a statement and committed data.** It puts the input oracle's data
of `d` into the statement `i`. Add-on step validity and the relation read this instance. -/
abbrev semantic (s : Shape) (i : PublicStatement s) (d : (H.Bundle s).Data) :
    FullInstance H.sup s :=
  semanticInstance i (H.inputData s d)

/-- **The relation of the host.** The witness `w` is a halting run of the semantic instance of
`x`, at the host's typing. This is `FullRelation H.typing s x w`. -/
abbrev Holds (s : Shape) (x : FullInput s) (w : Spec.Full.Epoch1.Witness s) : Prop :=
  Program.CommittedHaltingRun H.typing (semanticInstance x.1 x.2) w

/-- The witness of a shape. -/
abbrev Witness (_H : HostObjects) (s : Shape) : Type := Spec.Full.Epoch1.Witness s

/-- **The honest input of completeness at the relation input `x`.** It is `HonestRun` at the
semantic instance of `x`. For a committed key it names a program the table encodes, with its
halting run. Completeness starts from it. Soundness keeps the relation `Holds`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
abbrev HonestInput (s : Shape) (x : FullInput s) (w : Spec.Full.Epoch1.Witness s) : Prop :=
  HonestRun H.sup (semanticInstance x.1 x.2) w

end HostObjects

namespace Host

variable (H : Host)

/-- **The error of each challenge of the verifier**, read from the ledger at the wire's span
map: a challenge takes the sum of the errors of its run of rows.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def error (s : Shape) : Router.Slots.Errors (H.wire s) :=
  spanLedgerError (H.schedule s) (H.wire s) (H.wireSpan s)

/-- **The host with the span map `w` of its wire.** Every other field is that of `H`, so only the
error of each challenge changes. -/
def respan (w : ∀ s, SpanMap (H.wire s)) : Host :=
  { H with wireSpan := w }

/-- **A soundness block of the verifier after the commitments.** The verifier runs at the
default route, and each challenge takes its ledger error. -/
abbrev Block (s : Shape) : Type :=
  Full.Block (I := H.Instance s) (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)

/-- **An honest transcript never stops.** No honest input has a transcript without an honest
next view. An empty `HonestView` would make every honest obligation vacuous. -/
theorem not_forall_not_honestView {s : Shape} {x : H.Input s} {w : H.Witness s}
    (hw : H.HonestInput s x w) (p : HostPosition) (t : H.Transcript s) :
    ¬ ∀ v t', ¬ H.HonestView s x w p t v t' := fun h =>
  let ⟨v, t', hv⟩ := H.honestView_exists s x w hw p t
  h v t' hv

end Host

end BinaryJoltQed.Piop.Composition.Full
