import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Interface.Host
import BinaryJoltQed.Piop.Composition.Full.Spine.CycleTable

/-!
# The objects of the full host

The add-on interface states every add-on against `HostObjects`: the relation, the committed
oracles, the routes, the transcript, the draws and what the core certifies. This file builds the
value of the full configuration, `fullHostObjects`.

## Where each field comes from

The full relation and the commitment phase already fix these fields.

* `typing` is `fullTyping`, the typing of the top statements.
* `Bundle` is `committedBundle s`: the input oracle, then the witness message.
* `inputData` is the first component of the committed data.
* `commit` puts the input oracle's data next to `honestMessage` of the honest sheets.
* `decodeWitness` is `extractWith`: the decoded step count and the advice bytes of the message.
* `decodeRun` is `hostDecodeRun` of a decoder of semantic instances.
* `table` is `fullTable s`, the committed table that the shape fixes.

The protocol parts of the top statements, `FullProtocolParts`, supply the routes and the sheets.

No module defines the other fields for a full shape. `HostParts` collects them, with the two
laws of `HostObjects` that are not proved: `decodeRun_length` and `extracts`. The knowledge
soundness theorems of `Full/Spine/HostKnowledgeSound.lean` and `Full/Spine/CoreKnowledgeSound.lean`
take a `HostParts` argument, so both laws are premises of those theorems that their lists of
named premises do not show. `extracts` carries the semantic content: that the certified core
identities, with the add-ons' valid steps, give a halting run of the committed program.

## Main definitions

* `HostParts`: the fields of the full host objects that no module defines yet.
* `fullHostObjects`: the host objects of the full configuration.

## Main results

* `fullHostObjects_bundle`, `fullHostObjects_semantic`: the bundle is `committedBundle s`, and
  the semantic instance is the one of the top statements.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)

/-- **The fields of the full host objects that no module defines yet.** A later package supplies
each one. The full relation and the commitment phase fix the other fields (`fullHostObjects`).

Read the fields in three groups.
* The values threaded through the verifier: `Transcript`, `start` and `Draws`.
* What the core certifies and decodes: `CoreIdentities`, `decodeRun`, `steps`, and the two laws
  `decodeRun_length` and `extracts`.
* The typed values that add-ons hand to the host: `ClosingDraw`, `CycleExport`, `PortAddress`,
  `NativeTrue`, `coverageTerm` and `EncodesRecords`.

Why the laws are fields: `HostObjects` asks for them, and no module proves them yet. They are
named after the laws of `HostObjects`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure HostParts where
  /-- The public transcript so far. The spine must supply it. -/
  Transcript : Shape → Type
  /-- The transcript after the commitments. -/
  start : (s : Shape) → PublicStatement s → Transcript s
  /-- The values that the host exposes to add-ons at each position. The spine must supply them. -/
  Draws : Shape → HostPosition → Type
  /-- The identities that the core of the verifier certifies. The core package must supply
  them. -/
  CoreIdentities : (s : Shape) → PublicStatement s → (committedBundle s).Data → Prop
  /-- The program and run that the committed data encodes, read at the semantic instance. The
  core package must supply it. -/
  decodeRun : (s : Shape) → BitTableInstance s → (committedBundle s).Data → RunView s
  /-- The step count read from the sheets. The extractor returns it with the advice bytes. -/
  steps : (s : Shape) → PublicStatement s × (programBundle s).Data → TraceSheets s → ℕ
  /-- **The decoded run has the decoded step count.** This is the law `decodeRun_length` of
  `HostObjects`. -/
  decodeRun_length : ∀ s (i : PublicStatement s) (d : (committedBundle s).Data),
    (hostDecodeRun (decodeRun s) i d).length = steps s (i, d.1) d.2.1
  /-- **The core closes the relation with the decoded witness.** Suppose the core identities
  hold and every enabled add-on's steps are valid on the decoded run. Then the extracted witness
  is a halting run of the semantic instance. This is the law `extracts` of `HostObjects`.

  Unproved: it is the semantic step from what the core certifies to a halting run of the
  committed program, and no module proves it for any choice of `CoreIdentities`. The knowledge
  soundness theorems of the full host (`fullHost_rbrKnowledgeSound`,
  `fullHost_rbrKnowledgeSound_of_blocks`, `fullRbrKnowledgeSound_of_certificates`,
  `fullHost_rbrKnowledgeSound_of_coreBlocks`, `fullRbrKnowledgeSound_of_coreBlocks`) take a
  `HostParts` argument and so assume this law, although it is not among their named premises: a
  caller must prove it for the `CoreIdentities` that the core blocks certify. It models the
  extraction of a halting run from the checks of `read_body` and the stages after it
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`). -/
  extracts : ∀ s (i : PublicStatement s) (d : (committedBundle s).Data), CoreIdentities s i d →
    (∀ a : Addon, a.enabled s.configuration = true →
      AddonStepValid (Program.committedSupplement fullTyping) a (semanticInstance i d.1)
        (hostDecodeRun (decodeRun s) i d)) →
    Program.CommittedHaltingRun fullTyping (semanticInstance i d.1)
      (extractWith (steps s) (i, d.1) d.2)
  /-- The lane pair and slot multipliers that the add-on closing the gather draws. -/
  ClosingDraw : Shape → Type
  /-- A post-cycle value that the host reads from an add-on. -/
  CycleExport : Shape → Type
  /-- An early port address that the shared port preparation reads. -/
  PortAddress : Shape → Type
  /-- The native openings at a bit point and a cycle point are true on the data. The router
  package must supply it. -/
  NativeTrue : (s : Shape) → (committedBundle s).Data → (Fin wordBits → F128) →
    (Fin s.core.logT → F128) → List F128 → Prop
  /-- The live-record evaluation of an add-on's record classes at a cycle point. The advice
  coverage package must supply it. -/
  coverageTerm : (s : Shape) → PublicStatement s → (committedBundle s).Data → Addon →
    (Fin s.core.logT → F128) → F128
  /-- The honest commitment holds an add-on's records in the declared placement. The placement
  package must supply it. -/
  EncodesRecords : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → Addon → Prop

/-- **The host objects of the full configuration.** The protocol parts `P` give the routes and
the honest sheets. The parts `Q` give the fields that no module defines yet. The rest is fixed.

* The typing is `fullTyping`, and the committed oracles are `committedBundle s`.
* The input oracle's data is the first component of the committed data.
* The honest commitment is that data with the honest message of `P.sheets` and the advice
  bytes `w.2`. So it keeps the input oracle by definition.
* The decoded witness is `extractWith`, the decoded run `hostDecodeRun`.
* The table of `reduce.cycles` is `fullTable s`.

`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
def fullHostObjects (P : FullProtocolParts) (Q : HostParts) : HostObjects where
  typing := fullTyping
  Bundle := committedBundle
  inputData _ d := d.1
  commit s x w := (x.2, honestMessage s (P.sheets s x w) w.2)
  commit_inputData _ _ _ := rfl
  Route := P.Route
  defaultRoute := P.defaultRoute
  honestRoute := P.honestRoute
  Transcript := Q.Transcript
  start := Q.start
  Draws := Q.Draws
  CoreIdentities := Q.CoreIdentities
  decodeRun s := hostDecodeRun (Q.decodeRun s)
  decodeWitness s i d := extractWith (Q.steps s) (i, d.1) d.2
  decodeRun_length := Q.decodeRun_length
  extracts := Q.extracts
  table := fullTable
  ClosingDraw := Q.ClosingDraw
  CycleExport := Q.CycleExport
  PortAddress := Q.PortAddress
  NativeTrue := Q.NativeTrue
  coverageTerm := Q.coverageTerm
  EncodesRecords := Q.EncodesRecords

variable (P : FullProtocolParts) (Q : HostParts)

/-- The committed oracles of the full host are `committedBundle s`, the bundle of the top
statements. -/
theorem fullHostObjects_bundle (s : Shape) :
    (fullHostObjects P Q).Bundle s = committedBundle s :=
  rfl

/-- **The full host reads the instance of the top statements.** Its semantic instance at a
statement and committed data is `semanticInstance` at the input oracle's data. -/
theorem fullHostObjects_semantic (s : Shape) (i : PublicStatement s)
    (d : (committedBundle s).Data) :
    (fullHostObjects P Q).semantic s i d = semanticInstance i d.1 :=
  rfl

/-- **The relation of the full host is the relation of the top statements**, `FullRelation`
at `fullTyping`. -/
theorem fullHostObjects_holds (s : Shape) (x : FullInput s) (w : Spec.Full.Epoch1.Witness s) :
    (fullHostObjects P Q).Holds s x w ↔ FullRelation fullTyping s x w :=
  Iff.rfl

end BinaryJoltQed.Piop.Composition.Full.Spine
