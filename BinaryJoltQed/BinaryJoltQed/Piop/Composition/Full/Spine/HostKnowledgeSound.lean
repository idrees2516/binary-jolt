import BinaryJoltQed.Piop.Composition.Full.Interface.Examples
import BinaryJoltQed.Piop.Composition.Full.Spine.Host

/-!
# Knowledge soundness of the full verifier from a claim certificate

The soundness blocks of the full host combine into one claim certificate on the verifier after
the commitments (`certify_all`). This file turns such a certificate into round-by-round
knowledge soundness of the whole verifier: the witness message, then the verifier after it.

Take a claim `Ids` on the statement and the committed data. Suppose the verifier after the
message rejects data breaking `Ids`, except after a bad challenge, at the ledger error of each
challenge. Suppose also that `Ids` makes the decoded witness, the step count and the advice
bytes of the message, a witness of the relation. Then the whole verifier is round-by-round
knowledge sound for the relation. The message draws no challenge, so it costs no error, and
each later challenge keeps its ledger error. The extractor reads the witness off the message.

## Main results

* `rbrKnowledgeSound_of_certificate`: the step for any verifier after the witness message.
* `fullHost_rbrKnowledgeSound`: the step at the full host, for the verifier of the top
  statements and `FullRelation`.
* `fullHost_rbrKnowledgeSound_of_blocks`: the same from a chain of core blocks and the add-ons'
  blocks, through `certify_all` and `extracts_of_identities`.
* `fullRbrKnowledgeSound_of_certificates`: `FullRbrKnowledgeSound` from a certificate at every
  supported shape that passes header admission and the plan checks (`PlanLayoutAdmitted`),
  including such shapes that release admission rejects.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape slotSpanLogBits)
open Schedule (Addon)

/-- **Knowledge soundness from a claim certificate, after the witness message.** Take a verifier
`remaining` that runs after the witness message, with error `price` at each challenge. Suppose
`cert` certifies the claim `Ids` on it. Suppose `holds` says that `Ids` makes the decoded
witness, `extractWith steps`, a witness of `Relation`. Then the whole verifier,
`withMessage remaining`, is round-by-round knowledge sound for `Relation`. The message costs no
error, and each later challenge keeps its error `price`.

The certificate reads the committed data as the input oracle's data and the message, which is
how the verifier reads them after the message.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
theorem rbrKnowledgeSound_of_certificate {Stmt : Type} {In : OracleBundle} {s : Shape}
    {rest : OracleProtocolSpec} [Choreo.HasUniformChallenges rest]
    (remaining : AfterMessage Stmt In s rest) (price : ChallengeNode oracleRoles rest → ENNReal)
    {Ids : Stmt →
      (In.sum (OracleBundle.of (WitnessMessage s) (messageInterface s))).Data → Prop}
    (cert : ClaimCertificate remaining price Ids)
    (Relation : Stmt × In.Data → Spec.Full.Epoch1.Witness s → Prop)
    (steps : Stmt × In.Data → TraceSheets s → ℕ)
    (holds : ∀ i d, Ids i d → Relation (i, d.1) (extractWith steps (i, d.1) d.2)) :
    (Choreo.oracleVerifier (withMessage remaining)).rbrKnowledgeSoundness Relation
      (fun _ _ _ (_ : Unit) => True) (withMessageError s price) := by
  have sound : (Choreo.oracleVerifier remaining).rbrSoundness
      {input | Ids input.1 (input.2.1, input.2.2)} Set.univ price := by
    rw [Choreo.rbrSoundness_iff_uniformDraw]
    exact Router.Slots.Checked.sound fun i d => cert i d
  obtain ⟨state, bounded, _⟩ := extract_witness remaining price
    (Identities := fun x message => Ids x.1 (x.2, message)) sound Relation steps
    fun x message h => holds x.1 (x.2, message) h
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded]
  exact ⟨state, bounded⟩

namespace Spine

variable (P : FullProtocolParts) (Q : HostParts)
  (slotEvents : Shape → ExchangePosition → List Ledger.Full.Event)
  (slotEvents_infix : ∀ s p, slotEvents s p <:+: (P.ledger s).schedule)
  (decode : (s : Shape) → PublicStatement s → List StageMoves → Q.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → Q.Draws s p)
  (batches_routeFree : ∀ s, (P.batches s).RouteFree)
  (extensions_routeFree : ∀ s st, (P.extensions s st).RouteFree)

/-- **Knowledge soundness of the full verifier at a shape, from a claim certificate.** Let `H` be
the full host. Suppose `cert` certifies the claim `Ids` on the host's verifier after the
commitments, at the default route and the ledger error of each challenge at the parts' span
map. Suppose `holds` says
that `Ids` makes the decoded witness a witness of the host's relation. Then the verifier of the
top statements is round-by-round knowledge sound for `FullRelation` at the shape, with the node
errors `P.nodeError s`. This is the statement of `FullRbrKnowledgeSound` at one shape.

The host's verifier is the verifier of the top statements after the witness message
(`fullHost_verifier`), and its errors are theirs (`fullHost_error`).

The statement is at one shape, but forming the host `H` needs the global section arguments:
`slotEvents_infix` (the slot events are a contiguous part of the ledger schedule), and both
route laws `batches_routeFree` and `extensions_routeFree`, at every shape and, for the
extensions, every stage. `Q : HostParts` carries two unproved laws at every shape, input and
data: the step-count law `decodeRun_length` and the extraction law `extracts`. Both are needed
to form `H`, even though the last step here uses `holds` directly and not `extracts`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem fullHost_rbrKnowledgeSound (s : Shape) {Ids : PublicStatement s →
      ((fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
        extensions_routeFree).Bundle s).Data → Prop}
    (cert : ClaimCertificate
      (fun i => (fullHost P Q slotEvents slotEvents_infix decode expose
        batches_routeFree extensions_routeFree).remaining s
          ((fullHost P Q slotEvents slotEvents_infix decode expose
            batches_routeFree extensions_routeFree).defaultRoute s) i)
      ((fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
        extensions_routeFree).error s) Ids)
    (holds : ∀ i d, Ids i d →
      (fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
        extensions_routeFree).Holds s
        (i, (fullHost P Q slotEvents slotEvents_infix decode expose
          batches_routeFree extensions_routeFree).inputData s d)
        ((fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
          extensions_routeFree).decodeWitness s i d)) :
    (P.reduction s).verifier.rbrKnowledgeSoundness (FullRelation fullTyping s)
      (fun _ _ _ (_ : Unit) => True) (P.nodeError s) :=
  rbrKnowledgeSound_of_certificate (P.remainingAt s (P.defaultRoute s))
    (spanLedgerError (P.ledger s).schedule (P.wire s) (P.wireSpan s)) cert
    (FullRelation fullTyping s) (Q.steps s) holds

/-- **Knowledge soundness of the full verifier at a shape, from soundness blocks.** Let `H` be
the full host. Take a chain of core blocks `base` whose claims give the core identities
(`core`), and a list `l` of proved add-ons that covers every add-on enabled at `s` (`covers`),
whose premises follow from the claims before them (`follow`). Then the verifier of the top
statements is round-by-round knowledge sound for `FullRelation` at `s`, with the node errors
`P.nodeError s`.

`certify_all` combines the blocks into one certificate. `extracts_of_identities` turns the core
identities and the add-ons' identities into the relation. The premise `bound` is the published
lower bound on the number of primes in each sampling interval, which the Xbigint blocks use.

The statement is at one shape, but the section arguments `slotEvents_infix`,
`batches_routeFree` and `extensions_routeFree` are asked at every shape, and `Q` carries the
unproved laws `decodeRun_length` and `extracts` at every shape, input and data.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullHost_rbrKnowledgeSound_of_blocks {support : SupportFlags}
    (bound : Integer.PublishedPrimeCountBound) {s : Shape} (hs : SupportedShape support s)
    (base : List ((fullHost P Q slotEvents slotEvents_infix decode expose
      batches_routeFree extensions_routeFree).Block s))
    (hbase : BlockChain base)
    (core : ∀ i d, AllHold base i d → Q.CoreIdentities s i d)
    (l : List (ProvedExtension (fullHost P Q slotEvents slotEvents_infix decode expose
      batches_routeFree extensions_routeFree) support))
    (follow : PremisesFollow s base l)
    (covers : ∀ a : Addon, a.enabled s.configuration = true →
      ∃ e ∈ l.map (·.slots), e.semantics.addon = a) :
    (P.reduction s).verifier.rbrKnowledgeSoundness (FullRelation fullTyping s)
      (fun _ _ _ (_ : Unit) => True) (P.nodeError s) :=
  fullHost_rbrKnowledgeSound P Q slotEvents slotEvents_infix decode expose
    batches_routeFree extensions_routeFree s (certify_all bound hs base hbase l follow)
    fun i d h => extracts_of_identities (l.map (·.slots)) i d covers (core i d h.1)
      fun _ he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        exact h.2 q hq

/-- **`FullRbrKnowledgeSound` from a certificate at every supported shape.** Suppose that at
every supported shape that passes header admission and the plan checks, some claim `Ids` has a
certificate on the full host's verifier after the commitments and makes the decoded witness a
witness of the relation. Then the full protocol is round-by-round knowledge sound for
`FullRelation` at the node errors `P.nodeError`.

The full host asks no pricing of the wire, so the statement asks nothing at the shapes that
admission rejects, where the pricing may fail.

The premise `certified` is guarded by the plan checks (`PlanLayoutAdmitted`) only, not by
release admission, which `FullRbrKnowledgeSound` also passes but this proof discards. So a
certificate is needed at plan-admitted shapes that Rust's release policy never admits
(`exists_planLayoutAdmitted_not_releaseSizes`). The section arguments `slotEvents_infix`,
`batches_routeFree` and `extensions_routeFree` are asked at every shape with no guard, and `Q`
carries two unproved laws at every shape, input and data: the step-count law `decodeRun_length`
and the extraction law `extracts`. The admission guard in the conclusion (`FullRbrKnowledgeSound`)
narrows none of these.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify`,
`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit_row` -/
theorem fullRbrKnowledgeSound_of_certificates {support : SupportFlags}
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (certified : ∀ s, SupportedShape support s →
      s.PlanLayoutAdmitted mirrors slotSpanLogBits →
      ∃ Ids : PublicStatement s → (committedBundle s).Data → Prop,
        ClaimCertificate
          (fun i => (fullHost P Q slotEvents slotEvents_infix decode expose
            batches_routeFree extensions_routeFree).remaining s (P.defaultRoute s) i)
          ((fullHost P Q slotEvents slotEvents_infix decode expose
            batches_routeFree extensions_routeFree).error s) Ids ∧
        ∀ i d, Ids i d →
          FullRelation fullTyping s (i, d.1) (extractWith (Q.steps s) (i, d.1) d.2)) :
    FullRbrKnowledgeSound P mirrors support := fun s hs admitted _ =>
  let ⟨_, cert, holds⟩ := certified s hs admitted
  fullHost_rbrKnowledgeSound P Q slotEvents slotEvents_infix decode expose
    batches_routeFree extensions_routeFree s cert holds

end Spine

end BinaryJoltQed.Piop.Composition.Full
