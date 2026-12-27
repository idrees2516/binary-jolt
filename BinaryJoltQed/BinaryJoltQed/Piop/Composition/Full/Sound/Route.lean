import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Sound
import BinaryJoltQed.Piop.Composition.Full.Sound.PlainFirstMessage

/-!
# The record pointers, the prime bound and the shapes of the plain results

`parts_knowledgeSound_of_epoch1` reaches the parts' verifier at a plain shape from the epoch-1
theorem. Three restrictions of that theorem separate it from the full statement
`FullRbrKnowledgeSound`. This file says what each one restricts, and removes what it can.

## The record pointers `π` and the crossing route `ρ`

The epoch-1 script `PublicVerifier.run cursor π ρ` takes the M record pointers `π` and the
crossing route `ρ` as parameters, besides the lane cursor `cursor` at which the prime sampler
starts. Rust's verifier takes neither `π` nor `ρ`: `verify_body` reads the checked inputs and the
proof stream only (`crates/binary-jolt-verifier/src/verifier.rs:87-93`). Only the prover computes
them, from the records it commits
(`crates/binary-jolt-prover/src/bitz/bridge/committed.rs::unified_pointers`;
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles`). The epoch-1 verifier
`binaryJolt` fixes them at the public defaults, `π = 0` and `zeroRoute`.

So `π` is not a quantity that the full statement quantifies over. `FullRbrKnowledgeSound`
quantifies over shapes; its verifier runs at the parts' `defaultRoute`. Parts whose batches at
`defaultRoute` are today's script at `π` and `ρ` (the premise `pull`) fix the two values. The
plain parts are free to fix any values, so the epoch-1 theorem must hold at all of them.

`Epoch1.Soundness.rbrKnowledgeSound` holds only at the defaults. Without an M reservation its
proof `unreserved_knowledge_sound` already holds at every `π` and `ρ`. With one, the proof takes
the certificate `ReservedIdentities on cursor π ρ`, and `Epoch1.Soundness.reservedIdentities` builds
it only at the defaults, although every certificate that it combines holds at every `π` and `ρ`.
`reservedIdentities_route` builds it at every `π` and `ρ`, and `epoch1_knowledgeSound_route` is
the epoch-1 theorem at every `π` and `ρ`. `parts_knowledgeSound_route` then reaches the parts'
verifier at whatever values the parts fix.

## The prime count bound

`Integer.PublishedPrimeCountBound` is an unproved premise about the density of primes in the
sampling intervals of the BitZ front. Only the arithmetic certificate of the reserved branch
uses it. `epoch1_knowledgeSound_route` asks for it only when the placement reserves an M table.

## The shapes

The epoch-1 theorem holds at every epoch-1 shape. It has no admission premise, and the mask
premise of `Epoch1.BinaryJoltRbrKnowledgeSound` only limits the shapes it quantifies over. The
plain results hold at every plain full shape, with no `SupportedShape` premise and no
`PlanLayoutAdmitted` premise. `FullRbrKnowledgeSound` takes both as premises, so at a plain shape
they restrict nothing that the plain results need:

* a plain shape is supported by every set of flags (`supportedShape_of_plain`);
* the plain results never use `PlanLayoutAdmitted`, so they cover the admitted shapes and others.

Conversely, a shape that the flags with every feature off support is plain once each record entry
belongs to an enabled family (`plainShape_of_enabled`). Admission enters only through the
statement map `toEpoch1`: a map onto epoch-1 instances exists only when the shape's core has one.
The results take `toEpoch1` as a parameter.

The plain results prove the relation read along `toEpoch1`, not `FullRelation fullTyping s`. At a
plain shape the two agree on the statements that come from an epoch-1 instance
(`FullProtocolParts.relation_and_total_shapeOf`).

## Main results

* `reservedIdentities_route`, `epoch1_knowledgeSound_route`: the epoch-1 theorem at every `π` and
  `ρ`.
* `parts_knowledgeSound_route`: the parts' verifier at a plain shape, at any `π` and `ρ`.
* `supportedShape_of_plain`, `plainShape_of_enabled`: the two scopes of shapes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open scoped ENNReal
open Spec.Full.Epoch1 (Shape)
open Spec.Epoch1 (HaltingSailRun)
open Schedule
open BinaryJoltQed.Piop.Composition.Epoch1
open Transport (afterFirst)

/-- **The reserved certificate at every record pointer and crossing route.** On a placement that
reserves an M table, the reserved reader at `π` and `ρ` tests the whole identities relation.
`Epoch1.Soundness.reservedIdentities` is the case of the public defaults: the certificates it
combines hold at every `π` and `ρ`. The premise `primeCount` prices a bad prime in the BitZ front.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem reservedIdentities_route {core : Spec.Epoch1.Shape}
    (primeCount : Integer.PublishedPrimeCountBound) (on : core.placement.integer ≠ none)
    (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) :
    ReservedExtraction.ReservedIdentities on cursor π ρ :=
  ReservedExtraction.identities_of_blocks (ReservedExtraction.reading_nonempty on cursor π)
    (fun i d => (ReservedExtraction.BatchPoly.batch_facts_checked on cursor π ρ i d).weaken And.left
      fun _ _ h => h)
    (fun i d => (ReservedExtraction.pointer_parity_checked on cursor π ρ i d).weaken
      (fun h r => (h r).1) fun _ _ ok => ok)
    (fun i d => (ReservedExtraction.pointer_parity_checked on cursor π ρ i d).weaken
      (fun h r => (h r).2) fun _ _ ok => ok)
    (fun i d => ReservedExtraction.membership_checked on cursor π ρ i d)
    (fun i d => ReservedExtraction.SparseBlock.sparse_checked on cursor π ρ i d)
    (fun i d => ReservedExtraction.FrontBlock.arithmetic_checked primeCount on cursor π ρ i d)
    (ReservedNative.nativeBlock_of_blocks
      (fun i d chunks => ReservedNative.OuterBlock.outer_checked on cursor π ρ i d chunks)
      (fun i d => (ReservedExtraction.BatchPoly.batch_facts_checked on cursor π ρ i d).weaken
        And.left fun _ _ h => h)
      (fun i d => (ReservedExtraction.BatchPoly.batch_facts_checked on cursor π ρ i d).weaken
        And.right fun _ _ h => h)
      (fun i d _ lanes chunks _ => ReservedNative.SlotAssembly.slot_cycle_checked i d on cursor π ρ
        lanes chunks)
      (fun i d _ _ chunks _ slots lanes => ReservedNative.MemoryReport.memory_checked on cursor π ρ
        i d chunks lanes slots))

/-- **Epoch-1 knowledge soundness at every record pointer and crossing route.** The epoch-1
script `PublicVerifier.run cursor π ρ` is round-by-round knowledge sound for halting Sail runs at
the node errors `binaryJoltNodeError core`, for every `π` and `ρ`. The prime count bound is needed
only when the placement reserves an M table. `Epoch1.Soundness.rbrKnowledgeSound` is the case
`π = 0`, `ρ = zeroRoute`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem epoch1_knowledgeSound_route {core : Spec.Epoch1.Shape}
    (primeCount : core.placement.integer ≠ none → Integer.PublishedPrimeCountBound)
    (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) :
    (Choreo.oracleVerifier (PublicVerifier.run (s := core) cursor π ρ)).rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True)
      (Epoch1.binaryJoltNodeError core) := by
  by_cases off : core.placement.integer = none
  · exact Soundness.unreserved_knowledge_sound off cursor π ρ
  · exact ReservedExtraction.reserved_knowledge_sound off cursor π ρ
      (reservedIdentities_route (primeCount off) off cursor π ρ)

variable {s : Shape} (toEpoch1 : PublicStatement s → Spec.Epoch1.Instance s.core)

/-- **Knowledge soundness of the parts' verifier at any record pointer and crossing route.**
Take parts whose carried value at the plain shape `s` is `Unit` (`hσ`), and whose batches at the
default route are today's script at `π` and `ρ` read along `toEpoch1` (`pull`). If
`P.nodeError s` dominates the epoch-1 price `PathBudget.atNode` of the compressed ledger after the
witness message (`dominates`), the parts' verifier is round-by-round knowledge sound for halting
Sail runs of `toEpoch1 x`, at `P.nodeError s`. The prime count bound is needed only when the core
reserves an M table.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem parts_knowledgeSound_route (plain : PlainShape s) (P : FullProtocolParts)
    (hσ : P.Carried s = Unit) {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    {ρ : UnreservedVerifier.Route}
    (pull : HEq ((P.batches s).comap fun x => (P.defaultRoute s, x))
      ((todayBatches s cursor π ρ).comap toEpoch1))
    (primeCount : s.core.placement.integer ≠ none → Integer.PublishedPrimeCountBound)
    (dominates : ∀ (c : ChallengeNode oracleRoles (P.wire s))
      (c' : ChallengeNode oracleRoles (PublicVerifier.rest s.core)), HEq c c' →
        PathBudget.atNode (PublicVerifier.restUniform s.core).uniform (compressedNodes s.core) c'
          ≤ P.nodeError s (afterFirst _ _ c)) :
    (P.reduction s).verifier.rbrKnowledgeSoundness
      (WitIn := fun _ => Spec.Full.Epoch1.Witness s) (W := fun _ _ => Unit)
      (fun x w => HaltingSailRun (toEpoch1 x.1) w.1) (fun _ _ _ (_ : Unit) => True)
      (P.nodeError s) :=
  parts_knowledgeSound toEpoch1 cursor π ρ plain P hσ pull
    (epoch1_knowledgeSound_route primeCount cursor π ρ)
    dominates

/-- **A plain shape is supported by every set of flags.** It uses no committed program, no
advice and no add-on beyond M and Zicclsm, so no flag needs to cover it.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
theorem supportedShape_of_plain (plain : PlainShape s) (f : SupportFlags) :
    SupportedShape f s := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.symm.trans plain.publicProgram) (by decide)
  · rw [plain.noAdvice] at h
    exact absurd h Bool.false_ne_true
  · exact absurd (plain.zbc.symm.trans h) Bool.false_ne_true
  · exact absurd (plain.xgf128.symm.trans h) Bool.false_ne_true
  · exact absurd (plain.xkeccak.symm.trans h) Bool.false_ne_true
  · exact absurd (plain.xbigint.symm.trans h) Bool.false_ne_true

/-- **A shape supported with every feature off is plain**, once each record entry belongs to an
enabled family. The flags force a public program, no advice and the four add-ons off.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
theorem plainShape_of_enabled
    (supported : SupportedShape ⟨false, false, false, false, false, false⟩ s)
    (enabled : s.core.records.enabled s.configuration = true) : PlainShape s where
  zbc := Bool.eq_false_iff.2 fun h => Bool.false_ne_true (supported.2.2.1 h)
  xgf128 := Bool.eq_false_iff.2 fun h => Bool.false_ne_true (supported.2.2.2.1 h)
  xkeccak := Bool.eq_false_iff.2 fun h => Bool.false_ne_true (supported.2.2.2.2.1 h)
  xbigint := Bool.eq_false_iff.2 fun h => Bool.false_ne_true (supported.2.2.2.2.2 h)
  enabled := enabled
  publicProgram := by
    cases mode : s.program.mode
    · rfl
    · exact absurd (supported.1 mode) Bool.false_ne_true
  noAdvice := Option.not_isSome_iff_eq_none.1 fun h => Bool.false_ne_true (supported.2.1 h)

end BinaryJoltQed.Piop.Composition.Full
