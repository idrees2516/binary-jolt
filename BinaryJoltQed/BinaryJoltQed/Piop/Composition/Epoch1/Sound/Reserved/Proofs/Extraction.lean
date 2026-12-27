import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Path.Reserved
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Obligations
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ExtractionRate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment

/-!
# Extraction on the reserved wire

The certificates of `Sound/Reserved/Obligations.lean` combine into one certificate for the whole
relation. Moved to the public wire, that certificate gives round-by-round soundness of the
remaining verifier at the price of `reservedNodes s`. `SheetExtraction.extract_run` then
extracts a halting Sail run from the sheet message. `PathBound.nodeError_of_on` identifies its
node errors with `binaryJoltNodeError s`.

## Main results

* `clause_of_identities` checks that `ReservedClause` is the integer clause of the relation.
* `identities_of_blocks` assembles the integer and native certificates.
* `reserved_remaining_sound` gives soundness of the remaining verifier on the reserved branch.
* `reserved_extract_run` is the analogue of `ExtractionRate.extract_run` for the reserved wire.
* `reserved_knowledge_sound` gives round-by-round knowledge soundness on the reserved branch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open scoped ENNReal
open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance HaltingSailRun)
open Spec (IntegerPlacement)
open Constraints.Run.Epoch1 (stepsOfSheets)
open Commitment (Bundle)
open CrossingRegistration
open Router.Slots (Checked Errors)
open Integer.Bridge (BridgeView)
open SheetExtraction (selectedRows)
open UnreservedVerifier (Route)
local notation "identitiesRelation" => SheetExtraction.identitiesRelation
open private PublicVerifier.branch_eval from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment
open private PublicVerifier.branch_on from
  BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier

variable {s : Shape} (on : s.placement.integer ≠ none)

/-- The reservation of `reservation on` is the placement's reservation. -/
theorem reservation_eq : s.placement.integer = some (reservation on) :=
  (Option.some_get _).symm

/-- **`ReservedClause` is the integer clause of the relation.** On the reserved branch, the
relation implies `ReservedClause` at the placement's reservation. The proof uses the last
conjunct of the relation without change. The two clauses therefore have the same text. -/
theorem clause_of_identities {i : Instance s} {sheets : s.Sheets}
    (holds : identitiesRelation i sheets) : ReservedClause i sheets (reservation on) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, integer⟩ := holds
  have reserved : i.frame.placement.integer = some (reservation on) := reservation_eq on
  revert integer
  split
  · next m same =>
    obtain rfl : m = reservation on := Option.some.inj (same.symm.trans reserved)
    exact id
  · next same => exact absurd (same.symm.trans reserved) (by simp)

/-- A reading on which the five tested parts hold witnesses the integer clause. -/
theorem clause_of_reading {i : Instance s} {sheets : s.Sheets} {m : IntegerPlacement}
    {O : OracleBundle} {v : BridgeView O} (r : IntegerReading i sheets m v)
    (arithmetic : r.Arithmetic) (sparse : r.Sparse) (pointers : r.Pointers) (parity : r.Parity)
    (membership : r.Membership) : ReservedClause i sheets m := by
  obtain ⟨input, sparse⟩ := sparse
  unfold ReservedClause
  exact ⟨O, v, r.data, r.witness, input, r.logT, r.widths, r.configuration, r.rows,
    r.sheetsLog, r.cells, r.counts, r.capacities, arithmetic, sparse, r.ranks, r.digits,
    pointers, parity, membership, r.spans⟩

variable {on} {cursor : Integer.LaneCursor} {π : ℕ → ℕ} {ρ : Route}

/-- Two certificates with the same reader and price give one for the conjunction. When the
first part holds, the second certificate applies. Otherwise the first does. -/
theorem block_and {first second : Instance s → s.Sheets → Prop}
    (hf : Block on cursor π ρ first) (hs : Block on cursor π ρ second) :
    Block on cursor π ρ fun i sheets => first i sheets ∧ second i sheets := by
  intro i d
  by_cases holds : first i d.2
  · exact (hs i d).weaken (fun h => ⟨holds, h⟩) fun _ _ h => h
  · exact (hf i d).weaken (fun h => (holds h).elim) fun _ _ h => h

/-- A certificate for a stronger initial test is one for a weaker test. -/
theorem block_mono {strong weak : Instance s → s.Sheets → Prop}
    (implies : ∀ i sheets, strong i sheets → weak i sheets) (cert : Block on cursor π ρ strong) :
    Block on cursor π ρ weak :=
  fun i d => (cert i d).weaken (implies i d.2) fun _ _ h => h

/-- **Assembly of the reserved certificates.** The one-hot chunk certificate, the five integer
certificates and the native certificate give a certificate for the whole relation.

The premise `readings` supplies a reading that agrees with the reader, for every instance and
sheets. Without it, the five universal tests would hold vacuously. The premise `chunks` is the
reduction block of `ReservedNative`. The membership, sparse and arithmetic certificates assume
its conclusion. The sparse and arithmetic certificates also assume the pointer digits and class
membership.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem identities_of_blocks (readings : ∀ i sheets, Nonempty (ReaderReading on cursor π i sheets))
    (chunks : Block on cursor π ρ Obligations.ChunksHold)
    (pointers : PointerBlock on cursor π ρ) (parity : ParityBlock on cursor π ρ)
    (membership : MembershipBlock on cursor π ρ) (sparse : SparseBlock on cursor π ρ)
    (arithmetic : ArithmeticBlock on cursor π ρ) (native : NativeBlock on cursor π ρ) :
    ReservedIdentities on cursor π ρ := by
  have integer : Block on cursor π ρ fun i sheets => ReservedClause i sheets (reservation on) := by
    refine block_mono ?_ (block_and chunks (block_and pointers (block_and parity
      (block_and membership (block_and sparse arithmetic)))))
    rintro i sheets ⟨c, p, q, m, b, a⟩
    obtain ⟨r⟩ := readings i sheets
    exact clause_of_reading r.1 (a c p (m c) r) (b c p (m c) r) (p r) (q r) (m c r)
  exact block_mono (fun _ _ h => h.2 h.1) (block_and integer native)

variable (on cursor π ρ)

/-- On the reserved branch the remaining verifier evaluates the reserved reader on the moved
transcript. -/
theorem remaining_eval (i : Instance s) (data : (Bundle s).Data)
    (t : OracleTranscript (PublicVerifier.rest s)) :
    (PublicVerifier.remaining cursor π ρ i).eval data t =
      (PublicVerifier.reservedRemaining on cursor π ρ i).eval data
        (GroupedSlots.pull (PublicVerifier.rest_on on) t) :=
  PublicVerifier.branch_eval (PublicVerifier.branch_on on) cursor π ρ i data t

/-- Moving a lookup of ledger rows across an equality of wires gives the same lookup. The
uniform draws on the two sides need no relation, because positions count challenges. -/
theorem along_atNode {p q : OracleProtocolSpec} (same : p = q) (u : Choreo.UniformChallenges p)
    (v : Choreo.UniformChallenges q) (nodes : List Ledger.Epoch1.Node) :
    BudgetSlots.along same (PathBudget.atNode v nodes) = PathBudget.atNode u nodes := by
  subst same
  exact (PathBudget.uniform_independent v u nodes).2

/-- Moving `reservedRate` to the public wire gives the lookup in `reservedNodes s`. -/
theorem along_reservedRate :
    BudgetSlots.along (PublicVerifier.rest_on on) (reservedRate on) =
      PathBudget.atNode (PublicVerifier.restUniform s).uniform (reservedNodes s) :=
  along_atNode _ _ _ _

/-- A certificate on the reserved wire is a certificate for the remaining verifier, priced by
the lookup in `reservedNodes s` along the public wire. -/
theorem checked_remaining (cert : ReservedIdentities on cursor π ρ) (i : Instance s)
    (d : (Bundle s).Data) :
    Checked (PublicVerifier.remaining cursor π ρ i) d (identitiesRelation i d.2) (fun _ _ => True)
      (PathBudget.atNode (PublicVerifier.restUniform s).uniform (reservedNodes s)) := by
  have moved := ExtractionRate.checked_transport (PublicVerifier.rest_on on)
    (PublicVerifier.restUniform s) (CommonSchedule.reservedUniform s on)
    (PublicVerifier.remaining cursor π ρ i) (PublicVerifier.reservedRemaining on cursor π ρ i) d
    (fun t => remaining_eval on cursor π ρ i d t) (cert i d)
  rwa [along_reservedRate] at moved

/-- **Soundness of the remaining verifier on the reserved branch.** Given the certificate for
the whole relation, the verifier after the sheet message is round-by-round sound. Its input
language is the relation on the sheets. Each node error is the row of `reservedNodes s` at
the position of the challenge.

The premise `cert` is the certificate of `identities_of_blocks`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem reserved_remaining_sound (cert : ReservedIdentities on cursor π ρ) :
    (Choreo.oracleVerifier (PublicVerifier.remaining (s := s) cursor π ρ)).rbrSoundness
      {input | identitiesRelation input.1 input.2.2} Set.univ
      (PathBudget.atNode (PublicVerifier.restUniform s).uniform (reservedNodes s)) := by
  rw [Choreo.rbrSoundness_iff_uniformDraw]
  refine Router.Slots.Checked.sound (s := PublicVerifier.remaining cursor π ρ) ?_
  intro i d
  exact checked_remaining on cursor π ρ cert i d

/-- **Extraction of a halting Sail run on the reserved branch.** Some knowledge state function
of the whole verifier is locally bounded by `binaryJoltNodeError s`. Its extractor decodes a
step count from the sheet message.

Read the conclusion as in `ExtractionRate.extract_run`. The extractor reads the first message
even on a rejected transcript. The step count it returns need not then witness a halting run.
The premise `cert` is the certificate of `identities_of_blocks`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem reserved_extract_run (cert : ReservedIdentities on cursor π ρ) :
    ∃ state : (Choreo.oracleVerifier
        (PublicVerifier.run (s := s) cursor π ρ)).KnowledgeStateFunction
        (fun input steps => HaltingSailRun input.1 steps) (fun _ _ _ (_ : Unit) => True),
      state.LocallyBounded ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩
        (binaryJoltNodeError s) ∧
      ∀ input tr, state.extractAlong input tr () =
        some (stepsOfSheets input.1.frame input.1.source (selectedRows input.1) tr.1) := by
  rw [PathBound.nodeError_of_on on]
  exact SheetExtraction.extract_run (PublicVerifier.remaining cursor π ρ)
    (PathBudget.atNode (PublicVerifier.restUniform s).uniform (reservedNodes s))
    (reserved_remaining_sound on cursor π ρ cert)

/-- **Knowledge soundness on the reserved branch.** Given the certificate for the whole
relation, the whole verifier is round-by-round knowledge sound against Sail. The node errors
are `binaryJoltNodeError s`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem reserved_knowledge_sound (cert : ReservedIdentities on cursor π ρ) :
    (Choreo.oracleVerifier (PublicVerifier.run (s := s) cursor π ρ)).rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True)
      (binaryJoltNodeError s) := by
  obtain ⟨state, bounded, _⟩ := reserved_extract_run on cursor π ρ cert
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw,
    OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded]
  exact ⟨state, bounded⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
