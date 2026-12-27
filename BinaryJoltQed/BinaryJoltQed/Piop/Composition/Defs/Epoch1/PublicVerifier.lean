import BinaryJoltQed.Piop.Composition.Defs.Epoch1.CommonSchedule
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.UnreservedVerifier
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PrefixData

/-!
# The public epoch-1 verifier with one original sheet message

Placement selects the remaining wire and its uniform draws before any interaction. With
no integer reservation the verifier runs `UnreservedVerifier.remaining`. With a
reservation it runs the BitZ front and the reserved reader of `CommonSchedule`. The local
reader uses the actual instance, the supplied policies and the sheets at the head of the
transcript.

## Main definitions

* `rest` is the public wire after the sheet message, and `restUniform` its uniform draws.
* `spec` is the protocol shape: the sheet message, then `rest`.
* `remaining` is the verifier after the sheet message on the selected branch.
* `run` is the whole verifier for a lane cursor of the prime phase, an M record pointer and a
  crossing route.
* `defaultRun` is the whole verifier at the public defaults of the pointer and the route.
  `Defs/Epoch1/Protocol.lean` takes the verifier of the oracle reduction from it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.PublicVerifier

open Interactive Interaction PFunctor Verifier.Transcript
open Spec.Epoch1 (Shape Instance PlacedHeader)
open Commitment (Bundle reader)
open CrossingRegistration
open CrossingRegistration.IntegerHost
open UnreservedVerifier (Route)

variable {s : Shape}

/-- A reserved pointer gives positive capacity even for an idle table. The chosen reader runs
the prime sampler at `cursor`.
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::has_integer_records` -/
def input (on : s.placement.integer ≠ none) (i : Instance s) (cursor : Integer.LaneCursor) :
    PackedInput.Input i :=
  PackedInput.input i (Nat.pos_of_ne_zero fun h => on (i.placed.integer_none_iff.mpr h)) cursor

/-- Align the entire selected reader after mapping its input on the original bundle. -/
def reservedRemaining (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : SheetExtraction.Remaining s (CommonSchedule.reservedSpec s on) :=
  fun i =>
    let k := input on i cursor
    CommonSchedule.align on k ((SparseReport.run k.host π ρ k.seed).mapBundle
      (c' := .base (Bundle s)) k.toStage)

private structure Branch (s : Shape) where
  wire : OracleProtocolSpec
  draws : Choreo.HasUniformChallenges wire
  scripts : Integer.LaneCursor → (ℕ → ℕ) → Route → SheetExtraction.Remaining s wire

private def withoutM (off : s.placement.integer = none) : Branch s :=
  ⟨WireShape.spec s, WireShape.specUniform s, fun _ _ => UnreservedVerifier.remaining off⟩

private def withM (on : s.placement.integer ≠ none) : Branch s :=
  ⟨CommonSchedule.reservedSpec s on, CommonSchedule.reservedUniform s on, reservedRemaining on⟩

open Classical in
private def branch (s : Shape) : Branch s :=
  if off : s.placement.integer = none then withoutM off else withM off

private theorem branch_off (off : s.placement.integer = none) : branch s = withoutM off := by
  rw [branch, dite_eq_left off]

private theorem branch_on (on : s.placement.integer ≠ none) : branch s = withM on := by
  rw [branch, dite_eq_right on]

/-- The public schedule after the first message is independent of both policies and of the
lane cursor. -/
def rest (s : Shape) : OracleProtocolSpec := (branch s).wire

@[reducible] instance restUniform (s : Shape) : Choreo.HasUniformChallenges (rest s) :=
  (branch s).draws

/-- The protocol shape: the sheet message, then the public wire of the selected branch. -/
abbrev spec (s : Shape) := SheetExtraction.withSheetsSpec s (rest s)

/-- The verifier after the sheet message on the selected branch. -/
def remaining (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : Route) :
    SheetExtraction.Remaining s (rest s) :=
  (branch s).scripts cursor π ρ

/-- Attach all sheets once, before either the empty-front guard or the BitZ front.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def run (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : Route) :
    Choreo.OracleScript (Instance s) .empty Unit .empty (spec s) s.Sheets Unit :=
  SheetExtraction.withSheets (remaining cursor π ρ)

/-- The public defaults carry no assertion about the record pointers. -/
def defaultRun (cursor : Integer.LaneCursor) :
    Choreo.OracleScript (Instance s) .empty Unit .empty (spec s) s.Sheets Unit :=
  run cursor (fun _ => 0) UnreservedVerifier.zeroRoute

end BinaryJoltQed.Piop.Composition.Epoch1.PublicVerifier
