import BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Ledger

/-!
# The full verifier on plain shapes is today's verifier

A plain shape has add-on mask 0 to 3, a public program and no advice (`PlainShape`). Today's
epoch-1 verifier (`PublicVerifier.remaining`) covers exactly these shapes. This file shows that
the full verifier of `Schedule/Compose.lean` agrees with it there, for any extensions.

## The host batches of a plain shape

Today's reader runs every host batch in one script per branch: with an M reservation the BitZ
front and the reserved reader, without one the outer batch and the slot exchange. `plainHost`
therefore gives every host stage the empty step and runs today's whole script as the closing
script. It honours the table's order only because a plain shape runs no extension stage.
`Schedule/Unreserved.lean` splits today's reader without an M reservation by stage.

The body reads only the full shape, and the closing script only today's shape. So the theorems
below hold for any plain full shape `s` and any epoch-1 shape `core`. At `shapeOf core placement
plan` the two are linked, and `Schedule/Embedding.lean` states parity there.

## Why the agreement is propositional

The full wire is the body's wire applied to today's wire. The body is the empty step only after
each condition is evaluated at the shape, and the shape is a variable. So the two wires are equal
as a theorem, not by unfolding, and the two verifiers agree up to that equality (`HEq`).

## Main definitions

* `SheetBundle`: the committed oracles that today's verifier reads after the sheet message.
* `plainHost`: today's verifier as host batches.

## Main results

* `fullStep_of_plain`: on a plain shape the body of the full verifier is the empty step.
* `fullWire_of_plain`: the full wire is today's wire.
* `fullRemaining_of_plain`: the full verifier is today's verifier.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Composition.Epoch1

/-- **The committed oracles of today's verifier after the sheet message**: the sheets of the
shape, behind an empty input bundle.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
abbrev SheetBundle (s : Spec.Epoch1.Shape) : OracleBundle :=
  .sum .empty (OracleBundle.of s.Sheets (SheetExtraction.sheetInterface s))

/-- **Today's verifier as host batches.** Every host stage is the empty step. The closing script
is the whole of today's verifier after the sheet message. The record pointers `π` and the
crossing route `ρ` are those of `PublicVerifier.remaining`; the public verifier uses zero for
both.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def plainHost (core : Spec.Epoch1.Shape) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) :
    HostBatches (Spec.Epoch1.Instance core) (SheetBundle core) Unit where
  start _ := ()
  bytecode := .plain Step.pass
  step _ := Step.pass
  closeWire := PublicVerifier.rest core
  closeUniform := PublicVerifier.restUniform core
  close i _ := PublicVerifier.remaining cursor π ρ i

variable {s : Shape} (plain : PlainShape s) {core : Spec.Epoch1.Shape} (facts : DerivedFacts)
  (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route)
  (ext : Extensions (Spec.Epoch1.Instance core) (SheetBundle core) Unit)
include plain

/-- **On a plain shape every stage of the body is the empty step.** A host stage is empty in
`plainHost`. An extension stage does not run, by `Stage.runs_of_plain`. The extensions are
arbitrary, so no add-on can change the verifier of a plain shape. -/
theorem fullStep_of_plain : fullStep facts s (plainHost core cursor π ρ) ext = Step.pass := by
  apply Step.chain_eq_pass
  intro a mem
  obtain ⟨st, -, rfl⟩ := List.mem_map.1 mem
  rw [guardedStep, stageStep]
  cases h : st.isExtension
  · have empty : (plainHost core cursor π ρ).hostStep st = Step.pass := by
      cases st <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, empty]
    exact Step.when_pass _
  · simp only [↓reduceIte]
    rw [Stage.runs_of_plain plain facts st ((Stage.isExtension_iff st).1 h)]
    rfl

/-- **On a plain shape the full wire is today's wire.** -/
theorem fullWire_of_plain :
    fullWire facts s (plainHost core cursor π ρ) ext = PublicVerifier.rest core := by
  rw [fullWire, fullStep_of_plain plain facts cursor π ρ ext]
  rfl

omit plain in
/-- An empty body hands the start value straight to the closing script. -/
private theorem run_of_pass {I : Type} {B : OracleBundle} {X : Step I B Unit} (h : X = Step.pass)
    {W : OracleProtocolSpec} (close : I → Unit → Rest B W) :
    HEq (fun i => X.run i () W (close i)) (fun i => close i ()) := by
  subst h
  rfl

/-- **On a plain shape the full verifier is today's verifier.** For every derived fact, every
extension and every choice of record pointers and crossing route, the full verifier after the
sheet message is `PublicVerifier.remaining`. The two have the same wire by `fullWire_of_plain`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_of_plain :
    HEq (fullRemaining facts s (plainHost core cursor π ρ) ext)
      (PublicVerifier.remaining (s := core) cursor π ρ) :=
  run_of_pass (fullStep_of_plain plain facts cursor π ρ ext) (plainHost core cursor π ρ).close

end BinaryJoltQed.Piop.Composition.Full.Schedule
