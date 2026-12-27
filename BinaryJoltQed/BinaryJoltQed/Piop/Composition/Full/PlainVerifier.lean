import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Parity
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Pullback

/-!
# The parts' verifier at a plain shape is today's verifier

A plain shape has add-on mask 0 to 3, a public program and no advice (`Schedule.PlainShape`).
Today's verifier after the sheet message, `PublicVerifier.remaining`, reads today's instances and
the sheets. The parts' verifier `FullProtocolParts.remainingAt` reads full public statements and
the committed oracles `committedBundle`: the input oracle, the sheets and the advice table.

## The two maps

* Statements: a map from today's instances to full public statements. At the shape
  `shapeOf core placement plan` it is `todayStatement`, through `Instance.ofEpoch1`.
* Oracles: `sheetMap` answers a sheet query from the sheets in the witness message. It drops
  the input oracle and the advice table, which today's verifier does not read. At a plain shape
  both are empty, so the map loses nothing.

## Today's script over the committed oracles

`todayBatches` is `Schedule.plainHost` with its closing script read through `sheetMap`. Every
host stage is the empty step, and the closing script is today's whole verifier. On a plain shape
no extension stage runs, so the full verifier of these batches is today's verifier
(`fullRemaining_today`). The same holds for parts whose batches pull back to `todayBatches`
(`remainingAt_of_today`).

## Main definitions

* `sheetMap`: today's sheet queries, answered from the committed oracles.
* `todayStatement`: today's instances as full public statements, at a `shapeOf` shape.
* `todayBatches`: today's verifier as host batches over the committed oracles.

## Main results

* `fullStep_today`: on a plain shape the body of the full verifier is the empty step.
* `fullRemaining_today`: the full verifier of `todayBatches` is today's verifier.
* `remainingAt_of_today`: so is the parts' verifier, when the parts' batches are today's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape shapeOf)
open Schedule
open BinaryJoltQed.Piop.Composition.Epoch1

/-- **Today's sheet queries, answered from the committed oracles.** The committed data is the
input oracle and the witness message. The message is the sheets and the advice table. A sheet
query goes to the sheets. The input oracle and the advice table are dropped.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def sheetMap (s : Shape) : OracleMap (committedBundle s) (SheetBundle s.core) :=
  (OracleMap.toEmpty (programBundle s)).par
    (OracleMap.fst (OracleBundle.of s.core.Sheets (SheetExtraction.sheetInterface s.core))
      (adviceBundle s.adviceRegion))

/-- **Today's instances as full public statements**, at the shape `shapeOf core placement plan`.
It is `Instance.ofEpoch1` at an admission of the shape, read as a public statement. -/
def todayStatement {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (admitted : (shapeOf core placement plan).Admitted) :
    Spec.Epoch1.Instance (shapeOf core placement plan).core →
      PublicStatement (shapeOf core placement plan) :=
  fun i => publicStatementOf (Spec.Full.Epoch1.Instance.ofEpoch1
    (core := (shapeOf core placement plan).core) (placement := placement) (plan := plan)
    (Program.committedOracle (_root_.BinaryJoltQed.Full.fullSet core.configuration)) i admitted)

/-- **Today's verifier as host batches over the committed oracles.** It is `plainHost` with the
closing script reading the sheets through `sheetMap`. Every host stage is the empty step. The
record pointers `π` and the crossing route `ρ` are those of `PublicVerifier.remaining`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def todayBatches (s : Shape) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) :
    HostBatches (Spec.Epoch1.Instance s.core) (committedBundle s) Unit where
  start _ := ()
  bytecode := .plain Step.pass
  step _ := Step.pass
  closeWire := PublicVerifier.rest s.core
  closeUniform := PublicVerifier.restUniform s.core
  close i _ := (PublicVerifier.remaining cursor π ρ i).mapBundle (c' := .base (committedBundle s))
    (sheetMap s)

variable {s : Shape} (plain : PlainShape s) (facts : DerivedFacts) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ)
  (ρ : UnreservedVerifier.Route)
include plain

/-- **On a plain shape the body of the full verifier is the empty step**, for today's batches
and any extensions. A host stage is empty in `todayBatches`. An extension stage does not run. -/
theorem fullStep_today (ext : Extensions (Spec.Epoch1.Instance s.core) (committedBundle s) Unit) :
    fullStep facts s (todayBatches s cursor π ρ) ext = Step.pass := by
  apply Step.chain_eq_pass
  intro a mem
  obtain ⟨st, -, rfl⟩ := List.mem_map.1 mem
  rw [guardedStep, stageStep]
  cases h : st.isExtension
  · have empty : (todayBatches s cursor π ρ).hostStep st = Step.pass := by
      cases st <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, empty]
    exact Step.when_pass _
  · simp only [↓reduceIte]
    rw [Stage.runs_of_plain plain facts st ((Stage.isExtension_iff st).1 h)]
    rfl

omit plain in
/-- An empty body hands the start value straight to the closing script. -/
private theorem run_of_pass {I : Type} {B : OracleBundle} {X : Step I B Unit} (h : X = Step.pass)
    {W : OracleProtocolSpec} (close : I → Unit → Rest B W) :
    HEq (fun i => X.run i () W (close i)) (fun i => close i ()) := by
  subst h
  rfl

/-- **The full verifier of today's batches is today's verifier.** On a plain shape, for every
extension, it is `PublicVerifier.remaining` reading the sheets through `sheetMap`. The wires are
equal as a theorem, so the agreement is an `HEq`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_today
    (ext : Extensions (Spec.Epoch1.Instance s.core) (committedBundle s) Unit) :
    HEq (fullRemaining facts s (todayBatches s cursor π ρ) ext)
      (fun i => (PublicVerifier.remaining cursor π ρ i).mapBundle (c' := .base (committedBundle s))
        (sheetMap s)) :=
  run_of_pass (fullStep_today plain facts cursor π ρ ext) (todayBatches s cursor π ρ).close

/-- **Batches that pull back to today's run today's verifier.** Take batches over instances `I`
and a map `f` from today's instances. If the batches read along `f` are `todayBatches`, the full
verifier at `f i` is today's verifier at `i`. The carried value is `Unit` only by `hσ`, so the
pullback is an `HEq`. -/
theorem fullRemaining_of_today {I σ : Type} (hσ : σ = Unit) (f : Spec.Epoch1.Instance s.core → I)
    (host : HostBatches I (committedBundle s) σ) (ext : Extensions I (committedBundle s) σ)
    (pull : HEq (host.comap f) (todayBatches s cursor π ρ)) :
    HEq (fun i => fullRemaining facts s host ext (f i))
      (fun i => (PublicVerifier.remaining cursor π ρ i).mapBundle (c' := .base (committedBundle s))
        (sheetMap s)) := by
  subst hσ
  refine (fullRemaining_comap f facts s host ext).trans ?_
  rw [eq_of_heq pull]
  exact fullRemaining_today plain facts cursor π ρ _

omit facts in
/-- **At a plain shape the parts' verifier is today's verifier, under the two maps.** Take parts
whose carried value at `s` is `Unit`. Fix a route `r` and a statement map `toFull`. Suppose the
parts' batches, read along `i ↦ (r, toFull i)`, are today's script (`pull`). Then the parts'
verifier at `toFull i` is `PublicVerifier.remaining` at `i`, reading the sheets through
`sheetMap`.

At `r = P.defaultRoute s` this is the verifier inside `P.verifier s`. At a `shapeOf` shape the
statement map is `todayStatement`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem remainingAt_of_today (P : FullProtocolParts) (hσ : P.Carried s = Unit) (r : P.Route s)
    (toFull : Spec.Epoch1.Instance s.core → PublicStatement s)
    (pull : HEq ((P.batches s).comap fun i => (r, toFull i)) (todayBatches s cursor π ρ)) :
    HEq (fun i => P.remainingAt s r (toFull i))
      (fun i => (PublicVerifier.remaining cursor π ρ i).mapBundle (c' := .base (committedBundle s))
        (sheetMap s)) :=
  fullRemaining_of_today plain s.derivedFacts cursor π ρ hσ (fun i => (r, toFull i)) (P.batches s)
    (P.extensions s) pull

end BinaryJoltQed.Piop.Composition.Full
