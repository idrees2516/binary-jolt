import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.DrawCounts
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontRows
import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.LedgerBase
import BinaryJoltQed.Piop.Composition.Full.Spine.CycleTable
import BinaryJoltQed.Piop.Openings.Defs.ProtocolSpec

/-!
# Exact pricing of the openings and the close

After the cycle reduction the verifier runs five opening stages, in Rust's order: the column
opening or the sheet fold, the trace opening, the auxiliary opening and the advice opening. Then
the closing script ends the proof stream.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`.

At the level of the interactive oracle proof, each opening is a query to a committed oracle. The
draws of the WHIR openings and of the sheet fold belong to the commitment's analysis. The ledger
lists them under guards that carry no node, so no row of the ledger prices them. Only the column
opening draws challenges of its own: one coefficient per trace column, the scale $\alpha$, then
one challenge per round of its quadratic Sum-check.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`.

This file gives each opening stage its rows of the ledger and its protocol spec
(`openingSegment`). The column opening's spec is the configured opening's
(`Openings.openColumnsProtocolSpec`). The others draw nothing. Each segment is exactly priced by
its rows (`openingSegments_exact`). In stage order the rows are the ledger's opening section
(`body_openingRows`), when the stage table and the ledger agree on the column closure, the
auxiliary commitment and the advice. At a full shape those agreements hold for valid records and
a front that matches the shape (`body_openingRows_ledgerShape`).

The closing script draws nothing on a proof without continuations, and the ledger has no row
after the openings (`schedule_eq_append_openingEvents`). So it is priced by no rows
(`finish_pricedBy`). A continuation chunk would draw its seal there, two field elements
(`crates/binary-jolt-verifier/src/continuation.rs::seal`); the model has no continuations.

## Main definitions

* `openingStages`: the five opening stages, in Rust's order.
* `FullShape.columnRows`, `FullShape.sheetFoldRows`, `FullShape.auxiliaryRows`,
  `FullShape.adviceRows`: the ledger's rows of each opening stage.
* `openingSegment`, `openingSegments`: each opening stage's rows and protocol spec, when it runs.

## Main results

* `columnRows_exactlyPricedBy`: the column opening is exactly priced by its rows.
* `openingSegments_exact`: every opening segment is exactly priced by its rows.
* `body_openingRows`, `body_openingRows_ledgerShape`: the segments' rows are the ledger's opening
  section.
* `guardedStep_wireIs_openingSegments`: a stage step with the segment's spec has the segments.
* `finish_pricedBy`, `schedule_eq_append_openingEvents`: the close is priced by no rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier (Admitted)
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup group)
open Ledger.Epoch1 (coordinates FrontShape)
open Ledger.Full (FullShape AdviceShape lift)
open Reduce.Cycles (TableView)
open Spec.Full.Epoch1 (Shape LedgerInputs)
open Schedule (Stage DerivedFacts HostBatches Extensions guardedStep stageStep)

/-! ### The rows of each opening stage -/

namespace FullShape

variable (full : FullShape)

/-- **The column opening's rows**: the column coefficients, the scale, the quadratic rounds over
the column and committed sheet bits, the absorbed partials and the endpoint check.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream` -/
def columnRows : List Ledger.Full.Event :=
  lift (Ledger.Epoch1.plainLinear (.challenges .columns) full.base.traceColumns ++
    Ledger.Epoch1.plainLinear (.batching .columns) 1 ++
    Ledger.Epoch1.sumcheck
      ⟨.columns, .binary, 8 + full.base.logCommittedSheets, 2, [], [], []⟩ ++
    [.absorb .columnPartials, .check .columnEndpoint])

/-- **The sheet fold's rows**: the row point over the trace sheets and the column point $\rho$,
both draws of the opening.
`crates/binary-jolt-verifier/src/verifier/openings.rs:130` (`SheetFold::fold`) -/
def sheetFoldRows : List Ledger.Full.Event :=
  lift (Ledger.Epoch1.draw .sheetFold .opening [group (.point full.base.logSheets) 0] ++
    Ledger.Epoch1.draw .rho .opening [group (.point 8) 0])

/-- **The auxiliary opening's rows**: the WHIR draws of the front's auxiliary commitment.
`crates/binary-jolt-verifier/src/verifier/openings.rs:213` (`auxiliary::open_stream`) -/
def auxiliaryRows : List Ledger.Full.Event :=
  lift ((full.front.map FrontShape.openingEvents).getD [])

/-- **The advice opening's rows**: the WHIR draws of the advice commitment.
`crates/binary-jolt-verifier/src/verifier/openings.rs:236` (`verify_opening_stream`) -/
def adviceRows : List Ledger.Full.Event :=
  (full.advice.map AdviceShape.openingEvents).getD []

/-- **The ledger's opening section is the stages' rows.** The column opening under growth, the
sheet fold otherwise, then the auxiliary and the advice openings. The trace opening has no row. -/
theorem openingEvents_eq :
    full.openingEvents = (if full.grows then columnRows full else sheetFoldRows full) ++
      auxiliaryRows full ++ adviceRows full := by
  unfold Ledger.Full.FullShape.openingEvents columnRows sheetFoldRows auxiliaryRows adviceRows
  cases full.grows <;> simp only [Bool.false_eq_true, ↓reduceIte, Ledger.Full.lift_append,
    List.append_assoc]

end FullShape

/-! ### Rows with no node -/

/-- **A run of row lists without nodes has no node.** -/
theorem flatMap_flatMap_eq_nil {α β γ : Type*} (f : α → List β) (g : β → List γ)
    (h : ∀ a, (f a).flatMap g = []) : ∀ l : List α, (l.flatMap f).flatMap g = []
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.flatMap_append, h, flatMap_flatMap_eq_nil f g h l]
    rfl

/-- **A WHIR draw of the epoch-1 ledger has no node.** The WHIR analysis prices it. -/
theorem nodes_whirDraw (site : Ledger.Epoch1.Site) (bits : ℕ) (groups : List ChallengeGroup) :
    (Ledger.Epoch1.draw site (.whir bits) [groups]).flatMap Ledger.Epoch1.Event.nodes = [] := by
  unfold Ledger.Epoch1.draw Ledger.Epoch1.fieldDraw
  split_ifs <;> rfl

/-- **A WHIR draw of the full ledger has no node.** -/
theorem ledgerNodes_whirDraw (site : Ledger.Full.Site) (bits : ℕ)
    (groups : List ChallengeGroup) :
    ledgerNodes (Ledger.Full.draw site (.whir bits) groups) = [] := by
  unfold Ledger.Full.draw
  split_ifs <;> rfl

namespace FullShape

variable (full : FullShape)

/-- The sheet fold's rows have no node: both are draws of the opening. -/
theorem length_ledgerNodes_sheetFoldRows : (ledgerNodes (sheetFoldRows full)).length = 0 := by
  rw [sheetFoldRows, length_ledgerNodes_lift, List.flatMap_append, List.length_append,
    length_nodes_openingDraw, length_nodes_openingDraw]

/-- The auxiliary opening's rows have no node: they are WHIR draws. -/
theorem length_ledgerNodes_auxiliaryRows : (ledgerNodes (auxiliaryRows full)).length = 0 := by
  rw [auxiliaryRows, length_ledgerNodes_lift]
  rcases full.front with _ | front
  · rfl
  · simp only [Option.map_some, Option.getD_some, FrontShape.openingEvents]
    split_ifs
    · rw [flatMap_flatMap_eq_nil _ _ fun whir => nodes_whirDraw _ _ _]
      rfl
    · rfl

/-- The advice opening's rows have no node: they are WHIR draws. -/
theorem length_ledgerNodes_adviceRows : (ledgerNodes (adviceRows full)).length = 0 := by
  rw [adviceRows]
  rcases full.advice with _ | advice
  · rfl
  · rw [Option.map_some, Option.getD_some, AdviceShape.openingEvents, ledgerNodes,
      flatMap_flatMap_eq_nil _ _ fun whir => ledgerNodes_whirDraw _ _ _]
    rfl

end FullShape

/-! ### The column opening -/

section Columns

variable {admitted : Admitted} {O : OracleBundle}

/-- **The column opening's spec takes one node per coefficient vector, one for the scale and one
per round.** A Sum-check round is a prover message, then one field element. -/
theorem openColumns_pricedByNodeCount (view : TableView admitted O) :
    PricedByNodeCount ((if view.traceColumns = 0 then 0 else 1) +
        (1 + (8 + view.logCommittedSheets)))
      (Openings.openColumnsProtocolSpec view) := by
  have rounds := PricedByNodeCount.repeatDown
    (fun _ => Openings.columnCodec.roundProtocolSpec) (fun _ => 1)
    (fun _ => PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done)
    (Openings.columnRounds view) PricedByNodeCount.done
  have tail := rounds.append (q := fun _ => OracleProtocolSpec.done)
    fun _ => PricedByNodeCount.done
  refine (PricedByNodeCount.vector F128 _ (PricedByNodeCount.single F128 tail)).congr ?_
  simp [Openings.columnRounds]

/-- **The column opening's rows have one node per draw of its spec.** The coefficient vector has
$256 \cdot 2^{\ell}$ entries, so it is never empty. -/
theorem FullShape.length_ledgerNodes_columnRows (full : FullShape) :
    (ledgerNodes (FullShape.columnRows full)).length =
      1 + (1 + (8 + full.base.logCommittedSheets)) := by
  have columns : full.base.traceColumns ≠ 0 :=
    Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  have plain : ∀ (site : Ledger.Epoch1.Site) (n : ℕ),
      ((Ledger.Epoch1.plainLinear site n).flatMap Ledger.Epoch1.Event.nodes).length =
        if n = 0 then 0 else 1 := fun site n => by
    rw [← length_ledgerNodes_lift]
    exact length_ledgerNodes_plainLinear site n
  rw [FullShape.columnRows, length_ledgerNodes_lift]
  simp only [List.flatMap_append, List.length_append, plain, length_nodes_sumcheck,
    ite_eq_right columns, ite_eq_right Nat.one_ne_zero, List.flatMap_cons, List.flatMap_nil,
    Ledger.Epoch1.Event.nodes, List.append_nil]
  omega

/-- **The column opening is exactly priced by its rows.** The table of the cycle reduction has
the ledger's committed sheet exponent (`committed`), so both run as many quadratic rounds. The
coefficient vector, the scale and each round then take one row each. The number of trace columns
does not matter: the vector is never empty, so it takes one row.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::ColumnMix::draw` -/
theorem columnRows_exactlyPricedBy (full : FullShape) (view : TableView admitted O)
    (committed : view.logCommittedSheets = full.base.logCommittedSheets) :
    ExactlyPricedBy (FullShape.columnRows full) (Openings.openColumnsProtocolSpec view) := by
  have columns : view.traceColumns ≠ 0 :=
    Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  refine openColumns_pricedByNodeCount view _ ?_
  rw [FullShape.length_ledgerNodes_columnRows, ite_eq_right columns, committed]

end Columns

/-! ### The segments of the opening stages -/

/-- **The opening stages, in Rust's order.**
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def openingStages : List Stage :=
  [.columnOpening, .sheetFold, .traceOpening, .auxiliaryOpening, .adviceOpening]

section Segments

variable {admitted : Admitted} {O : OracleBundle}

/-- **The rows and protocol spec of each opening stage.** The column opening runs the configured
opening's spec under growth (`Openings.openColumnsProtocolSpec`). The other four draw nothing in
the protocol: the direct opening and the auxiliary opening only query committed oracles
(`Openings.directOpening`, `Openings.auxiliaryOpening`), and the advice opening is a query of
the advice oracle. Their WHIR and fold draws are rows without a node. A stage that is not an
opening stage has no segment here.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def openingSegment (full : FullShape) (view : TableView admitted O) :
    Stage → Option (List Ledger.Full.Event × OracleProtocolSpec)
  | .columnOpening => some ((FullShape.columnRows full), Openings.openColumnsProtocolSpec view)
  | .sheetFold => some ((FullShape.sheetFoldRows full), .done)
  | .traceOpening => some ([], .done)
  | .auxiliaryOpening => some ((FullShape.auxiliaryRows full), .done)
  | .adviceOpening => some ((FullShape.adviceRows full), .done)
  | _ => none

/-- **The segments of an opening stage at a shape**: its segment when the stage runs, none
otherwise. -/
def openingSegments (facts : DerivedFacts) (s : Shape) (full : FullShape)
    (view : TableView admitted O) (st : Stage) :
    List (List Ledger.Full.Event × OracleProtocolSpec) :=
  if st.runs facts s then (openingSegment full view st).toList else []

/-- **Every opening segment is exactly priced by its rows.** The column opening needs the
table's committed sheet exponent to be the ledger's; the other stages' rows have no node and
their specs no draw. -/
theorem openingSegments_exact (facts : DerivedFacts) (s : Shape) (full : FullShape)
    (view : TableView admitted O)
    (committed : view.logCommittedSheets = full.base.logCommittedSheets) (st : Stage) :
    ∀ x ∈ openingSegments facts s full view st, ExactlyPricedBy x.1 x.2 := by
  intro x mem
  unfold openingSegments at mem
  split_ifs at mem
  · cases st <;> simp only [openingSegment, Option.toList_some, Option.toList_none,
      List.mem_singleton, List.not_mem_nil] at mem <;> subst mem
    · exact columnRows_exactlyPricedBy full view committed
    · exact PricedByNodeCount.done _ (FullShape.length_ledgerNodes_sheetFoldRows full)
    · exact exactlyPricedBy_done
    · exact PricedByNodeCount.done _ (FullShape.length_ledgerNodes_auxiliaryRows full)
    · exact PricedByNodeCount.done _ (FullShape.length_ledgerNodes_adviceRows full)
  · simp at mem

/-- **A stage step with the segment's spec has the segments.** When the stage's own step has the
wire of its opening segment, the guarded step at the shape has the segments of
`openingSegments`. -/
theorem guardedStep_wireIs_openingSegments {I : Type} {B : OracleBundle} {σ : Type}
    (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ) (ext : Extensions I B σ)
    (full : FullShape) (view : TableView admitted O) {st : Stage}
    {x : List Ledger.Full.Event × OracleProtocolSpec} (segment : openingSegment full view st = x)
    (wire : (stageStep host ext st).toRawStep.WireIs [x.2]) :
    (guardedStep facts s host ext st).toRawStep.WireIs
      ((openingSegments facts s full view st).map Prod.snd) := by
  unfold openingSegments guardedStep
  rw [segment]
  have guarded := Schedule.Step.wireIs_when (st.runs facts s) wire
  revert guarded
  cases st.runs facts s <;> exact fun h => h

/-- **The opening segments of the body are those of the opening stages.** Every other body stage
has none. -/
theorem body_flatMap_openingSegments (facts : DerivedFacts) (s : Shape) (full : FullShape)
    (view : TableView admitted O) :
    Stage.body.flatMap (openingSegments facts s full view) =
      openingStages.flatMap (openingSegments facts s full view) := by
  simp [Stage.body, Stage.all, openingStages, openingSegments, openingSegment]

/-- **In stage order, the opening segments' rows are the ledger's opening section.** The stage
table and the ledger must agree on three facts: the column closure is the ledger's growth
(`grows`), the auxiliary commitment is the ledger front's (`auxiliary`), and the advice is the
ledger's (`advice`). -/
theorem body_openingRows (facts : DerivedFacts) (s : Shape) (full : FullShape)
    (view : TableView admitted O) (grows : full.grows = facts.columnClosure)
    (auxiliary : (full.front.map FrontShape.auxiliary).getD false = facts.auxiliary)
    (advice : full.advice.isSome = s.advice.isSome) :
    (Stage.body.flatMap (openingSegments facts s full view)).flatMap Prod.fst =
      full.openingEvents := by
  rw [body_flatMap_openingSegments, (FullShape.openingEvents_eq full), grows]
  have aux : (if facts.auxiliary then FullShape.auxiliaryRows full else []) =
      FullShape.auxiliaryRows full := by
    rw [← auxiliary]
    rcases h : full.front with _ | front
    · simp [FullShape.auxiliaryRows, h]
    · cases on : front.auxiliary
      · simp [FullShape.auxiliaryRows, h, FrontShape.openingEvents, on]
      · simp [on]
  have adv : (if s.advice.isSome then FullShape.adviceRows full else []) =
      FullShape.adviceRows full := by
    rw [← advice]
    cases h : full.advice
    · simp [FullShape.adviceRows, h]
    · rfl
  rw [← aux, ← adv]
  simp only [openingStages, openingSegments, openingSegment, Stage.runs, Stage.condition,
    Schedule.Condition.holds, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases facts.columnClosure <;> cases facts.auxiliary <;> cases s.advice.isSome <;>
    simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, Option.toList_some,
      List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, List.nil_append,
      List.append_assoc]

/-- **At a full shape the opening segments' rows are the ledger's opening section.** The records
are valid, as header admission requires, and the ledger's front matches the shape. Both hold for
every shape without Xbigint (`frontMatches_of_xbigint_eq_false`). -/
theorem body_openingRows_ledgerShape (s : Shape) (inputs : LedgerInputs)
    (view : TableView admitted O) (valid : s.records.valid = true)
    (front : Spec.Full.Epoch1.FrontMatches s inputs) :
    (Stage.body.flatMap (openingSegments s.derivedFacts s (s.ledgerShape inputs) view)).flatMap
        Prod.fst = (s.ledgerShape inputs).openingEvents :=
  body_openingRows _ s _ view (Spec.Full.Epoch1.columnClosure_agrees s inputs valid)
    (Spec.Full.Epoch1.auxiliary_agrees s inputs front)
    (by simp [Spec.Full.Epoch1.Shape.ledgerShape])

end Segments

/-- **The full table has the ledger's committed sheet exponent.** Both are the placement's. So the
column opening over the full table is exactly priced by the ledger's rows. -/
theorem fullTable_logCommittedSheets (s : Shape) (inputs : LedgerInputs) :
    (Spine.fullTable s).logCommittedSheets = (s.ledgerShape inputs).base.logCommittedSheets :=
  rfl

/-! ### The close -/

/-- **The ledger ends with the openings.** Every other section comes first, so no row follows
the opening section, and the closing script takes the empty tail. -/
theorem schedule_eq_append_openingEvents (full : FullShape) :
    ∃ head, full.schedule = head ++ full.openingEvents :=
  ⟨_, rfl⟩

/-- **The closing script draws nothing, so no rows price it.** Rust's `finish` checks the end of
the proof stream and the public outputs. Without continuations it draws no challenge.
`crates/binary-jolt-verifier/src/verifier/openings.rs::finish` -/
theorem finish_pricedBy : PricedBy [] OracleProtocolSpec.done :=
  pricedBy_done []

end BinaryJoltQed.Piop.Composition.Full
