import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CommonSchedule
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PrefixData
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.UnreservedVerifier

/-!
# Evaluation laws of the public epoch-1 verifier

`Defs/Epoch1/PublicVerifier.lean` defines the verifier. This module identifies its wire
on each branch and evaluates it. The evaluation equations retain the ordered checks and
the entire return even when registration stops early.

## Main results

* `PublicVerifier.sheets_cast_eq`: reindexing a bit table along equal exponents recovers it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.PublicVerifier

open Interactive Interaction PFunctor Verifier.Transcript
open Spec.Epoch1 (Shape Instance PlacedHeader)
open Commitment (Bundle reader)
open CrossingRegistration
open CrossingRegistration.IntegerHost
open UnreservedVerifier (Route)
open private Branch Branch.wire Branch.scripts branch_off branch_on from
  BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier
open private UnreservedVerifier.attach_eval from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.UnreservedVerifier

variable {s : Shape}

/-- The reserved remaining verifier evaluates the selected reader on the pulled transcript. -/
theorem reserved_eval (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) (i : Instance s) (data : (Bundle s).Data)
    (t : OracleTranscript (CommonSchedule.reservedSpec s on)) :
    let k := input on i cursor
    (reservedRemaining on cursor π ρ i).eval data t =
      (SparseReport.run k.host π ρ k.seed).eval (k.read data.2) (CommonSchedule.pull on k t) := by
  intro k
  exact (CommonSchedule.align_eval on k ((SparseReport.run k.host π ρ k.seed).mapBundle
    (c' := .base (Bundle s)) k.toStage) data t).trans
      (PackedInput.mapped_eval k π ρ data (CommonSchedule.pull on k t))

/-- Without an integer reservation the public wire is `WireShape.spec`. -/
theorem rest_off (off : s.placement.integer = none) : rest s = WireShape.spec s :=
  congrArg Branch.wire (branch_off off)

/-- With an integer reservation the public wire is `CommonSchedule.reservedSpec`. -/
theorem rest_on (on : s.placement.integer ≠ none) :
    rest s = CommonSchedule.reservedSpec s on :=
  congrArg Branch.wire (branch_on on)

/-- An uninhabited shape has the empty public wire. -/
theorem rest_empty (h : ¬ Nonempty (Instance s)) : rest s = OracleProtocolSpec.done := by
  by_cases off : s.placement.integer = none
  · exact (rest_off off).trans (WireShape.spec_empty h)
  · exact (rest_on off).trans (CommonSchedule.spec_empty off h)

/-- Transport only the unread transcript. The bundled datum is unchanged. -/
private theorem branch_eval {a b : Branch s} (e : a = b) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) (i : Instance s) (data : (Bundle s).Data)
    (t : OracleTranscript (Branch.wire a)) :
    (Branch.scripts a cursor π ρ i).eval data t =
      (Branch.scripts b cursor π ρ i).eval data (GroupedSlots.pull (congrArg Branch.wire e) t) := by
  cases e
  rfl

section Evaluation

variable (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : Route) (i : Instance s)
    (d : OracleBundle.empty.Data) (tr : OracleTranscript (spec s))

/-- The whole verifier runs the remaining verifier on the first message and the rest. -/
theorem run_eval :
    (run cursor π ρ i).eval d tr = (remaining cursor π ρ i).eval (d, tr.1) tr.2 :=
  UnreservedVerifier.attach_eval (remaining cursor π ρ) i d tr.1 tr.2

/-- With no reservation, keep the existing verifier, including its check for
an enabled but unreserved integer front. -/
theorem unreserved_eval (off : s.placement.integer = none) :
    (run cursor π ρ i).eval d tr =
      (UnreservedVerifier.run off ρ i).eval d ⟨tr.1, GroupedSlots.pull (rest_off off) tr.2⟩ :=
  (run_eval cursor π ρ i d tr).trans
    ((branch_eval (branch_off off) cursor π ρ i (d, tr.1) tr.2).trans
      (UnreservedVerifier.attach_eval (UnreservedVerifier.remaining off ρ) i d tr.1
        (GroupedSlots.pull (rest_off off) tr.2)).symm)

/-- Every unreserved transcript reaches the same local evaluator on the exact
first pair, including a transcript ending at a rejected crossing reply. -/
theorem run_off_eval (off : s.placement.integer = none) :
    (run cursor π ρ i).eval d tr =
      (RunSlots.run off i ρ).eval (d, tr.1)
        (WireShape.pull i (GroupedSlots.pull (rest_off off) tr.2)) :=
  (unreserved_eval cursor π ρ i d tr off).trans
    (UnreservedVerifier.run_eval off ρ i d ⟨tr.1, GroupedSlots.pull (rest_off off) tr.2⟩)

/-- The reserved script consumes the original sheets at the selected packing.
Only the wire is transported, including any early stop. -/
theorem run_reserved_eval (on : s.placement.integer ≠ none) :
    let k := input on i cursor
    (run cursor π ρ i).eval d tr =
      (SparseReport.run k.host π ρ k.seed).eval (k.read tr.1)
        (CommonSchedule.pull on k (GroupedSlots.pull (rest_on on) tr.2)) :=
  (run_eval cursor π ρ i d tr).trans
    ((branch_eval (branch_on on) cursor π ρ i (d, tr.1) tr.2).trans
      (reserved_eval on cursor π ρ i (d, tr.1) (GroupedSlots.pull (rest_on on) tr.2)))

end Evaluation

section Original

variable {i : Instance s} (k : PackedInput.Input i)

/-- Reindexing a bit table along equal exponents recovers the table it equals. The table `x` has
`2 ^ l` sheets and `2 ^ t` cycles, and `y` has `2 ^ m` and `2 ^ n`. The premises `sheets` and
`time` equate the exponents. The premise `same` says the two tables agree up to that change of
type. -/
theorem sheets_cast_eq {l t m n : ℕ} (sheets : l = m) (time : t = n)
    (x : Fin (2 ^ l) → Fin (2 ^ t) → Fin 256 → Bool)
    (y : Fin (2 ^ m) → Fin (2 ^ n) → Fin 256 → Bool) (same : HEq x y) :
    (fun a b => x (Fin.cast (congrArg (2 ^ ·) sheets.symm) a)
      (Fin.cast (congrArg (2 ^ ·) time.symm) b)) = y := by
  subst m n
  exact eq_of_heq same

/-- Recover every sheet at the public indices from the actual arithmetic return.
This includes the case where the reader also returned a payload. -/
theorem first_sheets (w : s.Sheets)
    (t : OracleTranscript (SparseReport.selected k.u k.v k.a).moves.spec) :
    let start := SparseReport.selected k.u k.v k.a
    let q := start.first.eval (k.read w) t
    FrontPacking.originalSheets (u := k.u) (v := k.v) (a := k.a) i k.frame
      start.queries q.2.2 = w := by
  intro start q
  have back := SparseReport.first_original (input := k.u) (valid := k.v) (arithmetic := k.a)
    (k.read w) t
  exact sheets_cast_eq
    (k.u.sheets.trans (congrArg (fun f : PlacedHeader => f.placement.logSheets) k.frame))
    (k.u.time.trans (congrArg PlacedHeader.logT k.frame))
    (start.queries.original.f q.2.2) w ((heq_of_eq back).trans (k.original w))

/-- The native member of the joint batch uses sheet zero and both live lists
decoded from the first message, with the admitted program and widths. -/
def JointAt (data : (SparseReport.selected k.u k.v k.a).bundle.Data) (w : s.Sheets) : Prop :=
  let r := reader i
  let tab : BitTable r.admitted := fun j =>
    w ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) r.time.symm) j)
  let rows := (i.frame.decodeTable w .load).live ++ (i.frame.decodeTable w .store).live
  let routes := Router.Slots.canonicalRoutes r.program.configuration r.admitted.widths
    r.admitted.lowestAddress.toBitVec ((portGeometry i.frame).occupied .load)
  HEq (k.host.placed.witness data) w ∧ HEq (k.host.bridge.trace data) tab ∧
    Placed.rows k.host.placed data = rows ∧
    HEq (jointWitness (bridge := k.host.bridge) k.host.placed data)
      (Constraints.Run.Epoch1.routedWitness r.admitted.widths
        (fieldTable (admitted := r.admitted) tab) rows r.program.pub routes)

/-- The first arithmetic return satisfies `JointAt` at the original sheets. -/
theorem first_joint (w : s.Sheets)
    (t : OracleTranscript (SparseReport.selected k.u k.v k.a).moves.spec) :
    let start := SparseReport.selected k.u k.v k.a
    let q := start.first.eval (k.read w) t
    JointAt k q.2.2 w := by
  intro start q
  exact (congrArg (JointAt k q.2.2) (first_sheets k w t)).mp (k.selected.joint q.2.2)

end Original


/-- Split the pulled transcript once at the selected arithmetic reader. The
remaining evaluation uses the returned split and datum. Its report records
the prepared source order, slot input and the stopped or continued exchange.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem run_reserved_data (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route)
    (i : Instance s) (d : OracleBundle.empty.Data) (tr : OracleTranscript (spec s)) :
    let k := input on i cursor
    let t := CommonSchedule.pull on k (GroupedSlots.pull (rest_on on) tr.2)
    let start := SparseReport.selected k.u k.v k.a
    let tail := SparseReport.splitMoves k.host.setup (k.u.sparse k.a.levels)
    let cut := Generic.Transcript.split start.moves.spec (fun _ => tail.spec) t
    let q := start.first.eval (k.read tr.1) cut.1
    let fit := FrontPacking.Host.bytecode_configuration k.host
    let pinned := k.u.pinned k.v k.a
    let last := (SparseReport.afterSplit k.host.setup fit π ρ k.seed pinned q.2.1).eval
      q.2.2 cut.2
    FrontPacking.originalSheets (u := k.u) (v := k.v) (a := k.a) i k.frame
      start.queries q.2.2 = tr.1 ∧
      JointAt k q.2.2 tr.1 ∧
      (∀ many, (start.queries.payload many).f q.2.2 =
        SparseReport.payloadAt (input := k.u) (valid := k.v) (arithmetic := k.a) many cut.1) ∧
      (run cursor π ρ i).eval d tr = (q.1 ++ last.1, last.2) ∧
      SparseReport.Evaluated k.host.setup fit π ρ k.seed pinned q.2.1 q.2.2 cut.2 last := by
  intro k t start tail cut q fit pinned last
  have facts := SparseReport.run_data k.host π ρ k.seed (k.read tr.1) t
  exact ⟨first_sheets k tr.1 cut.1, first_joint k tr.1 cut.1, facts.2.1,
    (run_reserved_eval cursor π ρ i d tr on).trans facts.2.2.1, facts.2.2.2⟩

end BinaryJoltQed.Piop.Composition.Epoch1.PublicVerifier
