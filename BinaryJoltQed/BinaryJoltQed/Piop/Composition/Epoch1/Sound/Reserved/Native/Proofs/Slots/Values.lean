import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Report
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.Exchange
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.Transport
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.PostReport

/-!
# The crossing value identities on the reserved wire

After coverage the reserved reader runs the grouped slot exchange on the pointer that the data
selects and the placed row cycles. Its closing certificates prove the value identity of each
reserved family. The identity passes back through coverage and the sparse report. On a datum
with the original cells of the sheets it gives the value reads of the sheets.

## Main results

* `truth_after_coverage`: every coverage output tests the value identities.
* `truth_after_report`: the continuation after the sparse report tests them.
* `values_checked`: the reserved reader tests the value reads of every reserved family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotValues

open Interactive Interaction PFunctor Verifier.Transcript Hosted Integer Integer.Bridge
open Integer.Records (SparseOutput)
open CrossingRegistration CrossingRegistration.IntegerHost ReservedExtraction
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked)
open PathBudget (atNode coverageUniform)
open Spec.Epoch1 (Instance Shape)
open Straddle (Family ValueReads ValueHolds)
open Constraints.Run.Epoch1 (scanPairs)
open SheetExtraction (selectedRows rowAt)
open SlotTruth (Truths)
open private ReservedExtraction.SlotInput.selections_nonempty from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.SlotInput

local notation "replay" => CrossingRegistration.AdmittedShape.replay

section Wire

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))

/-- The route that reads the placed row cycles of the datum. -/
abbrev dataRoute (p : Placement (committedTable v)) (d : B.Data) : Straddle.Family → ℕ → ℕ :=
  fun f j => ((Placed.table p d f).row j).cycle

include frame admitted occupied in
/-- **Every coverage output tests the value identities.** The suffix after coverage evaluates
the same for every pointer and route. Take the pointer that the data selects and the placed row
cycles. There the grouped exchange tests the M residual and the value identity of each reserved
family. -/
theorem truth_after_coverage (cov : Coverage v) (selected : ℕ → ℕ)
    (agree : PointersAgree v d selected) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (PublicRows.rows r.slotEvents).map Prod.snd
    let tail := CoveredCycles.moves front
    let weights := gatherWeight v.registration v.live cov.membershipPoint cov.coefficients
    @Checked B .empty Unit tail.spec ⟨tail.uniform⟩
      (CoveredCycles.afterCoverage front fit pointer route cov c access seed) d
      (((mGathers v weights cov.gatherValues selected).map fun g => g.residual v.logT d).sum = 0 ∧
        Truths p v.bytecode d)
      (fun _ _ => True) (atNode tail.uniform ((PublicRows.slotRows s).map Prod.snd ++
        (reservedNodes s).drop pre.length)) := by
  intro r pre tail weights
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let local_ := CoveredCycles.localTail front
  let _ : Choreo.HasUniformChallenges local_.spec := ⟨local_.uniform⟩
  let ns := (reservedNodes s).drop pre.length
  let ctx := CoveredCycles.closing front selected (dataRoute p d) cov
  obtain ⟨xs⟩ := ReservedExtraction.SlotInput.selections_nonempty p.frame
  let src := (CoveredCycles.integer front fit selected (dataRoute p d) cov xs).checked
  refine checked_of_wire_eq rfl ub ub _
    (CoveredCycles.afterCoverage front fit selected (dataRoute p d) cov c access seed) d d _
    (fun tr => congrArg Prod.fst (CoveredCycles.afterCoverage_eval_pointers front fit cov c access
      seed (pointer, route) (selected, dataRoute p d) d tr)) ?_
  erw [slot_wire_price i a frame local_.uniform tail.uniform ns]
  have callback : SlotExchange.Callback p v.bytecode d ctx (atNode local_.uniform ns)
      (CoveredCycles.run front fit selected (dataRoute p d) cov c access seed) :=
    fun xs pack y prior store => MemberWindow.callback_recovers_output i a front fit frame
      admitted selected (dataRoute p d) cov c access seed d xs pack y prior agree hot parity
      (fun _ _ _ => rfl) store occupied
  have cert := SlotTruth.truth_through_exchange (q := local_.spec) (n := v.bytecode) (d := d)
    (c := ctx) i a frame (AdmittedShape.coverage_active front selected cov) rfl
    (Batches.discard B ()) (Native.placed_initial src) (Native.placed_terminal src)
    (fun _ _ _ => rfl) (committed_cells_binary v d)
    callback
  have residual : SlotExchange.earlierResidual p d ctx =
      ((mGathers v weights cov.gatherValues selected).map fun g => g.residual v.logT d).sum := by
    show ((([mProvider v weights cov.gatherValues selected] : List _).flatMap _).map _).sum = _
    rw [List.flatMap_singleton]
    rfl
  exact cert.weaken (fun h => ⟨residual ▸ h.1.2, h.2⟩) (fun _ _ ok => ok)

end Wire

section Report

variable {s : Shape} {i : Instance s} {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary)
    (route : UnreservedVerifier.Route)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The continuation after the sparse report tests the value identities.** The fixed pointer
tests give the selected pointer. Coverage carries the identities of the exchange. -/
theorem truth_after_report (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let view := ((setup).rebind split x output).order.registeredView
    let p : Placement (committedTable view) := (setup).placed
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      (Truths p view.bytecode d) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  intro view p r before tail
  let reb := (setup).rebind split x output
  let fit := CoverageJoin.reboundShape setup conf split x output
  let u : Choreo.HasUniformChallenges (ReboundCoverage.actualSpec reb.layout) :=
    ⟨(coverageUniform view.logRecords view.registration.endpointCount).append
      fun _ => (CoveredCycles.moves reb.layout).uniform⟩
  have present := (AdmittedShape.registered_coverage i a reb.layout d k.selected.frame
    k.plan k.layout π ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩).1
  let script := ReboundCoverage.bindCoverage reb.layout fit π route reb.certificate reb.access
    k.seed
  have fixed := coverage_preserves_fixed_tests (u := u) i a reb.layout fit k.selected.frame
    k.selected.admitted π route reb.certificate reb.access k.seed d present
  have cert := checked_and fixed fun tests => by
    obtain ⟨selected, agree⟩ := pointer_exists view d tests.1.1
    exact coverage_prefix i a reb.layout fit π route reb.certificate reb.access k.seed d present
      _ (u := u) selected agree fun cov => truth_after_coverage i a reb.layout fit
        k.selected.frame k.selected.admitted π route reb.certificate reb.access k.seed d present
        cov selected agree tests.1.1 tests.1.2
  have same := ReboundCoverage.schedule reb.layout k.seed
  exact checked_of_wire_eq same.symm ⟨tail.uniform⟩ u (CoverageJoin.align same script) script d d
    ((reservedNodes s).drop before.length)
    (fun tr => congrArg Prod.fst (CoverageJoin.align_eval same script d tr))
    (cert.weaken (fun h => h.2.2) (fun _ _ ok => ok))

/-- **The continuation after the sparse report tests the value reads of the sheets.** It tests an
implication. Assume the original cells of the datum equal those of the sheets. Each family with
nonzero rank then has a view and a witness satisfying both `ValueReads` and `ValueHolds`. If the
assertion fails, the verifier accepts with at most the round errors of the listed rounds. The value
identity of each reserved family gives its value reads on the sheets. -/
theorem report_values (on : s.placement.integer ≠ none) (hk : k = PublicVerifier.input on i cursor)
    (w : s.Sheets) (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    let t := i.frame.decodeTable w
    let rows := (t .load).live ++ (t .store).live
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      ((reader).queries.original.f d = k.read w → ∀ f, i.frame.ranks f ≠ 0 →
        ∃ view u, ValueReads (t f) view (fun n => (rowAt i w (Fin.ofNat _ n)).1)
          (scanPairs (w ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f)) u ∧
          ValueHolds (t f) view u) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  subst hk
  intro r before tail t rows
  let κ := PublicVerifier.input on i cursor
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  by_cases original : (SparseReport.selected κ.u κ.v κ.a).queries.original.f d = κ.read w
  case neg =>
    exact (Obligations.held (S := True)).weaken (fun _ h => absurd h original) (fun _ _ _ => trivial)
  obtain ⟨rd⟩ := exists_reader_reading on cursor π i w
  let view := ((FrontPacking.Host.setup κ.host).rebind split x output).order.registeredView
  let p : Placement (committedTable view) := (FrontPacking.Host.setup κ.host).placed
  have frame : p.frame = i.frame := κ.selected.frame
  have cells : ∀ j c, view.pointer.cell d j c = Original.cell i.frame w j.val c.val :=
    fun j col => ((κ.selected.flat d j col).trans ((congrFun (congrFun (congrFun
      (original.trans rd.2.1.symm) _) _) _).trans (κ.selected.flat rd.1.data j col).symm)).trans
      (rd.1.cells j col)
  have same := MemoryTransfer.witness_heq p d w frame cells
  refine (truth_after_report κ a route d split x output).weaken (fun truths _ f ne => ?_)
    (fun _ _ ok => ok)
  exact SlotTransport.sheet_value p d i w frame same rd.1.logT rd.1.widths rd.1.rows
    rd.1.configuration f (truths f (by rw [frame]; exact ne))

end Report

/-- **The reserved reader tests the value reads of every reserved family.** Take a family with
nonzero rank. It has a view and a witness satisfying both `ValueReads` and `ValueHolds`.
`Checked` is a round-by-round tree. If the assertion fails, the verifier accepts only after a bad
challenge. Given the transcript before it, each challenge is bad with probability at most
`reservedRate on` at its node. An overall bound needs the sum along the path and a union bound. -/
theorem values_checked {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data) :
    let t := i.frame.decodeTable d.2
    let rows := (t .load).live ++ (t .store).live
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (∀ f, i.frame.ranks f ≠ 0 → ∃ view u,
        ValueReads (t f) view (fun n => (rowAt i d.2 (Fin.ofNat _ n)).1)
          (scanPairs (d.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f)) u ∧
          ValueHolds (t f) view u) (fun _ _ => True) (reservedRate on) := by
  intro t rows
  refine public_reserved_checked on cursor π ρ i d _ ?_
  let k := PublicVerifier.input on i cursor
  exact selected_carries k ⟨⟨0, 0⟩, 0, []⟩ ρ d.2 _
    (fun e => (SparseReport.selected k.u k.v k.a).queries.original.f e = k.read d.2 →
      ∀ f, i.frame.ranks f ≠ 0 → ∃ view u,
        ValueReads (t f) view (fun n => (rowAt i d.2 (Fin.ofNat _ n)).1)
          (scanPairs (d.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f)) u ∧
          ValueHolds (t f) view u)
    (report_values k _ ρ on rfl d.2) (fun _ original h => h original)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotValues
