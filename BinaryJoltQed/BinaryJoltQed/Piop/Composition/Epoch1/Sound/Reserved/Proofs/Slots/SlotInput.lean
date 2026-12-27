import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Transport.Exchange
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Coverage
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Exchange
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Membership
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Window

/-!
# The slot input after coverage

The suffix after coverage evaluates the same for every pointer and route. The analysis
therefore uses the pointer selected by the data and the placed row cycles as the route.
On that route the grouped slot exchange tests the slot input and the M residual.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SlotInput

open Interactive Interaction PFunctor Verifier.Transcript Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked)
open PathBudget (atNode)

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

/-- Every placed header has a selection: a zero message decodes for each family. -/
private theorem selections_nonempty (frame : Spec.Epoch1.PlacedHeader) :
    Nonempty (Selections frame) := by
  let sample (f : Straddle.Family) : Sample frame f :=
    ⟨0, fun _ => 0, ⟨0, 0, 0, if f = .store then some 0 else none⟩,
      by cases f <;> simp [decode, Straddle.readValues, arity], 0⟩
  let pick (f : Straddle.Family) : Selection frame f :=
    if h : (portGeometry frame).occupied f = true then ⟨some (sample f), by simp [h]⟩
    else ⟨none, by simp [h]⟩
  exact ⟨⟨pick .load, pick .store⟩⟩

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))

/-- The route that reads the placed row cycles of the datum. -/
private abbrev dataRoute (p : Placement (committedTable v)) (d : B.Data) :
    Straddle.Family → ℕ → ℕ :=
  fun f j => ((Placed.table p d f).row j).cycle

include frame admitted occupied in
/-- The slot callback on the data route. -/
private theorem callback_checked (cov : Coverage v) (selected : ℕ → ℕ)
    (agree : PointersAgree v d selected) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    SlotExchange.Callback p v.bytecode d (CoveredCycles.closing front selected (dataRoute p d) cov)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s).drop pre.length))
      (CoveredCycles.run front fit selected (dataRoute p d) cov c access seed) := by
  intro r pre xs pack y prior store
  exact MemberWindow.callback_recovers_output i a front fit frame admitted selected (dataRoute p d)
    cov c access seed d xs pack y prior agree hot parity (fun _ _ _ => rfl) store occupied

include frame admitted occupied in
/-- For every coverage output the suffix tests the slot input and the M residual. It tests them
at the pointer selected by the data, whatever pointer and route the verifier uses. -/
theorem slot_input_checked (cov : Coverage v) (selected : ℕ → ℕ)
    (agree : PointersAgree v d selected) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    let tail := CoveredCycles.moves front
    let weights := gatherWeight v.registration v.live cov.membershipPoint cov.coefficients
    @Checked B .empty Unit tail.spec ⟨tail.uniform⟩
      (CoveredCycles.afterCoverage front fit pointer route cov c access seed) d
      (((mGathers v weights cov.gatherValues selected).map fun g => g.residual v.logT d).sum = 0 ∧
        (front.front.slots, d) ∈ Router.Slots.inputLanguage (CoveredCycles.routing p))
      (fun _ _ => True) (atNode tail.uniform ((PublicRows.slotRows s).map Prod.snd ++
        (reservedNodes s).drop pre.length)) := by
  intro r pre tail weights
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let local_ := CoveredCycles.localTail front
  let _ : Choreo.HasUniformChallenges local_.spec := ⟨local_.uniform⟩
  let ns := (reservedNodes s).drop pre.length
  let ctx := CoveredCycles.closing front selected (dataRoute p d) cov
  obtain ⟨xs⟩ := selections_nonempty p.frame
  let src := (CoveredCycles.integer front fit selected (dataRoute p d) cov xs).checked
  refine checked_of_wire_eq rfl ub ub _
    (CoveredCycles.afterCoverage front fit selected (dataRoute p d) cov c access seed) d d _
    (fun tr => congrArg Prod.fst (CoveredCycles.afterCoverage_eval_pointers front fit cov c access
      seed (pointer, route) (selected, dataRoute p d) d tr)) ?_
  erw [slot_wire_price i a frame local_.uniform tail.uniform ns]
  have cert := SlotExchange.input_through_exchange (q := local_.spec) (n := v.bytecode) (d := d)
    (c := ctx) i a frame (AdmittedShape.coverage_active front selected cov) rfl
    (Batches.discard B ()) (Native.placed_initial src) (Native.placed_terminal src)
    (fun _ _ _ => rfl) (committed_cells_binary v d)
    (callback_checked i a front fit frame admitted c access seed d occupied cov selected
      agree hot parity)
  have residual : SlotExchange.earlierResidual p d ctx =
      ((mGathers v weights cov.gatherValues selected).map fun g => g.residual v.logT d).sum := by
    show ((([mProvider v weights cov.gatherValues selected] : List _).flatMap _).map _).sum = _
    rw [List.flatMap_singleton]
    rfl
  exact cert.weaken (fun earlier => ⟨residual ▸ earlier.2, earlier.1⟩) (fun _ _ ok => ok)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SlotInput
