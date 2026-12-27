import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Report
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.KeyBranches
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.KeySlot
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.Values

/-!
# The crossing key links on the reserved wire

A failed key link of the sheets fixes a nonzero polynomial of the slot point before the slot
rounds. The reserved wire carries it through coverage and the grouped exchange, as it carries a
memory polynomial. The slot callback runs the cycle batch, whose key test at every draw gives
the key links of the placed tables at the slot point. On a datum with the original cells of the
sheets these are the key links of the sheets. The restriction of the polynomial therefore
vanishes.

## Main results

* `key_callback`: the slot callback tests the restriction of a key polynomial.
* `keys_through_coverage`: coverage and the rest of the wire test that the polynomial is zero.
* `keys_checked`: the reserved reader tests the key links of the sheets.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotKeys

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open MvPolynomial
open Integer Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
  ReservedExtraction
open Integer.Records (SparseOutput)
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked restrictSlots)
open PathBudget (atNode coverageUniform)
open Spec.Epoch1 (Instance Shape)
open Straddle (Family TableKeyLinkAt)
open SheetExtraction (rowAt)
open Obligations (ChunksHold)
open private CrossingObligations.failed_key from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Store

local notation "replay" => CrossingRegistration.AdmittedShape.replay

section Wire

variable {s' : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s') (a : Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p) (frame : p.frame = i.frame)
    (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))
    (poly : MvPolynomial (Fin 17 ⊕ Fin 0) F128) (deg : ∀ j, poly.degreeOf (.inl j) ≤ 2)
    (one : Protocol.ChunksOneHot v.admitted.widths (Memory.Read.readFieldTable (v.trace d)))
    (value : ∀ x, (∀ f α u, TableKeyLinkAt p.frame.logT (Placed.table p d f)
      (fun n => (Placed.cycle p v.bytecode d n).key) α (Protocol.EvalContext.slice x 0 6) u) →
      restrictSlots poly x = 0)

include frame admitted occupied one value in
/-- **The slot callback tests a key polynomial.** The callback tests that the polynomial,
restricted to the slot point of its input, is zero. If it is not, the verifier accepts with at
most the round errors of the listed rounds.

`value` is the key-link implication. The polynomial vanishes at every slot point where the
placed key links hold. `one` says the trace chunks are one-hot. On a valid datum whose keys can
match, the cycle batch tests its key members at every draw. These give the placed key links at
the slot point of the input. The memory suffix proves the post condition of the batch. On the
other branches the datum is bad. There the verifier accepts with at most the same round errors.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem key_callback (cov : Coverage v) (xs : Selections p.frame)
    (out : CoveredCycles.Result front pointer route cov xs)
    (agree : PointersAgree v d pointer) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d)
    (live : ∀ f j, j < (p.frame.census f).live →
      route f j = ((Placed.table p d f).row j).cycle) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (PublicRows.rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d
      (restrictSlots poly (inputOf v.admitted p.frame
        (CoveredCycles.gathers front pointer route cov xs) out).slotPoint = 0) (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s').drop pre.length)) := by
  intro r pre
  let m := CoveredCycles.joined front fit pointer route cov xs
  let src := CoveredCycles.integer front fit pointer route cov xs
  let q := CoveredCycles.remaining front
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  by_cases digits : ∀ j, ∀ k ∈ Protocol.Layout.bytecodeChunks v.admitted.widths ++
      Protocol.Layout.ramChunks v.admitted.widths,
      Protocol.Tables.OneHot (src.checked.trace d j) k.1 k.2
  case neg =>
    exact SlotKeyBranches.bad_digits i a front fit frame admitted pointer route cov c access seed
      d xs occupied out _ digits
  by_cases valid : BadCycle.Valid p d
  case neg =>
    exact SlotKeyBranches.bad_cycle i a front fit frame admitted pointer route cov c access seed
      d xs occupied out _ valid
  by_cases keys : p.frame.ranks .store = 0 → (p.frame.census .load).live ≠ 0 →
      ∀ z, src.checked.KeyMatching out d z
  case neg =>
    exact SlotKeyBranches.mismatch i a front fit frame admitted pointer route cov c access seed
      d xs occupied out _ agree hot parity live valid keys
  have dims : CycleDimensions m.toJoinHost r :=
    AdmittedShape.cycle_dimensions (oracles := cycleOracles v) i a p frame (fromM front pointer cov)
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs) rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left, ← cycleRows_nodes]
  have runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  have term := MemberSources.terminal front fit pointer route cov xs
    (MemberRouter.routers_terminal p _)
  have chunks : Protocol.ChunksOneHot v.admitted.widths
      (Memory.Read.readFieldTable (src.checked.trace d)) := by
    rw [IntegerSource.same_trace]
    exact one
  have first := (MemberCycle.keys_checked src.checked out d (nodeError (phaseLoss r.linkGroups))
    term (fun x e bad => MemberLoad.key_matching_bound src.checked dims x e bad)).weaken
    (fun all => value _ fun f α u => KeySlot.keys_at_slot src.checked out d all
      (fun n => (Placed.cycle p v.bytecode d n).key) (fun _ => rfl) chunks f α u)
    (fun _ _ h => h)
  rw [src.checked.cycle_weight_error_eq dims] at first
  refine checked_split_at_batch (b := q.spec) (wire := (CoveredCycles.localTail front).spec)
    (src.checked.run out) src.checked.checkedPhases
    (withInteger m src c front access) runs
    (CoveredCycles.follows front fit pointer route cov c access seed xs out) d _ _
    (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) _)
    first ?_
  intro tr y _
  have same : y.2.2 = d := CrossingRegistration.cycle_run_keeps_data src.checked out d tr
  rw [same]
  exact SlotKeyBranches.live_suffix i a front fit frame admitted pointer route cov c access seed
    d xs out agree hot parity live valid digits keys y.2.1

include frame admitted occupied deg one value in
/-- **The slot exchange after coverage tests a key polynomial.** The tested assertion is that
the polynomial is zero. If it is not, the verifier accepts with at most the round errors of the
listed rounds. The polynomial has degree at most two in each slot variable (`deg`). One-hot
chunks (`one`) and the key-link implication (`value`) are premises.

The suffix after coverage evaluates the same for every pointer and route. On the pointer that
the data selects and the placed row cycles, every grouped exchange output reaches the key
callback. The callback tests the restriction at its slot point.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem keys_after_coverage (cov : Coverage v) (selected : ℕ → ℕ)
    (agree : PointersAgree v d selected) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (PublicRows.rows r.slotEvents).map Prod.snd
    let tail := CoveredCycles.moves front
    @Checked B .empty Unit tail.spec ⟨tail.uniform⟩
      (CoveredCycles.afterCoverage front fit pointer route cov c access seed) d
      (poly = 0) (fun _ _ => True)
      (atNode tail.uniform ((PublicRows.slotRows s').map Prod.snd ++
        (reservedNodes s').drop pre.length)) := by
  intro r pre tail
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let local_ := CoveredCycles.localTail front
  let _ : Choreo.HasUniformChallenges local_.spec := ⟨local_.uniform⟩
  let ns := (reservedNodes s').drop pre.length
  let place := SlotValues.dataRoute p d
  refine checked_of_wire_eq rfl ub ub _
    (CoveredCycles.afterCoverage front fit selected place cov c access seed) d d _
    (fun tr => congrArg Prod.fst (CoveredCycles.afterCoverage_eval_pointers front fit cov c access
      seed (pointer, route) (selected, place) d tr)) ?_
  erw [slot_wire_price i a frame local_.uniform tail.uniform ns]
  exact BatchPoly.poly_through_exchange v.bytecode d (atNode local_.uniform ns)
    (Batches.discard B ()) a i frame (congrArg Option.isSome front.selected)
    (CoveredCycles.closing front selected place cov)
    (AdmittedShape.coverage_active front selected cov)
    (GroupedSlots.coverage_prefix front selected cov)
    poly deg (CoveredCycles.run front fit selected place cov c access seed)
    (fun xs out => key_callback i a front fit frame admitted selected place c access seed d
      occupied poly one value cov xs out agree hot parity (fun _ _ _ => rfl))

include frame admitted occupied deg one value in
/-- **Coverage and the rest of the wire test a key polynomial.** The tested assertion is that
the polynomial is zero. If it is not, the verifier accepts with at most the round errors of the
listed rounds. The premises are those of `keys_after_coverage`. The polynomial has degree at
most two in each slot variable. One-hot chunks and the key-link implication are assumed. The
coverage draws keep the datum. The selected pointer and the polynomial are therefore the same
for every coverage output.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem keys_through_coverage
    [u : Choreo.HasUniformChallenges (ReboundCoverage.actualSpec front)] (selected : ℕ → ℕ)
    (agree : PointersAgree v d selected) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d) :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    Checked (ReboundCoverage.bindCoverage front fit pointer route c access seed) d
      (poly = 0) (fun _ _ => True) (atNode u.uniform ((reservedNodes s').drop before.length)) := by
  intro r before
  let tail := CoveredCycles.moves front
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let ua : Choreo.HasUniformChallenges
      (coverageProtocolSpec v.logRecords v.registration.endpointCount) :=
    ⟨coverageUniform v.logRecords v.registration.endpointCount⟩
  let w := @Choreo.HasUniformChallenges.append
    (coverageProtocolSpec v.logRecords v.registration.endpointCount) (fun _ => tail.spec)
    ua (fun _ => ub)
  let script := ReboundCoverage.bindCoverage front fit pointer route c access seed
  refine checked_of_wire_eq rfl u w script script d d _ (fun _ => rfl) ?_
  rw [coverage_nodes_cut i a front c occupied,
    coverage_price_split v.logRecords v.registration.endpointCount tail.uniform
      w.uniform]
  refine SlotCarry.fixed_through_bind d _ _ (coverageProtocol v v.registration.endpointValues)
    (fun cov => CoveredCycles.afterCoverage front fit pointer route cov c access seed) _ ?_ ?_
  · intro tr
    rw [ReboundCoverage.draws]
  · exact fun cov => keys_after_coverage i a front fit frame admitted pointer route c access seed
      d occupied poly deg one value cov selected agree hot parity

end Wire

section Report

variable {s : Shape} {i : Instance s} {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary)
    (route : UnreservedVerifier.Route)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The continuation after the sparse report tests a key polynomial.** The continuation tests
any `goal` that follows from the polynomial being zero. If `goal` fails, the verifier accepts
with at most the round errors of the listed rounds. The polynomial has degree at most two in
each slot variable. The trace chunks are one-hot. The key-link implication holds: the
polynomial vanishes at every slot point where the placed key links hold. -/
theorem report_poly (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let view := ((setup).rebind split x output).order.registeredView
    let p : Placement (committedTable view) := (setup).placed
    ∀ (poly : MvPolynomial (Fin 17 ⊕ Fin 0) F128), (∀ j, poly.degreeOf (.inl j) ≤ 2) →
    Protocol.ChunksOneHot view.admitted.widths (Memory.Read.readFieldTable (view.trace d)) →
    (∀ x, (∀ f α u, TableKeyLinkAt p.frame.logT (Placed.table p d f)
      (fun n => (Placed.cycle p view.bytecode d n).key) α (Protocol.EvalContext.slice x 0 6) u) →
      restrictSlots poly x = 0) →
    ∀ goal : Prop, (poly = 0 → goal) →
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      goal (fun _ _ => True) (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  intro view p poly deg one value goal final r before tail
  let reb := (setup).rebind split x output
  let fit := CoverageJoin.reboundShape setup conf split x output
  let actual := ReboundCoverage.actualSpec reb.layout
  let u : Choreo.HasUniformChallenges actual :=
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
    exact keys_through_coverage (u := u) i a reb.layout fit k.selected.frame k.selected.admitted
      π route reb.certificate reb.access k.seed d present poly deg one value selected agree
      tests.1.1 tests.1.2
  have same := ReboundCoverage.schedule reb.layout k.seed
  exact checked_of_wire_eq same.symm ⟨tail.uniform⟩ u (CoverageJoin.align same script) script
    d d ((reservedNodes s).drop before.length)
    (fun tr => congrArg Prod.fst (CoverageJoin.align_eval same script d tr))
    (cert.weaken (fun h => final h.2) (fun _ _ h => h))

/-- **The continuation after the sparse report tests the key links of the sheets.** The tested
assertion is an implication. If the original cells of the datum equal those of the sheets, then
the key links of the sheets hold. If this implication fails, the verifier accepts with at most
the round errors of the listed rounds.

The transfer assumes one-hot chunks of the sheets (`chunks`). A failed key link of the sheets
fixes a nonzero polynomial of the slot point. The placed key links at a slot point are those of
the sheets.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem report_keys (on : s.placement.integer ≠ none) (hk : k = PublicVerifier.input on i cursor)
    (w : s.Sheets) (chunks : ChunksHold i w) (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      ((reader).queries.original.f d = k.read w →
        ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable w f)
          (fun n => (rowAt i w (Fin.ofNat _ n)).1.key) α b u) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  subst hk
  intro r before tail
  let κ := PublicVerifier.input on i cursor
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  by_cases keys : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable w f)
      (fun n => (rowAt i w (Fin.ofNat _ n)).1.key) α b u
  · exact (Obligations.held (S := True)).weaken (fun _ _ => keys) (fun _ _ _ => trivial)
  by_cases original : (SparseReport.selected κ.u κ.v κ.a).queries.original.f d = κ.read w
  case neg =>
    exact (Obligations.held (S := True)).weaken (fun _ h => absurd h original) (fun _ _ _ => trivial)
  obtain ⟨f, α, b, u, bad⟩ : ∃ f α b u, ¬ TableKeyLinkAt i.frame.logT (i.frame.decodeTable w f)
      (fun n => (rowAt i w (Fin.ofNat _ n)).1.key) α b u := by
    simpa only [not_forall] using keys
  obtain ⟨poly, nonzero, deg, vanish⟩ := CrossingObligations.failed_key _ _ _ α b u bad
  obtain ⟨rd⟩ := exists_reader_reading on cursor π i w
  let view := ((FrontPacking.Host.setup κ.host).rebind split x output).order.registeredView
  let p : Placement (committedTable view) := (FrontPacking.Host.setup κ.host).placed
  have frame : p.frame = i.frame := κ.selected.frame
  have cells : ∀ j c, view.pointer.cell d j c = Original.cell i.frame w j.val c.val :=
    fun j col => ((κ.selected.flat d j col).trans ((congrFun (congrFun (congrFun
      (original.trans rd.2.1.symm) _) _) _).trans (κ.selected.flat rd.1.data j col).symm)).trans
      (rd.1.cells j col)
  have same := MemoryTransfer.witness_heq p d w frame cells
  have trace : view.trace d = fun j => w ⟨0, Nat.two_pow_pos _⟩
      (Fin.cast (congrArg (2 ^ ·) rd.1.logT) j) := reader_trace on cursor π i w rd d original
  have one : Protocol.ChunksOneHot view.admitted.widths
      (Memory.Read.readFieldTable (view.trace d)) := by
    rw [trace]
    exact SlotTransport.trace_chunks i w chunks _ _ rd.1.logT rd.1.widths
  refine report_poly κ a route d split x output poly deg one (fun y links => vanish y ?_) _
    (fun zero => (nonzero zero).elim)
  exact SlotTransport.sheet_keys p d i w frame same rd.1.logT rd.1.widths rd.1.rows
    rd.1.configuration _ links f α u

end Report

/-- **The reserved reader tests the key links of the sheets.** The chunk obligation is a
premise. -/
theorem keys_checked {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data)
    (chunks : ChunksHold i d.2) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable d.2 f)
        (fun n => (rowAt i d.2 (Fin.ofNat _ n)).1.key) α b u) (fun _ _ => True)
      (reservedRate on) := by
  refine public_reserved_checked on cursor π ρ i d _ ?_
  let k := PublicVerifier.input on i cursor
  exact selected_carries k ⟨⟨0, 0⟩, 0, []⟩ ρ d.2 _
    (fun e => (SparseReport.selected k.u k.v k.a).queries.original.f e = k.read d.2 →
      ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable d.2 f)
        (fun n => (rowAt i d.2 (Fin.ofNat _ n)).1.key) α b u)
    (report_keys k _ ρ on rfl d.2 chunks) (fun _ original h => h original)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotKeys
