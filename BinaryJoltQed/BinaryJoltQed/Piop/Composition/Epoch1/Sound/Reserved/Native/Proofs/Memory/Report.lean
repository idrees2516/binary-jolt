import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Coverage
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Separation
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Transfer
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Writes

/-!
# The memory facts on the reserved wire

After the sparse report, the reserved reader tests one memory polynomial of the datum. The
polynomial is zero exactly when the base residuals vanish initially. If a base point fails, the
polynomial is one instead and the memory batches reject. On a datum with the original cells of
the sheets, the trace and the decoded tables are those of the sheets. The sheet obligations then
separate the reads from the store increments, and the base residuals give `MemoryHolds`.

## Main results

* `report_poly`: the continuation after the sparse report tests a memory polynomial.
* `report_memory`: the same continuation tests `MemoryHolds` on the original cells.
* `memory_checked`: the reserved reader tests `MemoryHolds`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryReport

open Interactive Interaction PFunctor Verifier Verifier.Transcript Hosted Integer
  Integer.Bridge
open MvPolynomial
open Integer.Records (SparseOutput)
open CrossingRegistration CrossingRegistration.IntegerHost ReservedExtraction
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Router.Slots (Checked bitSlot)
open Reduce.Ports (occupiedFamilies)
open PathBudget (atNode coverageUniform)
open Spec.Epoch1 (Instance Shape)
open Obligations (ChunksHold SlotCycleHolds LanesHold MemoryHolds)
open Composition.Configured.BaseResiduals (AtPoint)
open private CrossingObligations.MemoryProof.linked CrossingObligations.MemoryProof.initial from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory

local notation "replay" => CrossingRegistration.AdmittedShape.replay

section Report

variable {s : Shape} {i : Instance s} {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary)
    (route : UnreservedVerifier.Route)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The continuation after the sparse report tests a memory polynomial.** The continuation
tests any `goal` that follows from the polynomial being zero. If `goal` fails, the verifier
accepts with at most the round errors of the listed rounds.

The polynomial has degree at most two in each variable. The vanishing implication assumes that
every base point holds (carry, mirror and padding tests). Under that assumption, the polynomial
vanishes at each pair of router points satisfying `AtPoint`. The reads must also miss the store
increments whenever some family is occupied. -/
theorem report_poly (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let view := ((setup).rebind split x output).order.registeredView
    let p : Placement (committedTable view) := (setup).placed
    ∀ (poly : MvPolynomial (Fin 17 ⊕ Fin view.admitted.logT) F128),
    (∀ j, poly.degreeOf j ≤ 2) →
    (∀ (m : MJoin view) (src : IntegerSource m p), (∀ x, BasePoint p.frame (p.bit d) x) →
      ∀ x z, AtPoint view.bytecode (readHooks (geometry := portGeometry p.frame) view.bytecode
        ⟨src.checked.records, fun _ => (0, 0)⟩) (view.trace d) d (x ∘ bitSlot) z →
      eval (Sum.elim x z) poly = 0) →
    (∀ (m : MJoin view) (src : IntegerSource m p) y,
      occupiedFamilies (portGeometry p.frame) ≠ [] → MemoryRead.Separated src y d) →
    ∀ goal : Prop, (poly = 0 → goal) →
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      goal (fun _ _ => True) (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  intro view p poly deg value separated goal final r before tail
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
  have cert := MemoryCallback.memory_through_coverage (u := u) i a reb.layout fit
    k.selected.frame k.selected.admitted π route reb.certificate reb.access k.seed d present
    poly deg value separated
  have same := ReboundCoverage.schedule reb.layout k.seed
  exact checked_of_wire_eq same.symm ⟨tail.uniform⟩ u (CoverageJoin.align same script) script
    d d ((reservedNodes s).drop before.length)
    (fun tr => congrArg Prod.fst (CoverageJoin.align_eval same script d tr))
    (cert.weaken final (fun _ _ h => h))

/-- **The continuation after the sparse report tests the memory facts.** The tested assertion
is an implication. If the original cells of the datum equal those of the sheets, then
`MemoryHolds` holds. If this implication fails, the verifier accepts with at most the round
errors of the listed rounds.

On a datum with the original cells of the sheets, the trace and decoded tables are those of
the sheets. If a base point fails, the memory batches reject, except with the round error.
Otherwise the base residuals vanish initially exactly when the memory polynomial is zero. They
then give the outputs and protected words.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem report_memory (on : s.placement.integer ≠ none) (hk : k = PublicVerifier.input on i cursor)
    (w : s.Sheets) (chunks : ChunksHold i w) (lanes : LanesHold i w)
    (slots : SlotCycleHolds i w) (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      ((reader).queries.original.f d = k.read w → MemoryHolds i w) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  subst hk
  intro r before tail
  let κ := PublicVerifier.input on i cursor
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  by_cases original : (SparseReport.selected κ.u κ.v κ.a).queries.original.f d = κ.read w
  case neg =>
    exact (BatchPoly.report_batch_facts κ a route d split x output).weaken
      (fun _ h => absurd h original) (fun _ _ h => h)
  obtain ⟨rd⟩ := exists_reader_reading on cursor π i w
  let view := ((FrontPacking.Host.setup κ.host).rebind split x output).order.registeredView
  let p : Placement (committedTable view) := (FrontPacking.Host.setup κ.host).placed
  have frame : p.frame = i.frame := κ.selected.frame
  have admitted : view.admitted = (Commitment.reader i).admitted := κ.selected.admitted
  have cells : ∀ j c, view.pointer.cell d j c = Original.cell i.frame w j.val c.val :=
    fun j col => ((κ.selected.flat d j col).trans ((congrFun (congrFun (congrFun
      (original.trans rd.2.1.symm) _) _) _).trans (κ.selected.flat rd.1.data j col).symm)).trans
      (rd.1.cells j col)
  have tables := MemoryTransfer.decode_eq p d w frame
    (MemoryTransfer.witness_heq p d w frame cells)
  have trace : view.trace d = fun j => w ⟨0, Nat.two_pow_pos _⟩
      (Fin.cast (congrArg (2 ^ ·) rd.1.logT) j) := reader_trace on cursor π i w rd d original
  obtain ⟨listed, hot, rows, keys⟩ := MemoryTransfer.sheet_facts i w chunks lanes slots _ _
    view.bytecode.pub _ _ rd.1.logT rd.1.widths rd.1.rows rd.1.configuration (congrArg
      UInt64.toBitVec ((congrArg Admitted.lowestAddress admitted).trans (Commitment.reader i).low))
  have scope : view.bytecode.configuration.InScope = true :=
    (congrArg (fun c => c.InScope = true) rd.1.configuration).mpr i.scope
  have separated : ∀ (m : MJoin view) (src : IntegerSource m p) y,
      occupiedFamilies (portGeometry p.frame) ≠ [] → MemoryRead.Separated src y d :=
    fun m src y _ => MemorySeparation.reads_disjoint_of_lanes src.checked scope y d _ _
      ((src.same_trace d).trans trace) tables listed hot rows keys
  have bound := fun bases => MemoryTransfer.base_bound p d w frame tables bases
  by_cases bases : ∀ x, BasePoint p.frame (p.bit d) x
  case neg =>
    exact report_poly κ a route d split x output 1 (fun _ => by simp)
      (fun _ _ ok => (bases ok).elim) separated _ (fun zero => (one_ne_zero zero).elim)
  let hooks := readHooks (geometry := portGeometry p.frame) view.bytecode
    (⟨fun f e => (p.frame.decodeTable (p.witness e) f).live.map fun row =>
      Ports.Epoch1.ofCrossing row.1 row.2, fun _ => (0, 0)⟩ : MemorySources _)
  obtain ⟨q, deg, zero, value⟩ :=
    Composition.Configured.BaseResiduals.test view.bytecode hooks (view.trace d) d
  refine report_poly κ a route d split x output q (fun j => (deg j).trans one_le_two)
    (fun _ _ _ => value) separated _ ?_
  intro vanish
  have link : ∀ j : Fin (2 ^ view.admitted.logT), ∃ base,
      ∀ row ∈ (p.frame.decodeTable (p.witness d) .load).live ++
        (p.frame.decodeTable (p.witness d) .store).live,
        row.2.cycle = j.val → row.2.baseWord = base := by
    rw [tables]
    exact MemoryTransfer.rows_linked i w chunks lanes slots admitted (bound bases)
  have io := CrossingObligations.MemoryProof.initial view.bytecode (view.trace d) _ hooks d
    (MemoryWrites.record_increments p view.bytecode d) link (zero.mp vanish)
  rw [tables, trace, (congrArg Admitted.protectedWords admitted).trans
    (Commitment.reader i).protection] at io
  exact fun _ => MemoryTransfer.memory_holds_of i w _ _ view.bytecode.pub rd.1.logT rd.1.widths
    rd.1.rows io (bound bases)

end Report

/-- **The reserved reader tests the memory facts.** Every continuation after the sparse report
tests `MemoryHolds` on a datum with the original cells of the sheets. The chunk, lane and slot
obligations are premises.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memory_checked {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data)
    (chunks : ChunksHold i d.2) (lanes : LanesHold i d.2) (slots : SlotCycleHolds i d.2) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d (MemoryHolds i d.2)
    (fun _ _ => True)
      (reservedRate on) := by
  refine public_reserved_checked on cursor π ρ i d _ ?_
  let k := PublicVerifier.input on i cursor
  exact selected_carries k ⟨⟨0, 0⟩, 0, []⟩ ρ d.2 _
    (fun e => (SparseReport.selected k.u k.v k.a).queries.original.f e = k.read d.2 →
      MemoryHolds i d.2)
    (report_memory k _ ρ on rfl d.2 chunks lanes slots) (fun _ original h => h original)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryReport
