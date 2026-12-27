import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Join
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Fields
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.PreparedJoin
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost

/-!
# The combined cycle opening on a reserved trace

The M contribution comes from record preparation. The two crossing
counts and key links use the same late draw. Bytecode authenticates the
extra Advice cell needed by the reserved native opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberLive

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open Reduce.Cycles (sheetZero AddedColumnClaim)
open private IntegerHost.opening IntegerHost.noGroups from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private CrossingRegistration.empty_ports from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private bridge_mle from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces

/-- Agreement on the conditional Advice cell completes equality of native cells. -/
private theorem native_fields {adv l s : Bool} (x y : NativeCells adv l s false)
    (base : x.cells.base = y.cells.base)
    (advice : x.cells.advice = y.cells.advice)
    (load : x.cells.loadCount = y.cells.loadCount)
    (store : x.cells.storeCount = y.cells.storeCount)
    (inc : x.cells.increment = y.cells.increment) : x = y := by
  apply (NativeCells.mk.injEq _ _ _ _).mpr
  refine ⟨(CycleValues.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr
    ⟨base, advice, load, store, inc⟩, ?_⟩
  funext h
  cases h

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- The listed claims give `LivePost`: the retained cycle claims and the combined crossing
weights. The premises are the routing and rank facts, the read point equation and the input
claims before the coefficients. They also include the added and canonical column claims, the
advice equation, record preparation and the projected reads. All the claims refer to the
original trace. Only the rank hypothesis interprets the inactive store rows through the
padding mask. -/
theorem live (c : PointerCertificateView b) (d : B.Data)
    (agree : PointersAgree b d pointer) (hot : b.pointer.OneHot b.live d)
    (parity : ParityCoverage b d) :
    let m := CoveredCycles.joined front fit pointer route cov xs
    let h := m.toJoinHost
    let src := (CoveredCycles.integer front fit pointer route cov xs).checked
    let g := portGeometry p.frame
    let view := committedTable b
    ∀ (y : CycleResult h src.links p)
      (cl : MemoryClaims (geometry := g) b.bytecode view
        ((Crossings.fromRouter y.after).sources src.records))
      (bridge : p.frame.placement.integer.isSome = true → Option (AddedColumnClaim 256))
      (address : Memory.Bytecode.ConfiguredOutput b.admitted b.bytecode (bytecodeOccupancy p.frame)),
    CrossingRegistration.Route src d → LiveRanks src d →
    (Memory.Read.ConfiguredOutput.native (Epoch1.readPlan g).toPortPlan cl.read).p =
      (y.reads b.bytecode).toInput.p →
    CheckedPorts.BeforeCoefficients src y cl d →
    PacketClaims.Added view (src.addedColumns y bridge) d (h.cyclePoint y.after.output) →
    PacketClaims.Canonical view (src.nativeInput y cl address) d →
    h.advice y.after.output = Integer.multilinearAt (h.cyclePoint y.after.output) (b.adviceTable d) →
    (m.mInput y.after.output y.after.outcome, d) ∈
      recordPreparationInputLanguage b c m.weights (h.bitPoint y.after.output)
        (h.cyclePoint y.after.output) (Integer.Bridge.readPlan b).get →
    ProjectedRead.Reads (readConfig b.bytecode) B src.trace
      (readHooks (geometry := g) b.bytecode ((Crossings.fromRouter y.after).sources src.records))
      d (y.reads b.bytecode).toInput (fun _ => (slotTarget g y.fields).getD 0) →
    LivePost src y d := by
  intro m h src g view y cl bridge address routed ranks point before added canonical advice prep read
  let z : Reduce.Ports.Epoch1.Draws (.ofPlaced p.frame) := fun _ => 0
  let source := CoveredCycles.integer front fit pointer route cov xs
  let out := (keyBatch h src.links).joinOutput y.result
  obtain ⟨native, members⟩ := (CheckedPorts.before_iff src y cl d).mp before
  have rows : (fun j => sheetZero (view.traceRow d j)) = fieldTable (src.trace d) :=
    RecordValueChecked.same_trace src y d (committed_cells_binary b d)
  have canon := canonical.1
  rw [rows] at canon
  have base := MemberFields.base_opening src y d cl read native.2.1.1 address canon
  have counts := MemberFields.live_counts src y d cl z ranks (members z)
  obtain ⟨inc, shared⟩ := MemberFields.shared_opening src y d cl native.2.1.1 rows bridge added
  have links := src.live_links y d cl z ranks point (members z)
  have joined := prepared_join m source c y.after d agree hot parity prep
  refine ⟨⟨?_, ?_, shared, links.1, routed, ranks⟩, links.2⟩
  · let val := IntegerHost.opening b p (h.native.view out.linked.statement) out.point d
    have trace : src.trace d = b.trace d := source.same_trace d
    rw [trace] at base inc
    have adv : (h.cells out).advice = val.cells.advice := by
      funext yes
      rw [JoinHost.advice, CycleValues.adviceValue, dite_eq_left yes, bridge_mle, y.same] at advice
      exact advice
    have opened := native_fields (adv := (families p.frame).advice)
      out.nativeOpening val base adv counts.1 counts.2 inc
    obtain ⟨flags, classes, owns⟩ := IntegerHost.noGroups p.frame
    have ports := CrossingRegistration.empty_ports flags classes owns out.portOpening
      (h.ports.openingAt out.linked out.point d)
    exact ⟨opened, ports, opened, ports⟩
  · intro _
    rw [← y.same]
    exact joined

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberLive
