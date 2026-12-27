import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Keys
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Live
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Resume

/-!
# The corrected memory opening after a key mismatch

A live load reservation without a store has no writer to test the read overlap.
The read then fixes the old RAM word only up to a multiple of the protected word.
That multiple depends only on the slot statement and the datum. The key check can therefore
use the corrected opening. The memory suffix confirms that corrected opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.KeyMismatch

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open EvalContext (slice)
open JoinHost (CrossingInput)
open Reduce.Cycles (TableView CanonicalClaimsHold sheetZero pointOf AddedColumnClaim)
open Configured.LinkProof (adjust)
open private MemberFields.ram_history from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Fields
open private low_bits bridge_mle from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private CrossingRegistration.cycle_value CrossingRegistration.cycle_wire
  CrossingRegistration.empty_ports from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private IntegerHost.noGroups from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private MemberLive.native_fields from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Live
open private MemberCorrection.corrected from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Correction
open private MemberKeys.checked MemberKeys.post from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Keys

section Opening

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {view : TableView a o.bundle} {p : Placement view} (src : CycleSource host p)
    (y : CycleResult host src.links p) (d : o.bundle.Data)
    (m : MemoryClaims (geometry := portGeometry p.frame) src.native view
      ((Crossings.fromRouter y.after).sources src.records))

/-- The projected read, bytecode and canonical claims fix the base fields of the host opening.
The canonical claims are a premise (`canonical`), besides the read and bytecode claims. The old
RAM word is the true word minus the read correction times the protected residual. Both terms
are evaluated at the same slot and cycle point. -/
theorem corrected_base_opening
    (read : ProjectedRead.Input (readConfig src.native) o.bundle src.trace
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records))
      d (y.reads src.native).toInput
      (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0))
    (bc : Memory.Bytecode.ConfiguredClaimsHold a src.native (bytecodeOccupancy p.frame)
      (src.bytecode y m) (src.trace d))
    (output : Memory.Bytecode.ConfiguredOutput a src.native (bytecodeOccupancy p.frame))
    (canonical : CanonicalClaimsHold (src.nativeInput y m output)
      (fieldTable (src.trace d))) :
    let out := (keyBatch host src.links).joinOutput y.result
    let r := host.cyclePoint out
    let slot := host.native.batch.outputSlotPoint (host.nativeOut out)
    let ram := Constraints.Run.Epoch1.ramRead a.widths (fieldTable (src.trace d)) (src.rows d)
      src.native.pub
    let w := Memory.Read.correctionAt (readConfig src.native)
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records))
      (src.trace d) d (slice (src.slotPoint y) 0 6)
      (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0)
    (host.cells out).base = { nativeValues src.native [] slot r (src.trace d) with
      ramRead := tableAt a ram (slice slot 0 6) r -
        w * tableAt a (Memory.Read.protectedResidual (readConfig src.native) (src.trace d))
          (slice slot 0 6) r } := by
  dsimp only
  rw [← y.same]
  have unpack {n : ℕ} (x : Fin n → F128) : pointOf (Vector.ofFn x) = x := by
    funext i
    simp [pointOf]
  unfold CanonicalClaimsHold at canonical
  simp only [CycleSource.nativeInput, unpack] at canonical
  have point : (y.reads src.native).toInput.p = slice (src.slotPoint y) 0 6 :=
    low_bits (src.slotPoint y)
  let c := readConfig src.native
  let claims := (y.reads src.native).toInput
  have h₁ : claims.rs1Value = Memory.Read.twoPartValue claims.p claims.r₃
      (Tables.rs1 c.widths (Memory.Read.readFieldTable (src.trace d)) c.pub) :=
    congrFun read.registers (0 : Fin 3)
  have h₂ : claims.rs2Value = Memory.Read.twoPartValue claims.p claims.r₃
      (Tables.rs2 c.widths (Memory.Read.readFieldTable (src.trace d)) c.pub) :=
    congrFun read.registers (1 : Fin 3)
  have h₃ : claims.rdPreValue = Memory.Read.twoPartValue claims.p claims.r₃
      (Tables.rdPre c.widths (Memory.Read.readFieldTable (src.trace d)) c.pub) :=
    congrFun read.registers (2 : Fin 3)
  have h₄ := read.corrected
  rw [point] at h₁ h₂ h₃ h₄
  rw [MemberFields.ram_history src d ((Crossings.fromRouter y.after).sources src.records) rfl] at h₄
  apply (Verifier.Stages.Router.Cycles.Values.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨h₁.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₂.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₃.trans (CrossingRegistration.cycle_value (a := a) _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h₄.trans (congrArg₂ (· - ·) (CrossingRegistration.cycle_value (a := a) _ _ _)
      (congrArg (_ * ·) (CrossingRegistration.cycle_value (a := a) _ _ _))),
    ?_, ?_, ?_, canonical.2.2.2.2.2.2.1⟩
  · exact congrArg (fun c => c.imm) bc.1
  · exact congrArg (fun c => c.fallThroughPC) bc.1
  · exact congrArg (fun c => c.pcPlusImm) bc.1
  · exact congrArg (fun c => c.pc) bc.1
  · exact congrArg (fun c => c.nextPC) bc.1
  · exact canonical.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact congrArg (fun c => c.variant) bc.1
  · exact congrArg (fun c => c.shiftKind) bc.1
  · exact canonical.2.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact canonical.2.2.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact congrArg (fun c => c.accessKind) bc.1
  · exact congrArg (fun c => c.keyKind) bc.1
  · exact congrArg (fun c => c.branch) bc.1

end Opening

section Scale

/-- Looking up a family only tests the registered crossing. It ignores both
the trace weight and the trace coefficient supplied after the cycle batch. -/
private theorem lookup_crossing {B : OracleBundle} (xs : List (CrossingInput B))
    (g : Straddle.Family) :
    (xs.find? fun c => c.crossing.family == g).map CrossingInput.crossing =
      (xs.map CrossingInput.crossing).find? (fun c => c.family == g) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases test : c.crossing.family == g with
    | false => simpa only [List.map_cons, List.find?_cons, test, Bool.false_eq_true,
        ↓reduceIte] using ih
    | true => simp only [List.map_cons, List.find?_cons, test, Option.map_some]

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

set_option hygiene false in
local notation "original" => (CoveredCycles.integer front fit pointer route cov xs).checked
set_option hygiene false in
local notation "actual" => (CoveredCycles.joined front fit pointer route cov xs).toJoinHost

/-- A fixed slot statement determines both RAM lane weights. The later
cycle and crossing draws occur only in the trace weights. -/
private theorem same_sources (y w : CycleResult actual (original).links p)
    (eq : y.after.output.linked.statement = w.after.output.linked.statement) :
    (Crossings.fromRouter y.after).sources (original).records =
      (Crossings.fromRouter w.after).sources (original).records := by
  have fixed (u : CycleResult actual (original).links p) (g : Straddle.Family) :
      ((Crossings.fromRouter u.after).sources (original).records).weights g =
        match (actual).registered.crossings.find? (fun c => c.family == g) with
        | none => (fun _ => 0, fun _ => 0)
        | some c =>
          let t : CrossingInput B :=
            ⟨c, 0, 0, (actual).scalarAlpha u.after.output.linked.statement,
              (actual).bitPoint u.after.output⟩
          (t.lane 0, t.lane 1) := by
    have hit := lookup_crossing
      ((actual).crossingInputs u.after.output u.after.betas) g
    rw [((actual).crossingInputs_order u.after).1] at hit
    change (Crossings.fromRouter u.after g).map CrossingInput.crossing =
      (actual).registered.crossings.find? (fun c => c.family == g) at hit
    rw [← hit]
    dsimp only [Crossings.sources]
    cases found : Crossings.fromRouter u.after g with
    | none => rfl
    | some c =>
      have mem := List.mem_of_find?_eq_some (show
        ((actual).crossingInputs u.after.output u.after.betas).find?
          (fun x => x.crossing.family == g) = some c from found)
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have bit : (actual).bitPoint y.after.output = (actual).bitPoint w.after.output :=
    congrArg (fun s => Hosted.prefixHead wordBits
      (inputOf b.admitted p.frame (CoveredCycles.gathers front pointer route cov xs) s).slotPoint) eq
  refine congrArg (fun weights => (⟨(original).records, weights⟩ : MemorySources B)) ?_
  funext g
  refine (fixed y g).trans (Eq.trans ?_ (fixed w g).symm)
  rw [eq, bit]

/-- The read correction is a function of the slot statement and the datum.
A statement with no cycle return can use any coefficient. -/
theorem fixed_scale :
    ∃ scale : (actual).Statement → B.Data → F128,
      ∀ (y : CycleResult actual (original).links p) (d : B.Data),
        scale y.after.output.linked.statement d =
          Memory.Read.correctionAt (readConfig (original).native)
            (readHooks (geometry := portGeometry p.frame) (original).native
              ((Crossings.fromRouter y.after).sources (original).records))
            ((original).trace d) d (slice ((original).slotPoint y) 0 6)
            (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0) := by
  classical
  let coeff (y : CycleResult actual (original).links p) (d : B.Data) :=
    Memory.Read.correctionAt (readConfig (original).native)
      (readHooks (geometry := portGeometry p.frame) (original).native
        ((Crossings.fromRouter y.after).sources (original).records))
      ((original).trace d) d (slice ((original).slotPoint y) 0 6)
      (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0)
  let present (s : (actual).Statement) :=
    ∃ y : CycleResult actual (original).links p, y.after.output.linked.statement = s
  refine ⟨fun s => if h : present s then coeff h.choose else fun _ => 0, ?_⟩
  intro y d
  have existsY : present y.after.output.linked.statement := ⟨y, rfl⟩
  dsimp only
  rw [dite_eq_left existsY]
  let w := existsY.choose
  have eq : w.after.output.linked.statement = y.after.output.linked.statement :=
    existsY.choose_spec
  have fields : w.fields = y.fields := by
    unfold CycleResult.fields slotFields
    rw [eq]
  have slot : (original).slotPoint w = (original).slotPoint y :=
    congrArg (fun s => (inputOf b.admitted p.frame
      (CoveredCycles.gathers front pointer route cov xs) s).slotPoint) eq
  change coeff w d = coeff y d
  unfold coeff
  rw [fields, slot, same_sources front fit pointer route cov xs w y eq]

end Scale

section Post

open Ledger Ledger.Epoch1
open Router.Slots (Checked)
open Router.Slots.Virtual (VirtualOutput)
open PathBudget (atNode)

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- The memory suffix confirms the opening corrected by the read coefficient. Take any cycle
return and memory claims. Assume the routing and rank facts, the read point equation and the
input claims before the coefficients. Assume also the added and canonical column claims, the
advice equation, record preparation and the projected read. Let `z` be the read correction.
The conclusion `MemberKeys.post` then holds. The retained cycle claims hold for the opening
corrected by `z`. The key and trace weights are combined at the original betas, as on
matching keys. -/
theorem corrected_post (c : PointerCertificateView b) (d : B.Data)
    (agree : PointersAgree b d pointer) (hot : b.pointer.OneHot b.live d)
    (parity : ParityCoverage b d) (z : F128) :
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
    ProjectedRead.Input (readConfig b.bytecode) B src.trace
      (readHooks (geometry := g) b.bytecode ((Crossings.fromRouter y.after).sources src.records))
      d (y.reads b.bytecode).toInput (fun _ => (slotTarget g y.fields).getD 0) →
    z = Memory.Read.correctionAt (readConfig b.bytecode)
      (readHooks (geometry := g) b.bytecode ((Crossings.fromRouter y.after).sources src.records))
      (src.trace d) d (slice (src.slotPoint y) 0 6) (fun _ => (slotTarget g y.fields).getD 0) →
    MemberKeys.post front fit pointer route cov xs z y d := by
  intro m h src g view y cl bridge address routed ranks point before added canonical advice prep
    read scale
  let w : Reduce.Ports.Epoch1.Draws (.ofPlaced p.frame) := fun _ => 0
  let source := CoveredCycles.integer front fit pointer route cov xs
  let out := (keyBatch h src.links).joinOutput y.result
  obtain ⟨native, members⟩ := (CheckedPorts.before_iff src y cl d).mp before
  have rows : (fun j => sheetZero (view.traceRow d j)) = fieldTable (src.trace d) :=
    RecordValueChecked.same_trace src y d (committed_cells_binary b d)
  have canon := canonical.1
  rw [rows] at canon
  have base := corrected_base_opening src y d cl read native.2.1.1 address canon
  have counts := MemberFields.live_counts src y d cl w ranks (members w)
  obtain ⟨inc, shared⟩ := MemberFields.shared_opening src y d cl native.2.1.1 rows bridge added
  have links := src.live_links y d cl w ranks point (members w)
  have joined := prepared_join m source c y.after d agree hot parity prep
  have trace : src.trace d = b.trace d := source.same_trace d
  dsimp only at base
  rw [trace] at base inc scale
  subst scale
  refine ⟨⟨?_, ?_, shared, links.1, routed, ranks⟩, links.2⟩
  · let val := MemberCorrection.corrected p (Memory.Read.correctionAt (readConfig b.bytecode)
      (readHooks (geometry := g) b.bytecode ((Crossings.fromRouter y.after).sources src.records))
      (b.trace d) d (slice (src.slotPoint y) 0 6) (fun _ => (slotTarget g y.fields).getD 0))
      (h.native.view out.linked.statement) out.point d
    have adv : (h.cells out).advice = val.cells.advice := by
      funext yes
      rw [JoinHost.advice, CycleValues.adviceValue, dite_eq_left yes, bridge_mle, y.same] at advice
      exact advice
    have opened := MemberLive.native_fields (adv := (families p.frame).advice)
      out.nativeOpening val base adv counts.1 counts.2 inc
    obtain ⟨flags, classes, owns⟩ := IntegerHost.noGroups p.frame
    have ports := CrossingRegistration.empty_ports flags classes owns out.portOpening
      (h.ports.openingAt out.linked out.point d)
    exact ⟨opened, ports, opened, ports⟩
  · intro _
    rw [y.same] at joined
    exact joined

/-- **Mismatched keys are rejected up to the per-round error.** With mismatched keys the cycle
batch is tested at the corrected opening. The memory suffix is the test of that opening.

The premise `next` is a check of the suffix at every return with the statement `stmt`. -/
theorem resume (c : PointerCertificateView b) (access : FrontAccess front)
    (seed d : B.Data) (state : Prop)
    (pack : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs)
    (v : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape)
    (r : ReplayShape) (ns : List Ledger.Epoch1.Node) (z : F128) :
    let m := CoveredCycles.joined front fit pointer route cov xs
    let h := m.toJoinHost
    let src := CoveredCycles.integer front fit pointer route cov xs
    let stmt := cast pack v
    let q := CoveredCycles.remaining front
    letI : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    CycleDimensions h r →
    (¬ ∀ w, src.checked.KeyMatching stmt d w) →
    (∀ tr : OracleTranscript src.checked.checkedSpec,
      let y := ((src.checked.run stmt).eval d tr).2.1
      y.after.output.linked.statement = stmt →
      Checked ((withInteger m src c front access y).run q.spec
        (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs y)) d
        (MemberKeys.post front fit pointer route cov xs z y d) (fun _ _ => True)
        (atNode q.uniform ns)) →
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs stmt) d
      state (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform
        ((checkedCycleEvents r).flatMap Event.nodes ++ ns)) := by
  intro m h src stmt q dims mismatch next
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have run := CoveredCycles.follows front fit pointer route cov c access seed xs stmt
  have runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  have first := MemberKeys.checked front fit pointer route cov xs z r dims stmt d
  rw [src.checked.cycle_weight_error_eq dims] at first
  rw [← cycleRows_nodes]
  refine Checked.weaken (checked_split_at_batch (b := q.spec)
    (wire := (CoveredCycles.localTail front).spec)
    (src.checked.run stmt) src.checked.checkedPhases (withInteger m src c front access)
    runs run d _ ns
    (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) ns)
    first ?_) (fun keys => (mismatch keys).elim) (fun _ _ ok => ok)
  intro tr out passed
  have same : out.2.2 = d := CrossingRegistration.cycle_run_keeps_data src.checked stmt d tr
  have wire := (CrossingRegistration.cycle_wire src.checked stmt d tr passed).1
  rw [same]
  exact next tr wire

end Post

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.KeyMismatch
