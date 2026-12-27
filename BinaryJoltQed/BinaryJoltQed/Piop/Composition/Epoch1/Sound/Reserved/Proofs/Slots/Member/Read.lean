import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Memory
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.GuardBases
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProjectedRead

/-!
# Memory evidence for the reserved cycle return

A failed base restriction is charged at the read rounds. Otherwise the late
members identify both the value reports and the port endpoint vector. The
empty plan supplies all read equations directly. With occupied ports we keep
the projected claim, including its conditional RAM correction.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberRead

open Interactive Interaction PFunctor FreeM Verifier Verifier.Transcript
open Memory Router.Cycles Integer.Bridge Ledger CrossingRegistration
open Router.Slots (Checked)
open Reduce.Cycles (TableView sheetZero)
open PathBudget (atNode)
open private CrossingRegistration.NativeSlotReturn.nil_values from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
open private CrossingRegistration.read_input from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private BadCycle.carry from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.BadCycle
open private CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

/-- The empty plan has no endpoints to compare. Every occupied plan tests
the port vector together with the seven native values. -/
private theorem first_read (c : Read.ReadConfig) (B : OracleBundle)
    (bits : B.Data → Read.ReadBits c) (rp : Read.Epoch1.ReadPlan)
    (hooks : Read.PortHooks c B rp.toPortPlan) (r : Read.ReadInput c)
    (target : Option F128) (d : B.Data) :
    Checked (Read.Epoch1.readProtocol c B bits rp hooks (r, target)) d
      ((rp = [] ∧ ProjectedRead.Reads c B bits hooks d r (fun _ => target.getD 0)) ∨
        ProjectedRead.Input c B bits hooks d r (fun _ => target.getD 0))
      (fun u e => (Read.ConfiguredOutput.native rp.toPortPlan u).p = r.p ∧
        ProjectedRead.Returned c B bits rp hooks r d (fun _ => True) u e)
      (Read.configuredRoundError rp.toPortPlan c.logKRam c.logT) := by
  have carry : Read.CarriesThroughRounds (fun _ => True) :=
    ⟨fun _ _ _ => trivial, fun _ bad => (bad trivial).elim⟩
  by_cases empty : rp = []
  · refine Checked.weaken (EpochReadChecked.checked_read c B bits rp hooks r target d carry) ?_ ?_
    · rintro ⟨input, _⟩
      have reads := CrossingRegistration.read_input c B bits r target rp.toPortPlan hooks d input
      exact .inl ⟨empty, reads.rs1, reads.rs2, reads.rdPre, reads.ramRead, reads.portReads⟩
    · rintro u e ⟨point, same, values, _⟩
      refine ⟨same, CrossingRegistration.NativeSlotReturn.nil_values c B bits rp.toPortPlan
        (congrArg Read.Epoch1.ReadPlan.toPortPlan empty) hooks u d ?_, trivial⟩
      rw [point]
      exact values
  · exact Checked.weaken (ProjectedRead.checked_occupied c B bits rp hooks r target d empty carry)
      (fun h => .inr h.2.1) (fun _ _ h => h.2)

section BatchesOnTable

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (src : CycleSource host p)
    (y : CycleResult host src.links p) (d : o.bundle.Data)

/-- Either the read is known outright or the protection coefficient still
has to be interpreted at this cycle input. -/
private def Evidence : Prop :=
  let g := portGeometry p.frame
  let hooks := readHooks (geometry := g) src.native ((Crossings.fromRouter y.after).sources src.records)
  let r := (y.reads src.native).toInput
  let target := slotTarget g y.fields
  (Epoch1.readPlan g = [] ∧ ProjectedRead.Reads (readConfig src.native) o.bundle src.trace hooks d r
    (fun _ => target.getD 0)) ∨
  ProjectedRead.Input (readConfig src.native) o.bundle src.trace hooks d r
    (fun _ => target.getD 0)

open private ProjectedRead.writer_of_store ProjectedRead.empty_sources from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProjectedRead
open private Memory.Read.overlap from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Projection
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory

/-- Pointwise separation makes every summand of the projected overlap zero. -/
private theorem separated (c : Read.ReadConfig) (B : OracleBundle) (bits : B.Data → Read.ReadBits c)
    {plan : Read.PortPlan} (hooks : Read.PortHooks c B plan) (data : B.Data) (r : Read.ReadInput c)
    (sep : Read.PortReadsDisjoint c hooks (bits data) data) :
    ProjectedRead.ZeroOverlap c B bits hooks data r := by
  intro draws
  unfold Memory.Read.overlap
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases zero : hooks.readTable draws i data k j = 0
  · rw [zero, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun bit _ => ?_)
  have idle := (mul_eq_zero.mp (sep draws i k bit j)).resolve_left zero
  dsimp only
  rw [mul_assoc _ (Protocol.Tables.store _ _ _ j), idle, mul_zero, mul_zero]

/-- The read evidence gives the full read claims `ProjectedRead.Reads`, with no correction
term left. The caller must prove separation (`PortReadsDisjoint`) only for a read-only
reservation with rows in use: zero store rank and a nonzero live load. A writer tests the
overlap, and idle accessors have empty record sums. -/
theorem recover (evidence : Evidence src y d) :
    let g := portGeometry p.frame
    let sources := (Crossings.fromRouter y.after).sources src.records
    let hooks := readHooks (geometry := g) src.native sources
    let r := (y.reads src.native).toInput
    (p.frame.ranks .store = 0 → (p.frame.census .load).live ≠ 0 →
      Read.PortReadsDisjoint (readConfig src.native) hooks (src.trace d) d) →
    ProjectedRead.Reads (readConfig src.native) o.bundle src.trace hooks d r
      (fun _ => (slotTarget g y.fields).getD 0) := by
  intro g sources hooks r sep
  rcases evidence with ⟨_, eqs⟩ | projected
  · exact eqs
  suffices zero : ProjectedRead.ZeroOverlap (readConfig src.native) o.bundle src.trace hooks d r from
    (projected.recover zero).1
  by_cases store : p.frame.ranks .store = 0
  · by_cases load : (p.frame.census .load).live = 0
    · refine ProjectedRead.empty_sources (O := o.bundle) g src.native sources src.trace d r ?_
      intro f _
      change src.records f d = []
      apply List.eq_nil_of_length_eq_zero
      rw [src.records_eq d, Reduce.Ports.Epoch1.live_length]
      cases f with
      | load => exact load
      | store => exact Nat.eq_zero_of_le_zero ((p.frame.census_live_le_ranks .store).trans
          (le_of_eq store))
    · exact separated (readConfig src.native) o.bundle src.trace hooks d r (sep store load)
  · exact projected.writer (ProjectedRead.writer_of_store p.frame store)

/-- An occupied read plan leaves only the projected read input as evidence. -/
theorem input_of_occupied (evidence : Evidence src y d)
    (occupied : Epoch1.readPlan (portGeometry p.frame) ≠ []) :
    ProjectedRead.Input (readConfig src.native) o.bundle src.trace
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records))
      d (y.reads src.native).toInput (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0) := by
  rcases evidence with ⟨empty, _⟩ | input
  · exact (occupied empty).elim
  · exact input

/-- `checked` when every address has a base point. -/
private theorem checked_based {q wire : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    [u : Choreo.HasUniformChallenges wire] (pending : Prop)
    (valid : BadCycle.Valid p d) (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (next : MemoryClaims (geometry := portGeometry p.frame) src.native
      v ((Crossings.fromRouter y.after).sources src.records) → Batches o.bundle)
    (runs : ∀ cl, (next cl).Follows q)
    (h : (src.withMemory y (fun cl _ => next cl)).Follows wire)
    (rs vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec a.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (readPrice : BinaryDraws.price (s := Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs =
      Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        a.logKRam a.logT)
    (valuePrice : BinaryDraws.price (s := Value.valueEvaluationProtocolSpec a.logT
      (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Value.valueEvaluationRoundError a.logT
        (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      (CheckedPorts.BeforeCoefficients src y cl d ∧
        (LiveRanks src d →
          (∃ out, PacketClaims.Canonical v (src.nativeInput y cl out) d) ∧
          ((Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
            cl.read).p = (y.reads src.native).toInput.p → Evidence src y d → pending)))
      (fun _ _ => True) (atNode uq.uniform ns))
    (bases : ∀ address, BasePoint p.frame (p.bit d) address) :
    Checked ((src.withMemory y (fun cl _ => next cl)).run wire h) d pending
      (fun _ _ => True) (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns))) := by
  let g := portGeometry p.frame
  let plan := (Epoch1.readPlan g).toPortPlan
  let sources := (Crossings.fromRouter y.after).sources src.records
  let reads := y.reads src.native
  let target := slotTarget g y.fields
  let hooks := readHooks (geometry := g) src.native sources
  let read := Memory.Read.Epoch1.readProtocol (readConfig src.native) o.bundle src.trace
    (Epoch1.readPlan g) hooks (reads.toInput, target)
  let view := valueView (geometry := g) src.native v sources reads
  let value := fun r : Memory.Read.ConfiguredOutput (readConfig src.native) plan =>
    Memory.Value.recordProtocol _ view (Memory.Read.ConfiguredOutput.native plan r)
  let claim := fun (r : Memory.Read.ConfiguredOutput (readConfig src.native) plan)
      (z : Memory.Read.ReadOutput (readConfig src.native) ×
        Memory.Value.ValueClaims (valueTables (geometry := g) src.native v sources)) =>
    (⟨reads, target, slotTarget_present g y.fields, r, z.2⟩ :
      MemoryClaims (geometry := g) src.native v sources)
  let rest := fun r => Batches.step (value r) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim r z))
  let mid := FreeM.append (Memory.Value.valueEvaluationProtocolSpec a.logT
    (Memory.Read.writerCount plan)) fun _ => q
  have follows : ∀ r, (rest r).Follows mid := fun r =>
    ⟨q, rfl, fun z => runs (claim r z)⟩
  let um : Choreo.HasUniformChallenges mid := inferInstance
  let c := readConfig src.native
  let rp := Epoch1.readPlan g
  let K := Evidence src y d → pending
  have first := first_read c o.bundle src.trace rp hooks reads.toInput target d
  refine Checked.weaken (checked_split_at_batch (b := mid) read (PhaseMap.hosted .memoryRead 3)
    rest follows h d _ (vs.map Prod.snd ++ ns)
    (fun w => by
      have cost := (rdraws.prepend um.uniform w (vs.map Prod.snd ++ ns)).2
      rw [readPrice] at cost
      exact cost)
    (CrossingRegistration.carry_checked first K) ?_)
    (fun h => h.2 h.1) (fun _ _ ok => ok)
  intro tr rd _
  have kept : rd.2.2 = d := BadCycle.read_data c o.bundle src.trace rp hooks
    (reads.toInput, target) d tr
  let r := Read.ConfiguredOutput.native plan rd.2.1
  let report := Composition.MemoryClaims.portReport (config := c) plan rd.2.1
  let endpoints := report.endpoints = Read.portEndpoints c hooks d r.p report.draws r.aRam r.r₄
  have point : r.p = reads.toInput.p :=
    readProtocol_point c o.bundle src.trace rp hooks (reads.toInput, target) d tr
  have cells : ∀ i j, v.cells rd.2.2 i j = 0 ∨ v.cells rd.2.2 i j = 1 := by
    rw [kept]
    exact binary
  have returned := RecordValueChecked.checked_return src y d tr (endpoints ∧ K) cells
  refine Checked.weaken (checked_split_at_batch (b := q) (value rd.2.1)
      (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim rd.2.1 z)) (fun z => runs (claim rd.2.1 z))
    (follows rd.2.1) rd.2.2 _ ns
    (fun w => by
      have cost := PathBudget.atNode_prepend_binary
        (p := Value.valueEvaluationProtocolSpec a.logT
          (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
        uq.uniform w vdraws ns
      rw [valuePrice] at cost
      exact cost)
    returned ?_) ?_ (fun _ _ ok => ok)
  · intro t vals _
    have same : vals.2.2 = d := (RecordValueChecked.kept _ view r rd.2.2 t).2.trans kept
    rw [same]
    let cl := claim rd.2.1 vals.2.1
    refine Checked.weaken (later cl) ?_ (fun _ _ ok => ok)
    rintro ⟨before, recover⟩
    obtain ⟨⟨out, canonical⟩, fixed⟩ := recover (MaskedStores.ranksDecode src d valid bases)
    have parts := (CheckedPorts.before_iff src y cl d).mp before
    have vector := MaskedEndpoints.endpoints_of_members src y d cl valid bases parts.2
    have rows : (fun j => sheetZero (v.traceRow d j)) = fieldTable (src.trace d) :=
      RecordValueChecked.same_trace src y d binary
    have canon := canonical.1
    rw [rows] at canon
    have auth : RecordValueChecked.Reports src y rd.2.2 cl := by
      rw [kept]
      exact ⟨parts.1.2.1.1, ⟨out, canon⟩, vector.1⟩
    exact ⟨auth, vector.2.1, fixed point⟩
  · rintro ⟨values, vector, fixed⟩
    unfold endpoints at vector
    change r.values = Read.portTrueValues c hooks (src.trace rd.2.2) rd.2.2
      r.p r.γp r.aRam r.r₄ at values
    rw [kept, point] at values
    rw [point] at vector
    exact ⟨⟨point, kept, values, vector, trivial⟩, fixed⟩

/-- `checked` when some address has no base point. -/
private theorem checked_unbased {q wire : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    [u : Choreo.HasUniformChallenges wire] (pending : Prop)
    (next : MemoryClaims (geometry := portGeometry p.frame) src.native
      v ((Crossings.fromRouter y.after).sources src.records) → Batches o.bundle)
    (runs : ∀ cl, (next cl).Follows q)
    (h : (src.withMemory y (fun cl _ => next cl)).Follows wire)
    (rs vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec a.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (readPrice : BinaryDraws.price (s := Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs =
      Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        a.logKRam a.logT)
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      (CheckedPorts.BeforeCoefficients src y cl d ∧
        (LiveRanks src d →
          (∃ out, PacketClaims.Canonical v (src.nativeInput y cl out) d) ∧
          ((Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
            cl.read).p = (y.reads src.native).toInput.p → Evidence src y d → pending)))
      (fun _ _ => True) (atNode uq.uniform ns))
    (bases : ¬∀ address, BasePoint p.frame (p.bit d) address) :
    Checked ((src.withMemory y (fun cl _ => next cl)).run wire h) d pending
      (fun _ _ => True) (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns))) := by
  let g := portGeometry p.frame
  let plan := (Epoch1.readPlan g).toPortPlan
  let sources := (Crossings.fromRouter y.after).sources src.records
  let reads := y.reads src.native
  let target := slotTarget g y.fields
  let hooks := readHooks (geometry := g) src.native sources
  let read := Memory.Read.Epoch1.readProtocol (readConfig src.native) o.bundle src.trace
    (Epoch1.readPlan g) hooks (reads.toInput, target)
  let view := valueView (geometry := g) src.native v sources reads
  let value := fun r : Memory.Read.ConfiguredOutput (readConfig src.native) plan =>
    Memory.Value.recordProtocol _ view (Memory.Read.ConfiguredOutput.native plan r)
  let claim := fun (r : Memory.Read.ConfiguredOutput (readConfig src.native) plan)
      (z : Memory.Read.ReadOutput (readConfig src.native) ×
        Memory.Value.ValueClaims (valueTables (geometry := g) src.native v sources)) =>
    (⟨reads, target, slotTarget_present g y.fields, r, z.2⟩ :
      MemoryClaims (geometry := g) src.native v sources)
  let rest := fun r => Batches.step (value r) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim r z))
  let mid := FreeM.append (Memory.Value.valueEvaluationProtocolSpec a.logT
    (Memory.Read.writerCount plan)) fun _ => q
  have follows : ∀ r, (rest r).Follows mid := fun r =>
    ⟨q, rfl, fun z => runs (claim r z)⟩
  let um : Choreo.HasUniformChallenges mid := inferInstance
  let c := readConfig src.native
  let rp := Epoch1.readPlan g
  have first := EpochReadChecked.checked_restriction c o.bundle src.trace rp hooks
    reads.toInput target d (BaseRestriction.carries p.frame (p.bit d))
  refine Checked.weaken (checked_split_at_batch (b := mid) read (PhaseMap.hosted .memoryRead 3)
    rest follows h d _ (vs.map Prod.snd ++ ns)
    (fun w => by
      have cost := (rdraws.prepend um.uniform w (vs.map Prod.snd ++ ns)).2
      rw [readPrice] at cost
      exact cost) first ?_)
    (fun initial => (bases (BaseRestriction.initial.mp initial)).elim) (fun _ _ ok => ok)
  intro tr rd _
  have kept : rd.2.2 = d := BadCycle.read_data c o.bundle src.trace rp hooks
    (reads.toInput, target) d tr
  let r := Read.ConfiguredOutput.native plan rd.2.1
  let test := BaseRestriction p.frame (p.bit d) (List.ofFn (Fin.append r.aRam r.r₄))
  refine checked_split_at_batch (b := q) (value rd.2.1) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim rd.2.1 z)) (fun z => runs (claim rd.2.1 z))
    (follows rd.2.1) rd.2.2 _ ns (fun w => PathBudget.atNode_prepend_binary uq.uniform w vdraws ns)
    (BadCycle.carry (value rd.2.1) rd.2.2 test (BinaryDraws.price vs)) ?_
  intro t vals _
  have same : vals.2.2 = d := (RecordValueChecked.kept _ view r rd.2.2 t).2.trans kept
  rw [same]
  let cl := claim rd.2.1 vals.2.1
  refine Checked.weaken (later cl) ?_ (fun _ _ ok => ok)
  intro claims
  exact BaseRestriction.of_late (data := p.bit d) (native := src.native)
    y src.records cl ((CheckedPorts.before_iff src y cl d).mp claims.1).2

/-- Transport an obligation from the evaluated memory returns. The implication
out of the read input is fixed before both memory batches. -/
private theorem checked {q wire : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    [u : Choreo.HasUniformChallenges wire] (pending : Prop)
    (valid : BadCycle.Valid p d) (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (next : MemoryClaims (geometry := portGeometry p.frame) src.native
      v ((Crossings.fromRouter y.after).sources src.records) → Batches o.bundle)
    (runs : ∀ cl, (next cl).Follows q)
    (h : (src.withMemory y (fun cl _ => next cl)).Follows wire)
    (rs vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec a.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (readPrice : BinaryDraws.price (s := Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs =
      Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        a.logKRam a.logT)
    (valuePrice : BinaryDraws.price (s := Value.valueEvaluationProtocolSpec a.logT
      (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Value.valueEvaluationRoundError a.logT
        (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      (CheckedPorts.BeforeCoefficients src y cl d ∧
        (LiveRanks src d →
          (∃ out, PacketClaims.Canonical v (src.nativeInput y cl out) d) ∧
          ((Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
            cl.read).p = (y.reads src.native).toInput.p → Evidence src y d → pending)))
      (fun _ _ => True) (atNode uq.uniform ns)) :
    Checked ((src.withMemory y (fun cl _ => next cl)).run wire h) d pending
      (fun _ _ => True) (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns))) := by
  by_cases bases : ∀ address, BasePoint p.frame (p.bit d) address
  · exact checked_based src y d pending valid binary next runs h rs vs ns rdraws vdraws
      readPrice valuePrice later bases
  · exact checked_unbased src y d pending next runs h rs vs ns rdraws vdraws readPrice later
      bases

end BatchesOnTable

open Hosted
open Reduce.Ports.Epoch1 (placedRows)
open Reduce.Ports.Epoch1 (Geometry crossingShapes portProtocolSpec)
open PathBudget (atNode)
open Verifier.Stages.Reduce.Cycles (degree)
open private IntegerHost.finishMoves IntegerHost.integer_finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerSchedule

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (m : MJoin v) (s : IntegerSource m p) (y : CycleResult m.toJoinHost s.checked.links p)

/-- The actual record preparation and read input close the obligation at
the matching bytecode and canonical openings on this transcript. The suffix tests `pending`.
`conclude` derives `pending` from the facts the caller may use. These are the ranks, the read
point equation and the input claims before the coefficients. They also include the added,
canonical and delta packet claims, the advice equation and the read evidence. Record
preparation must also hold. -/
theorem checked_suffix (c : PointerCertificateView v)
    (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data)
    (rs vs : List PublicRows.Row)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (readPrice : BinaryDraws.price (s := Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
    (valuePrice : BinaryDraws.price (s := Value.valueEvaluationProtocolSpec v.admitted.logT
      (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Value.valueEvaluationRoundError v.admitted.logT
        (Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
    (pending : Prop) (valid : BadCycle.Valid p d)
    (conclude :
      let view := committedTable v
      let src := s.checked
      let x := m.toJoinHost.cyclePoint y.after.output
      ∀ (prep : RecordPreparation v c (Integer.Bridge.readPlan v).length)
        (cl : MemoryClaims (geometry := portGeometry p.frame) v.bytecode view
          ((Crossings.fromRouter y.after).sources src.records))
        (out : src.BytecodeResult [integerRecord m y.after prep]),
        LiveRanks src d →
        (Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
          cl.read).p = (y.reads src.native).toInput.p →
        CheckedPorts.BeforeCoefficients src y cl d →
        PacketClaims.Added view (src.addedColumns y (fun _ => integerColumn m y.after prep)) d x →
        out.address.points = (src.bytecode y cl).base.points →
        PacketClaims.Canonical view (src.nativeInput y cl out.address) d →
        PacketClaims.Delta (src.packet y cl out.ports.draws out.ports.point out.ports.fields)
          (placedRows p.frame (p.bit d)) →
        m.toJoinHost.advice y.after.output = Integer.multilinearAt x (v.adviceTable d) →
        Evidence src y d →
        (m.mInput y.after.output y.after.outcome, d) ∈ recordPreparationInputLanguage v c m.weights
          (m.toJoinHost.bitPoint y.after.output) x (Integer.Bridge.readPlan v).get →
        pending)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (runs : (withInteger m s c front access y).Follows wire) :
    let g := Geometry.ofPlaced p.frame
    let view := committedTable v
    let width := 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame)
    let rows := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
      BytecodeRows.hostRows (addressShape v.admitted) (recordShape v c :: crossingShapes g))
    let ns := (OpeningRows.window view view.grows).map Prod.snd
    let last := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++ ns)
    Checked ((withInteger m s c front access y).run wire runs) d
      pending (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        (rs.map Prod.snd ++ (vs.map Prod.snd ++ (rows.map Prod.snd ++ last))))) := by
  intro g view width rows ns last
  let reads := Integer.Bridge.readPlan v
  let x := m.toJoinHost.cyclePoint y.after.output
  let input := m.mInput y.after.output y.after.outcome
  let plan := (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
  let finish := IntegerHost.finishMoves (tableWindows v.bytecode view (portGeometry p.frame))
    p.frame (registeredWindows v reads front.front.endpoints) access.opening.hasAuxiliary
  let joint := (Moves.batch (OracleProtocolSpec.challenge s.checked.AddressCoefficients
    (FreeM.append (portProtocolSpec g (addressShape v.admitted) [recordShape v c])
      fun _ => OracleProtocolSpec.done))).followedBy finish
  let mem := (Moves.batch (Memory.Read.configuredProtocolSpec plan v.admitted.logKRam
    v.admitted.logT)).followedBy ((Moves.batch (Memory.Value.valueEvaluationProtocolSpec
      v.admitted.logT (Memory.Read.writerCount plan))).followedBy joint)
  let _ : Choreo.HasUniformChallenges joint.spec := ⟨joint.uniform⟩
  let _ : Choreo.HasUniformChallenges mem.spec := ⟨mem.uniform⟩
  let next := fun (prep : RecordPreparation v c reads.length)
      (cl : MemoryClaims (geometry := portGeometry p.frame) v.bytecode view
        ((Crossings.fromRouter y.after).sources s.checked.records)) =>
    s.checked.withBytecode y cl [integerRecord m y.after prep] fun out =>
      let pointer := integerTensors m y.after prep (shapes := crossingShapes g) out.hosted
      let advice := front.front.endpoints.advice.map (front.physical.adviceClaim view)
      s.checked.finish y cl out.address (fun _ => ⟨integerColumn m y.after prep, pointer ++ advice⟩)
        out.ports.draws out.ports.point out.ports.fields access.opening
  have follows : ∀ prep cl, (next prep cl).Follows joint.spec := fun prep cl =>
    ⟨finish.spec, rfl, IntegerHost.integer_finish m s c front access y prep cl⟩
  let rest := fun z : RecordPreparationInput v.sourceCount reads.length ×
      RecordPreparation v c reads.length =>
    s.checked.withMemory y (fun cl _ => next z.2 cl)
  have runsMem : ∀ z, (rest z).Follows mem.spec := by
    intro z
    exact Batches.follows_step rfl fun _ => Batches.follows_step rfl fun _ => follows z.2 _
  let later := rs.map Prod.snd ++ (vs.map Prod.snd ++ (rows.map Prod.snd ++ last))
  let K := (input, d) ∈ recordPreparationInputLanguage v c m.weights
    (m.toJoinHost.bitPoint y.after.output) x reads.get → pending
  refine Checked.weaken (checked_split_at_batch (b := mem.spec) (prepareSharedRecords v c x reads.length input)
    (recordPhaseId v c reads.length) rest runsMem runs d _ later
    (fun w => preparation_price_split c reads.length mem.uniform w later)
    (CrossingRegistration.carry_checked (record_preparation_checked m c y.after d) K) ?_)
    (fun h => h.2 h.1) (fun _ _ ok => ok)
  rintro ⟨contribution, draws, ⟨⟩⟩ result _
  let prep := result.2.1.2
  refine checked s.checked y d (q := joint.spec) _ valid (committed_cells_binary v d)
    (next prep) (follows prep) (runsMem result.2.1) rs vs (rows.map Prod.snd ++ last)
    rdraws vdraws readPrice valuePrice ?_
  intro cl
  refine Checked.weaken (bytecode_preparation_checked m s y cl prep front access d (wire := joint.spec)
    (follows prep cl)) ?_ (fun _ _ ok => ok)
  rintro ⟨⟨output, advice, before, added, out, points, canonical, delta⟩, _⟩
  refine ⟨before, fun ranks => ⟨⟨out.address, canonical⟩, ?_⟩⟩
  intro point evidence
  exact ⟨output, conclude prep cl out ranks point before added points canonical delta advice evidence⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberRead
