import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Separation
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Corrected

/-!
# The crossing key draw before read separation

For a fixed slot return the load-only memory read can open the RAM word minus a
multiple of the protection residual. Use that source in the memory product.
The verifier and the key members stay unchanged. Their draw therefore still tests key
matching before any use of separation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Interaction PFunctor FreeM Verifier Verifier.Transcript
open Router.Cycles Integer.Bridge Integer.Bridge.AdapterProofs
open Protocol.EvalContext (slice)
open Configured.LinkProof (adjust)
open CrossingRegistration
open Router.Slots (Checked)
open Reduce.Ports (occupiedFamilies)
open scoped ENNReal
open private Native.joined_part Native.scalar_only Native.scalar_term Native.load_cell
  Native.store_cell from BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {a : Admitted} {o : ConfiguredOracles a} {view : Reduce.Cycles.TableView a o.bundle}
  {place : Placement view} (p : Native o place) (c : F128)

private theorem adjusted_sources (route : Straddle.Family → ℕ → ℕ)
    (sources : ∀ g ∈ p.registered.crossings, ∀ d,
      g.source d = (Placed.fixed place p.program route).trace d g.family.valueSource)
    (x : Input a) (point : Fin a.logT → F128) (d : o.bundle.Data) (z : F128) :
    (Join.crossingProvider (logT := a.logT) p.load p.store).SourcesAgree d
      (slice x.slotPoint 0 6) point (adjust (p.opening x point d).cells z).expanded := by
  let b := slice x.slotPoint 0 6
  let v := adjust (p.opening x point d).cells z
  intro term
  rcases Native.scalar_term p.load p.store d b point v.expanded term with
    ⟨g, member, source, value⟩ | ⟨g, member, source, value⟩
  · have present : (p.load.map (·.table.logRecords)).isSome = true := by
      simp [Option.mem_def.mp member]
    have registered : g ∈ p.registered.crossings :=
      List.mem_append_left p.store.toList (Option.mem_toList.mpr member)
    rw [value, source, sources g registered d, p.loadKind g member, Native.load_cell v present]
    exact (Placed.load_source place p.program route d b point).symm
  · have registered : g ∈ p.registered.crossings :=
      List.mem_append_right p.load.toList (Option.mem_toList.mpr member)
    rw [value, source, sources g registered d, p.storeKind g member, Native.store_cell v]
    exact (Placed.store_source place p.program route d b point).symm

open Ledger Ledger.Epoch1
open CrossingWeight (Combined)
open Memory.Bytecode.HostComposition (errors)

/-- **A failed key match is caught by the cycle run.** If key matching fails for at least one
vector of link draws, the cycle run from a false assertion checks the adjusted native openings,
the port and crossing openings, and the combined weights at the cycle weight error. -/
theorem adjusted_cycle {shape : ReplayShape} (dims : CycleDimensions p.host shape)
    (route : Straddle.Family → ℕ → ℕ)
    (sources : ∀ g ∈ p.registered.crossings, ∀ d,
      g.source d = (Placed.fixed place p.program route).trace d g.family.valueSource)
    (stmt : p.Statement) (d : o.bundle.Data) (bad : ¬ ∀ r, p.source.KeyMatching stmt d r) :
    let k := keyBatch p.host p.source.links
    let opening := fun (s : p.Statement) (point : Fin a.logT → F128) (data : o.bundle.Data) =>
      let x := p.input s
      let z := c * tableAt a (Memory.Read.protectedResidual (readConfig p.program) (p.trace data))
        (slice x.slotPoint 0 6) point
      {p.opening x point data with cells := adjust (p.opening x point data).cells z}
    let keep := fun (r : k.batch.Out) (data : o.bundle.Data) =>
      let out := k.joinOutput r
      out.nativeOpening = opening out.linked.statement out.point data ∧
      out.portOpening = p.host.ports.openingAt out.linked out.point data ∧
      (k.crossing r).cells = (p.source.links.openingAt out.linked out.point data).cells ∧
      p.source.pending (p.input out.linked.statement).slotPoint out.linked.links data ∧
      Route p.source data ∧ LiveRanks p.source data
    Checked (p.source.run stmt) d False
      (fun y data => keep y.result data ∧ Combined p.source y.result data y.after.betas)
      (cycleWeightError p.source (nodeError (phaseLoss shape.linkGroups))) := by
  obtain ⟨members, terminal⟩ := corrected_routers p fun _ _ => c
  have run := corrected_cycle p dims members (fun s point data =>
      let x := p.input s
      let z := c * tableAt a (Memory.Read.protectedResidual (readConfig p.program) (p.trace data))
        (slice x.slotPoint 0 6) point
      {p.opening x point data with cells := adjust (p.opening x point data).cells z})
    terminal (fun _ l x d pair mem => by
      obtain ⟨provider, bits⟩ := Native.joined_part (domain := ⟨a.logT⟩) (exit := p.host.exit)
        p.registered l.statement pair mem
      rw [Native.scalar_only p.load p.store pair.1 provider, bits]
      exact adjusted_sources p route sources (p.input l.statement) x d _) stmt d
  rw [eq_false bad] at run
  exact run

open JoinHost (CrossingInput)
open Reduce.Cycles (CanonicalClaimsHold pointOf sheetZero)
open private CrossingRegistration.ram_history CrossingRegistration.cycle_value
  CrossingRegistration.shared_opening CrossingRegistration.native_fields
  CrossingRegistration.empty_ports from BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private Native.noPortGroups from BinaryJoltQed.Piop.Composition.Defs.Reduction.Native
open private low_bits from BinaryJoltQed.Piop.Composition.Proofs.Interfaces

section Fixed

private theorem same_sources (y w : CycleResult p.host p.source.links place)
    (eq : y.after.output.linked.statement = w.after.output.linked.statement) :
    (Crossings.fromRouter y.after).sources p.source.records =
      (Crossings.fromRouter w.after).sources p.source.records := by
  let clearTrace := fun (e : CrossingInput o.bundle) => {e with traceScale := 0, pushedTrace := 0}
  let entries := fun (u : p.host.AfterBatch) => p.host.crossingInputs u.output u.betas
  have fixed (u : p.host.AfterBatch) :
      (entries u).map clearTrace = p.host.registered.crossings.map (fun g =>
        (⟨g, 0, 0, p.host.scalarAlpha u.output.linked.statement, p.host.bitPoint u.output⟩ :
          CrossingInput o.bundle)) := by
    rw [← (p.host.crossingInputs_order u).1, List.map_map]
    simp only [entries, JoinHost.crossingInputs, List.map_map]
    rfl
  have bits : p.host.bitPoint y.after.output = p.host.bitPoint w.after.output :=
    congrArg (fun st : p.Statement => Hosted.prefixHead wordBits (p.input st).slotPoint) eq
  have equal : (entries y.after).map clearTrace = (entries w.after).map clearTrace := by
    rw [fixed, fixed, bits, eq]
  refine congrArg (MemorySources.mk p.source.records) ?_
  funext f
  have lookup := congrArg (List.find? (fun e : CrossingInput o.bundle =>
    e.crossing.family == f)) equal
  rw [List.find?_map, List.find?_map] at lookup
  change (Crossings.fromRouter y.after f).map clearTrace =
    (Crossings.fromRouter w.after f).map clearTrace at lookup
  generalize Crossings.fromRouter y.after f = left at lookup ⊢
  generalize Crossings.fromRouter w.after f = right at lookup ⊢
  cases left <;> cases right
  · rfl
  · cases lookup
  · cases lookup
  · have lanes := congrArg (fun e : CrossingInput o.bundle => (e.lane 0, e.lane 1))
      (Option.some.inj lookup)
    exact lanes

/-- **One read correction per statement.** Every cycle result with a given statement has the
same read correction coefficient. -/
theorem fixed_correction (stmt : p.Statement) (d : o.bundle.Data) :
    ∃ coeff : F128, ∀ y : CycleResult p.host p.source.links place,
      y.after.output.linked.statement = stmt →
      coeff = Memory.Read.correctionAt (readConfig p.program)
        (readHooks (geometry := portGeometry place.frame) p.program
          ((Crossings.fromRouter y.after).sources p.source.records))
        (p.trace d) d (y.reads p.program).toInput.p
        (fun _ => (slotTarget (portGeometry place.frame) y.fields).getD 0) := by
  by_cases existsResult : ∃ w : CycleResult p.host p.source.links place,
      w.after.output.linked.statement = stmt
  case neg => exact ⟨0, fun y hy => (existsResult ⟨y, hy⟩).elim⟩
  obtain ⟨w, rfl⟩ := existsResult
  refine ⟨Memory.Read.correctionAt (readConfig p.program)
    (readHooks (geometry := portGeometry place.frame) p.program
      ((Crossings.fromRouter w.after).sources p.source.records))
    (p.trace d) d (w.reads p.program).toInput.p
    (fun _ => (slotTarget (portGeometry place.frame) w.fields).getD 0), ?_⟩
  intro y eq
  have fields : y.fields = w.fields := by
    unfold CycleResult.fields slotFields
    rw [eq]
  have bits : (y.reads p.program).toInput.p = (w.reads p.program).toInput.p :=
    congrArg (fun st : p.Statement => fun i : Fin 6 =>
      (p.input st).slotPoint (Fin.castLE (by decide) i)) eq
  rw [same_sources p y w eq, bits, fields]

end Fixed

section Cells

variable (plan : Native o place) (y : CycleResult plan.host plan.source.links place)
    (d : o.bundle.Data)
    (m : MemoryClaims (geometry := portGeometry place.frame) plan.source.native view
      ((Crossings.fromRouter y.after).sources plan.source.records))

/-- The kind-factor claims of the bytecode openings read fixed slices of the slot point. -/
private theorem kind_openings {native : Memory.Bytecode.NativeConfiguration a}
    {points : Memory.Bytecode.Points a} {bits : BitTable a} {claims}
    (h : claims = Memory.Bytecode.configuredOpeningsAt a native points bits) :
    claims.variant = tableAt a (Protocol.Tables.variant a.widths (fieldTable bits) native.pub)
        (slice points.x 10 6) points.r₃ ∧
      claims.shiftKind = tableAt a (Protocol.Tables.shiftKind a.widths (fieldTable bits)
        native.pub) (slice points.x 12 3) points.r₃ ∧
      claims.accessKind = tableAt a (Protocol.Tables.accessKind a.widths (fieldTable bits)
        native.pub) (slice points.x 11 4) points.r₃ ∧
      claims.keyKind = tableAt a (Protocol.Tables.keyKind a.widths (fieldTable bits) native.pub)
        (slice points.x 14 3) points.r₃ := by
  subst h
  obtain ⟨v, s, acc, key⟩ :=
    (Memory.Bytecode.bytecodeContext a points (fun _ => 0) (fun _ => 0)).factorPoint_eq_slice
  exact ⟨congrArg (tableAt a _ · points.r₃) v, congrArg (tableAt a _ · points.r₃) s,
    congrArg (tableAt a _ · points.r₃) acc, congrArg (tableAt a _ · points.r₃) key⟩

private theorem adjusted_base
    (coeff : F128)
    (fixed : coeff = Memory.Read.correctionAt (readConfig plan.program)
      (readHooks (geometry := portGeometry place.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      (plan.trace d) d (y.reads plan.program).toInput.p
      (fun _ => (slotTarget (portGeometry place.frame) y.fields).getD 0))
    (read : ProjectedRead.Input (readConfig plan.program) o.bundle plan.trace
      (readHooks (geometry := portGeometry place.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      d (y.reads plan.program).toInput (fun _ => (slotTarget (portGeometry place.frame) y.fields).getD 0))
    (bc : Memory.Bytecode.ConfiguredClaimsHold a plan.source.native (bytecodeOccupancy place.frame)
      (plan.source.bytecode y m) (plan.trace d))
    (output : Memory.Bytecode.ConfiguredOutput a plan.source.native (bytecodeOccupancy place.frame))
    (canonical : CanonicalClaimsHold (plan.source.nativeInput y m output)
      (fieldTable (plan.trace d))) :
    let out := (keyBatch plan.host plan.source.links).joinOutput y.result
    (plan.host.cells out).base =
      (adjust (plan.opening (plan.input out.linked.statement) out.point d).cells
        (coeff * tableAt a (Memory.Read.protectedResidual (readConfig plan.program) (plan.trace d))
          (slice (plan.input out.linked.statement).slotPoint 0 6) out.point)).base := by
  dsimp only
  rw [← y.same]
  have unpack {n : ℕ} (x : Fin n → F128) : pointOf (Vector.ofFn x) = x := by
    funext i
    simp [pointOf]
  unfold CanonicalClaimsHold at canonical
  simp only [CycleSource.nativeInput, unpack] at canonical
  have point : (y.reads plan.program).toInput.p = slice (plan.source.slotPoint y) 0 6 :=
    low_bits (plan.source.slotPoint y)
  have h₁ := congrFun read.registers 0
  have h₂ := congrFun read.registers 1
  have h₃ := congrFun read.registers 2
  simp only [Memory.Read.registerClaims, Memory.Read.registerValues, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h₁ h₂ h₃
  have h₄ := read.corrected
  rw [← fixed] at h₄
  rw [point] at h₁ h₂ h₃ h₄
  rw [CrossingRegistration.ram_history plan d
    ((Crossings.fromRouter y.after).sources plan.source.records) rfl] at h₄
  apply (Verifier.Stages.Router.Cycles.Values.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨h₁.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₂.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₃.trans (CrossingRegistration.cycle_value (a := a) _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h₄.trans (congrArg₂ (· - ·) (CrossingRegistration.cycle_value (a := a) _ _ _)
      (congrArg (coeff * ·) (CrossingRegistration.cycle_value (a := a) _ _ _))),
    ?_, ?_, ?_, canonical.2.2.2.2.2.2.1⟩
  · exact congrArg (fun c => c.imm) bc.1
  · exact congrArg (fun c => c.fallThroughPC) bc.1
  · exact congrArg (fun c => c.pcPlusImm) bc.1
  · exact congrArg (fun c => c.pc) bc.1
  · exact congrArg (fun c => c.nextPC) bc.1
  · exact canonical.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact (kind_openings bc.1).1
  · exact (kind_openings bc.1).2.1
  · exact canonical.2.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact canonical.2.2.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact (kind_openings bc.1).2.2.1
  · exact (kind_openings bc.1).2.2.2
  · exact congrArg (fun c => c.branch) bc.1

end Cells

section Memory

open Memory
open MemoryCarry (moves cost Protects)
open private NativeSlotReturn.finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
open private MemoryCarry.value_step from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.MemoryCarry
open private CrossingRegistration.checked_step CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

variable {f : Spec.Epoch1.PlacedHeader}
    {ht : f.logT = a.logT} {hr : f.logKRam = a.logKRam} {hw : f.widths = a.widths}
    (plan : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (y : CycleResult plan.host plan.source.links (Original.placement f a ht hr hw))
    (d : f.Sheets)

private theorem projected_step (occ : occupiedFamilies (portGeometry f) ≠ [])
    (valid : BadCycle.Valid (Original.placement f a ht hr hw) d)
    (good : ∀ address, BasePoint f ((Original.placement f a ht hr hw).bit d) address)
    (G : Prop)
    (bridge : MemoryCarry.AtReturns plan y d True
      (ProjectedRead.Input (readConfig plan.program) (Original.bundle f) plan.trace
        (readHooks (geometry := portGeometry f) plan.program
          ((Crossings.fromRouter y.after).sources plan.source.records))
        d (y.reads plan.program).toInput (fun _ => (slotTarget (portGeometry f) y.fields).getD 0) → G)
      True) :
    Protects plan y d G := by
  unfold Protects
  intro rest h
  let _ : Choreo.HasUniformChallenges (moves plan).spec := ⟨(moves plan).uniform⟩
  let tail := BytecodeFinish.schedule plan.source
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let g := portGeometry f
  let rp := readPlan g
  let ports := rp.toPortPlan
  let c := readConfig plan.program
  let src := (Crossings.fromRouter y.after).sources plan.source.records
  let hooks := readHooks (geometry := g) plan.program src
  let reads := y.reads plan.program
  let target := slotTarget g y.fields
  let read := Read.Epoch1.readProtocol c (Original.bundle f) plan.source.trace rp hooks
    (reads.toInput, target)
  let v := valueView (geometry := g) plan.program (Original.table f a) src reads
  let attach := fun (u : Read.ConfiguredOutput c ports)
      (values : Value.ValueClaims (valueTables (geometry := g) plan.program (Original.table f a)
        src)) =>
    (⟨reads, target, slotTarget_present g y.fields, u, values⟩ :
      MemoryClaims (geometry := g) plan.program (Original.table f a) src)
  let value := fun u : Read.ConfiguredOutput c ports =>
    Batches.applyBatch (Value.recordProtocol _ v) (Read.ConfiguredOutput.native ports u)
      (PhaseMap.hosted .memoryValue 2)
      (fun z => BytecodeFinish.batches plan.source y (attach u z.2) plan.absent)
  let q := FreeM.append (Value.valueEvaluationProtocolSpec a.logT (Read.writerCount ports))
    fun _ => tail.spec
  have runs : ∀ u, (value u).Follows q := fun u =>
    ⟨tail.spec, rfl, fun z => BytecodeFinish.follows plan.source y (attach u z.2) plan.absent⟩
  have trivialCarry : Read.CarriesThroughRounds (fun _ => True) :=
    ⟨fun _ _ _ => trivial, fun _ bad => (bad trivial).elim⟩
  have first := ProjectedRead.checked_reservations plan y d occ trivialCarry
  let K := ProjectedRead.Input c (Original.bundle f) plan.trace hooks d reads.toInput
    (fun _ => target.getD 0) → G
  let later := errors (Value.valueEvaluationRoundError a.logT (Read.writerCount ports))
    (BytecodeFinish.combinedErrors plan.source)
  refine Checked.weaken (CrossingRegistration.checked_step (q := q) (schedule := (moves plan).spec)
    read (PhaseMap.hosted .memoryRead 3) value runs h d
    (err := Read.configuredRoundError ports a.logKRam a.logT) later (cost plan)
    (fun _ => rfl) (CrossingRegistration.carry_checked first K) ?_) ?_ (fun _ _ ok => ok)
  · intro tr rd passed
    have stable : rd.2.2 = d := EpochReadChecked.read_stable c (Original.bundle f)
      plan.source.trace rp hooks reads.toInput target d tr
    refine Checked.weaken (MemoryCarry.value_step plan y d valid good (NativeSlotReturn.finish plan y d) bridge tr passed
      (runs rd.2.1)) ?_ (fun _ _ ok => ok)
    rintro ⟨values, vector, fixed, _⟩
    exact ⟨⟨stable, values, vector, trivial⟩, fixed⟩
  · exact fun ⟨⟨_, input, _⟩, recover⟩ => recover input

/-- **The memory route checks the adjusted openings and combined weights.** With the read correction
coefficient fixed for this result, the memory route protects the native opening adjusted by
that coefficient, the port and crossing openings, and the combined weights. -/
theorem adjusted_memory (occ : occupiedFamilies (portGeometry f) ≠ [])
    (route : Route plan.source d)
    (valid : BadCycle.Valid (Original.placement f a ht hr hw) d)
    (good : ∀ address, BasePoint f ((Original.placement f a ht hr hw).bit d) address)
    (coeff : F128)
    (fixed : coeff = Read.correctionAt (readConfig plan.program)
      (readHooks (geometry := portGeometry f) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      (plan.trace d) d (y.reads plan.program).toInput.p
      (fun _ => (slotTarget (portGeometry f) y.fields).getD 0)) :
    let k := keyBatch plan.host plan.source.links
    let out := k.joinOutput y.result
    let x := plan.input out.linked.statement
    let z := coeff * tableAt a (Read.protectedResidual (readConfig plan.program) (plan.trace d))
      (slice x.slotPoint 0 6) out.point
    let want := plan.opening x out.point d
    Protects plan y d
      ((out.nativeOpening = {want with cells := adjust want.cells z} ∧
        out.portOpening = plan.host.ports.openingAt out.linked out.point d ∧
        (k.crossing y.result).cells = (plan.source.links.openingAt out.linked out.point d).cells ∧
        plan.source.pending x.slotPoint out.linked.links d ∧ Route plan.source d ∧
        LiveRanks plan.source d) ∧ Combined plan.source y.result d y.after.betas) := by
  intro k out x z want
  refine projected_step plan y d occ valid good _ ?_
  unfold MemoryCarry.AtReturns
  intro g rp src hooks reads target v trRead trValue rd r values m
    _readOk _stable point _valueOk _record _same before retained prior
  refine ⟨fun read => ?_, fun _ => prior⟩
  have ranks : LiveRanks plan.source d := MaskedStores.ranksDecode plan.source d valid good
  obtain ⟨native, allMembers⟩ := (CheckedPorts.before_iff plan.source y m d).mp before
  obtain ⟨columns, report, _, canonical, _⟩ := retained
  let draws := report.ports.draws
  have links := plan.source.live_links y d m draws ranks point (allMembers draws)
  have counts := plan.live_counts y d m draws ranks (allMembers draws)
  have rows : (fun j => sheetZero ((Original.table f a).traceRow d j)) =
      fieldTable (plan.trace d) :=
    RecordValueChecked.same_trace plan.source y d (Original.binary f a d)
  obtain ⟨inc, shared⟩ := CrossingRegistration.shared_opening plan y d m native.2.1.1 rows
    (fun _ => none) columns
  have fields := canonical.1
  rw [rows] at fields
  have base := adjusted_base plan y d m coeff fixed read native.2.1.1 report.address fields
  have cells := CrossingRegistration.native_fields out.nativeOpening
    {want with cells := adjust want.cells z} base counts.1 counts.2 inc
  obtain ⟨hf, hc, ho⟩ := Native.noPortGroups plan.load plan.store
  have ports := CrossingRegistration.empty_ports hf hc ho out.portOpening
    (plan.host.ports.openingAt out.linked out.point d)
  exact ⟨⟨cells, ports, shared, links.1, route, ranks⟩, links.2⟩

end Memory

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
