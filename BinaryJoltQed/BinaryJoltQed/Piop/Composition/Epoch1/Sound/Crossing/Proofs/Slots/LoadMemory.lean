import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Correction
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ResumedStore
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Placement.Agreement
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProjectedRead

/-!
# The memory return with only load reservations

Without a writer the first pass through memory retains the corrected RAM
opening. Once the key identities are available, every virtual accessor
points at a load. Its native store selector vanishes, so the full read
claim and the port exit follow on the same sheets.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Interaction PFunctor FreeM Verifier Verifier.Transcript
open CrossingRegistration
open ActualGather (Result exitOf)
open ActualGather.NoM (selected statement)
open Router.Slots (Checked)
open Router.Slots.Virtual (honestPortFields)
open Reduce.Ports (occupiedFamilies)
open Memory
open Memory.Bytecode.HostComposition (errors)
open Memory.Read.Epoch1 (readTable_toPortPlan readShare)
open MemoryCarry (AtReturns Protects cost moves ReadTruth)
open Straddle (Family TableKeyLinkAt)
open private MemoryCarry.Finish MemoryCarry.value_step from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.MemoryCarry
open private CrossingRegistration.checked_step CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private CrossingRegistration.reader_mem from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Configured.StraddlePlacement.load_gate from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Placement.Agreement
open private Straddle.decode_kind from BinaryJoltQed.Piop.Straddle.Proofs.Link
open private Straddle.pair_fields from BinaryJoltQed.Piop.Straddle.Proofs.KeyLink.Agreement

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {a : Admitted} {f : Spec.Epoch1.PlacedHeader}
    {ht : f.logT = a.logT} {hr : f.logKRam = a.logKRam} {hw : f.widths = a.widths}

section Read

variable (plan : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (y : CycleResult plan.host plan.source.links (Original.placement f a ht hr hw))
    (d : f.Sheets)

/-- The last bytecode check has no earlier store opening to retain. -/
private theorem load_finish : MemoryCarry.Finish plan y d True := by
  intro m
  let tail := BytecodeFinish.schedule plan.source
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  exact Checked.weaken (BytecodeFinish.checked_bytecode_finish plan.source y m plan.absent d)
    (fun reports => ⟨reports, trivial⟩) (fun _ _ yes => yes)

/-- A reader's virtual table is the read share of its family's records. -/
private theorem hooks_virtualRead {B : OracleBundle} {g : Reduce.Ports.PortGeometry}
    (native : Bytecode.NativeConfiguration a)
    (src : MemorySources B) (accessor) (data : B.Data) (k) (j) :
    (readHooks (geometry := g) native src).virtualRead accessor data k j =
      readShare (src.records (readerFamily g accessor) data)
        (src.reads (readerFamily g accessor) data).memoryWeight k.val j.val :=
  rfl

/-- A selected load record cannot overlap a native store. The kind code
alone identifies the access, independently of the old RAM words. -/
private theorem load_separated (absent : f.ranks .store = 0)
    (chunks : Protocol.ChunksOneHot a.widths (Read.readFieldTable (plan.trace d)))
    (keys : ∀ family α b u, TableKeyLinkAt a.logT (plan.tables d family).table
      (fun j => (Placed.cycle (Original.placement f a ht hr hw) plan.program d j).key) α b u) :
    MemoryCarry.Separated plan y d := by
  let g := portGeometry f
  let src := (Crossings.fromRouter y.after).sources plan.source.records
  intro draws accessor k bit j
  erw [readTable_toPortPlan (readPlan g) (readHooks (geometry := g) plan.program src)
    draws accessor d k j, mul_assoc]
  let family := readerFamily g accessor
  let t := (plan.tables d family).table
  have mem : family ∈ occupiedFamilies g := CrossingRegistration.reader_mem g accessor
  have isLoad : family = .load := by
    have present : f.ranks family ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp mem).2
    cases e : family with
    | load => rfl
    | store => exact (present (e.symm ▸ absent)).elim
  erw [hooks_virtualRead plan.program src accessor d k j]
  refine mul_eq_zero_of_right _ (CrossingRegistration.share_separated _ _ k.val j.val _ ?_)
  intro record member time
  change record ∈ plan.source.records family d at member
  change record ∈ t.live.map (fun e => Ports.Epoch1.ofCrossing e.1 e.2) at member
  obtain ⟨row, found, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, hi, entry⟩ := List.mem_filterMap.mp found
  obtain ⟨⟨flag, _⟩, tile, rfl⟩ := Option.map_eq_some_iff.mp entry
  have live : i < t.census.live := List.mem_range.mp hi
  have code := ((Straddle.tableKey_agrees a.logT t (plan.valid d family) _
    (keys family) i live).2 (family.pair flag) (by simp [Straddle.Table.pairAt, tile])).code
  change (t.row i).cycle = j.val at time
  erw [time] at code
  unfold Placed.cycle at code
  erw [dite_eq_left j.isLt] at code
  have kind := (Straddle.pair_fields (family := family) (pair := family.pair flag)
    (List.get_mem _ _)).1
  let recd : Rv64i.StraddleRecord := ⟨j.val, (family.pair flag).kind, (family.pair flag).offset,
    family.pair_straddles flag, (t.row i).baseWord, 0, 0, 0⟩
  have load : recd.kind.isStore = false := by
    have allowed : recd.kind ∈ Family.load.kinds :=
      (congrArg (fun k : Family => recd.kind ∈ k.kinds) isLoad).mp kind
    exact (show ∀ k ∈ Family.load.kinds, k.isStore = false by decide) _ allowed
  have hot : Machine.Run.Hot a.widths (plan.trace d) :=
    Constraints.Run.hot_of_embed _ _ (fun _ _ => rfl) chunks
  have selected : Protocol.BytecodeRowSelected a.widths (fieldTable (plan.trace d)) := by
    intro l
    obtain ⟨bound, fetch⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := F128) a.widths
      (plan.trace d) l (fun c hc => hot l c (by simp [Protocol.Layout.constraintChunks, hc]))
    exact ⟨⟨_, bound⟩, fetch⟩
  exact mul_eq_zero_of_left (Configured.StraddlePlacement.load_gate
    (bundle := Original.bundle f) plan.program plan.trace d selected j recd
    (Straddle.decode_kind kind _ code) load) _

/-- Carry the implication from a corrected opening through the record
value check. Its antecedent comes from the read on this same transcript. -/
private theorem corrected_memory (occupied : occupiedFamilies (portGeometry f) ≠ [])
    (valid : BadCycle.Valid (Original.placement f a ht hr hw) d)
    (good : ∀ address, BasePoint f ((Original.placement f a ht hr hw).bit d) address)
    (G : Prop)
    (bridge : AtReturns plan y d True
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
  have first := ProjectedRead.checked_reservations plan y d occupied trivialCarry
  let K := ProjectedRead.Input c (Original.bundle f) plan.trace hooks d reads.toInput
    (fun _ => target.getD 0) → G
  have finish := load_finish plan y d
  let later := errors (Value.valueEvaluationRoundError a.logT (Read.writerCount ports))
    (BytecodeFinish.combinedErrors plan.source)
  refine Checked.weaken (CrossingRegistration.checked_step (q := q) (schedule := (moves plan).spec)
    read (PhaseMap.hosted .memoryRead 3) value runs h d
    (err := Read.configuredRoundError ports a.logKRam a.logT) later (cost plan)
    (fun _ => rfl) (CrossingRegistration.carry_checked first K) ?_) ?_ (fun _ _ ok => ok)
  · intro tr rd passed
    have stable : rd.2.2 = d := EpochReadChecked.read_stable c (Original.bundle f)
      plan.source.trace rp hooks reads.toInput target d tr
    refine Checked.weaken (MemoryCarry.value_step plan y d valid good finish bridge tr passed
      (runs rd.2.1)) ?_ (fun _ _ ok => ok)
    rintro ⟨values, vector, fixed, _⟩
    exact ⟨⟨stable, values, vector, trivial⟩, fixed⟩
  · rintro ⟨⟨_, input, _⟩, recover⟩
    exact recover input

end Read

/-- After matching, the ordinary read protects the native claims and the
complete virtual exit on the actual selected cycle return. -/
private theorem load_memory
    (base : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (route : Family → ℕ → ℕ) (xs : Selections f) (d : f.Sheets)
    (absent : f.ranks .store = 0) (occ : occupiedFamilies (portGeometry f) ≠ []) :
    let p := Original.placement f a ht hr hw
    let plan := selected base route xs
    Route plan.source d → BadCycle.Valid p d → (∀ address, BasePoint f (p.bit d) address) →
    Protocol.ChunksOneHot a.widths (Read.readFieldTable (plan.trace d)) →
    (∀ family α b u, TableKeyLinkAt a.logT (plan.tables d family).table
      (fun j => (Placed.cycle p plan.program d j).key) α b u) →
    ∀ (v : Result p) (tr : OracleTranscript plan.source.checkedSpec),
      let run := (plan.source.run (statement plan occ v)).eval d tr
      let y := run.2.1
      (∀ chk ∈ run.1, chk.holds = true) →
      Protects plan y d (True ∧ LivePost plan.source y d ∧
        v.port = honestPortFields a.logT plan.host.registered.gathers (exitOf p)
          v.alpha v.prefixPoint d) := by
  dsimp only
  intro routeOk valid good chunks keys v tr passed
  refine MemoryCarry.read_step _ _ d occ ?_ valid good (load_finish _ _ d)
    (MemoryCarry.live_bridge _ _ d True _ routeOk valid good fun input =>
      (ActiveExit.ram_and_ports base occ route xs v d valid good chunks tr passed input).2)
  exact load_separated _ _ d absent chunks keys


section Correction

open Protocol EvalContext Router.Cycles Integer.Bridge
open JoinHost (CrossingInput)
open Reduce.Cycles (TableView CanonicalClaimsHold sheetZero pointOf)
open Configured.LinkProof (adjust)
open private CrossingRegistration.ram_history CrossingRegistration.cycle_value from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private low_bits from BinaryJoltQed.Piop.Composition.Proofs.Interfaces

/-- Looking up a family only tests the registered crossing. It ignores both
the trace weight and the trace coefficient supplied after the cycle batch. -/
private theorem lookup_crossing {B : OracleBundle} (xs : List (CrossingInput B)) (g : Family) :
    (xs.find? fun c => c.crossing.family == g).map CrossingInput.crossing =
      (xs.map CrossingInput.crossing).find? (fun c => c.family == g) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases test : c.crossing.family == g with
    | false => simpa only [List.map_cons, List.find?_cons, test, Bool.false_eq_true,
        ↓reduceIte] using ih
    | true => simp only [List.map_cons, List.find?_cons, test, Option.map_some]

variable {o : ConfiguredOracles a} {view : TableView a o.bundle} {p : Placement view}
    (plan : Native o p)

/-- A fixed slot statement determines both RAM lane weights. The later
cycle and crossing draws occur only in the trace weights. -/
private theorem same_sources (y z : CycleResult plan.host plan.source.links p)
    (eq : y.after.output.linked.statement = z.after.output.linked.statement) :
    (Crossings.fromRouter y.after).sources plan.source.records =
      (Crossings.fromRouter z.after).sources plan.source.records := by
  have fixed (w : CycleResult plan.host plan.source.links p) (g : Family) :
      ((Crossings.fromRouter w.after).sources plan.source.records).weights g =
        match plan.registered.crossings.find? (fun c => c.family == g) with
        | none => (fun _ => 0, fun _ => 0)
        | some c =>
          let t : CrossingInput o.bundle :=
            ⟨c, 0, 0, plan.host.scalarAlpha w.after.output.linked.statement,
              plan.host.bitPoint w.after.output⟩
          (t.lane 0, t.lane 1) := by
    have hit := lookup_crossing
      (plan.host.crossingInputs w.after.output w.after.betas) g
    rw [(plan.host.crossingInputs_order w.after).1] at hit
    change (Crossings.fromRouter w.after g).map CrossingInput.crossing =
      plan.registered.crossings.find? (fun c => c.family == g) at hit
    rw [← hit]
    dsimp only [Crossings.sources]
    cases found : Crossings.fromRouter w.after g with
    | none => rfl
    | some c =>
      have mem := List.mem_of_find?_eq_some (show
        (plan.host.crossingInputs w.after.output w.after.betas).find?
          (fun x => x.crossing.family == g) = some c from found)
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have bit : plan.host.bitPoint y.after.output = plan.host.bitPoint z.after.output :=
    congrArg (fun s => Hosted.prefixHead wordBits (plan.input s).slotPoint) eq
  refine congrArg (fun weights => (⟨plan.source.records, weights⟩ : MemorySources o.bundle)) ?_
  funext g
  refine (fixed y g).trans (Eq.trans ?_ (fixed z g).symm)
  rw [eq, bit]

/-- The correction is a function of the statement and sheets. A statement
with no cycle return can use any coefficient. -/
private theorem fixed_scale :
    ∃ scale : plan.Statement → o.bundle.Data → F128,
      ∀ (y : CycleResult plan.host plan.source.links p) (d : o.bundle.Data),
        scale y.after.output.linked.statement d =
          Read.correctionAt (readConfig plan.program)
            (readHooks (geometry := portGeometry p.frame) plan.program
              ((Crossings.fromRouter y.after).sources plan.source.records))
            (plan.trace d) d (slice (plan.source.slotPoint y) 0 6)
            (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0) := by
  classical
  let coeff (y : CycleResult plan.host plan.source.links p) (d : o.bundle.Data) :=
    Read.correctionAt (readConfig plan.program)
      (readHooks (geometry := portGeometry p.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      (plan.trace d) d (slice (plan.source.slotPoint y) 0 6)
      (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0)
  let present (s : plan.Statement) :=
    ∃ y : CycleResult plan.host plan.source.links p, y.after.output.linked.statement = s
  refine ⟨fun s => if h : present s then coeff h.choose else fun _ => 0, ?_⟩
  intro y d
  have existsY : present y.after.output.linked.statement := ⟨y, rfl⟩
  dsimp only
  rw [dite_eq_left existsY]
  let z := existsY.choose
  have eq : z.after.output.linked.statement = y.after.output.linked.statement := existsY.choose_spec
  have fields : z.fields = y.fields := by
    unfold CycleResult.fields slotFields
    rw [eq]
  have slot : plan.source.slotPoint z = plan.source.slotPoint y :=
    congrArg (fun s => (plan.input s).slotPoint) eq
  change coeff z d = coeff y d
  unfold coeff
  rw [fields, slot, same_sources plan z y eq]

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

variable (y : CycleResult plan.host plan.source.links p)
    (d : o.bundle.Data)
    (m : MemoryClaims (geometry := portGeometry p.frame) plan.source.native view
      ((Crossings.fromRouter y.after).sources plan.source.records))

/-- The three register entries are exact. The RAM entry subtracts the fixed
multiple of the protected residual at the common bit and cycle points. -/
private theorem corrected_opening
    (scale : plan.Statement → o.bundle.Data → F128)
    (fixed : scale y.after.output.linked.statement d =
      Read.correctionAt (readConfig plan.program)
        (readHooks (geometry := portGeometry p.frame) plan.program
          ((Crossings.fromRouter y.after).sources plan.source.records))
        (plan.trace d) d (slice (plan.source.slotPoint y) 0 6)
        (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0))
    (read : ProjectedRead.Input (readConfig plan.program) o.bundle plan.trace
      (readHooks (geometry := portGeometry p.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      d (y.reads plan.program).toInput (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0))
    (bc : Memory.Bytecode.ConfiguredClaimsHold a plan.source.native (bytecodeOccupancy p.frame)
      (plan.source.bytecode y m) (plan.trace d))
    (output : Memory.Bytecode.ConfiguredOutput a plan.source.native (bytecodeOccupancy p.frame))
    (canonical : CanonicalClaimsHold (plan.source.nativeInput y m output)
      (fieldTable (plan.trace d))) :
    let out := (keyBatch plan.host plan.source.links).joinOutput y.result
    (plan.host.cells out).base =
      (adjust (plan.opening (plan.input out.linked.statement) out.point d).cells
        (scale out.linked.statement d * tableAt a
          (Read.protectedResidual (readConfig plan.program) (plan.trace d))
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
  let c := readConfig plan.program
  let claims := (y.reads plan.program).toInput
  have h₁ : claims.rs1Value = Read.twoPartValue claims.p claims.r₃
      (Tables.rs1 c.widths (Read.readFieldTable (plan.trace d)) c.pub) :=
    congrFun read.registers (0 : Fin 3)
  have h₂ : claims.rs2Value = Read.twoPartValue claims.p claims.r₃
      (Tables.rs2 c.widths (Read.readFieldTable (plan.trace d)) c.pub) :=
    congrFun read.registers (1 : Fin 3)
  have h₃ : claims.rdPreValue = Read.twoPartValue claims.p claims.r₃
      (Tables.rdPre c.widths (Read.readFieldTable (plan.trace d)) c.pub) :=
    congrFun read.registers (2 : Fin 3)
  have h₄ := read.corrected
  rw [point] at h₁ h₂ h₃ h₄
  rw [← fixed] at h₄
  rw [CrossingRegistration.ram_history plan d
    ((Crossings.fromRouter y.after).sources plan.source.records) rfl] at h₄
  apply (Verifier.Stages.Router.Cycles.Values.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨h₁.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₂.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₃.trans (CrossingRegistration.cycle_value (a := a) _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h₄.trans (congrArg₂ (· - ·) (CrossingRegistration.cycle_value (a := a) _ _ _)
      (congrArg (scale y.after.output.linked.statement d * ·)
        (CrossingRegistration.cycle_value (a := a) _ _ _))),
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

end Correction

section Post

open Protocol EvalContext Router.Cycles Integer.Bridge
open Reduce.Cycles (sheetZero)
open Configured.LinkProof (adjust)
open private CrossingRegistration.shared_opening CrossingRegistration.native_fields
  CrossingRegistration.empty_ports from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private Native.noPortGroups from BinaryJoltQed.Piop.Composition.Defs.Reduction.Native

variable (plan : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (y : CycleResult plan.host plan.source.links (Original.placement f a ht hr hw))
    (d : f.Sheets)

/-- The actual memory continuation gives the corrected cells and the
combined weight claims on exactly the same committed sheets. -/
private theorem corrected_post (occupied : occupiedFamilies (portGeometry f) ≠ [])
    (route : Route plan.source d)
    (valid : BadCycle.Valid (Original.placement f a ht hr hw) d)
    (good : ∀ address, BasePoint f ((Original.placement f a ht hr hw).bit d) address)
    (scale : plan.Statement → f.Sheets → F128)
    (fixed : scale y.after.output.linked.statement d =
      Read.correctionAt (readConfig plan.program)
        (readHooks (geometry := portGeometry f) plan.program
          ((Crossings.fromRouter y.after).sources plan.source.records))
        (plan.trace d) d (slice (plan.source.slotPoint y) 0 6)
        (fun _ => (slotTarget (portGeometry f) y.fields).getD 0)) :
    let k := keyBatch plan.host plan.source.links
    let out := k.joinOutput y.result
    let s := out.linked.statement
    let cells := plan.opening (plan.input s) out.point d
    let z := scale s d * tableAt a (Read.protectedResidual (readConfig plan.program)
      (plan.trace d)) (slice (plan.input s).slotPoint 0 6) out.point
    Protects plan y d
      ((out.nativeOpening = {cells with cells := adjust cells.cells z} ∧
        out.portOpening = plan.host.ports.openingAt out.linked out.point d ∧
        (k.crossing y.result).cells = (plan.source.links.openingAt out.linked out.point d).cells ∧
        plan.source.pending (plan.input s).slotPoint out.linked.links d ∧
        Route plan.source d ∧ LiveRanks plan.source d) ∧
        CrossingWeight.Combined plan.source y.result d y.after.betas) := by
  intro k out s cells z
  apply corrected_memory plan y d occupied valid good
  unfold MemoryCarry.AtReturns
  intro g rp src hooks reads target v trRead trValue rd r values m
    _readOk _stable point _valueOk _record _same before retained _
  refine ⟨fun read => ?_, fun _ => trivial⟩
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
  have base := corrected_opening plan y d m scale fixed read native.2.1.1 report.address fields
  have nativeEq := CrossingRegistration.native_fields out.nativeOpening
    ({cells with cells := adjust cells.cells z} : plan.Cells) base counts.1 counts.2 inc
  obtain ⟨hf, hc, ho⟩ := Native.noPortGroups plan.load plan.store
  have ports := CrossingRegistration.empty_ports hf hc ho out.portOpening
    (plan.host.ports.openingAt out.linked out.point d)
  exact ⟨⟨nativeEq, ports, shared, links.1, route, ranks⟩, links.2⟩

end Post

section Resume

open Ledger Ledger.Epoch1
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle reader)
open AdmittedShape (Auxiliary)
open ResumeCycles (placement localTail memoryTail)
open OpeningRows (memoryRows)
open BinaryDraws (price)
open ActualGather

variable {s : Shape} (off : s.placement.integer = none) (i : Instance s) (aux : Auxiliary)
    (D : (Bundle s).Data) (tr : OracleTranscript (IndexedOuter.spec s))
    (h : FinalGather.History i.frame .load)

/-- On the occupied load branch both casts carry the whole virtual output
to the same statement, including the memory target. -/
private theorem load_resume (xs : Selections i.frame) (v : Result (placement i)) :
    let route := RunSlots.routeAt i D.2
    let base := ResumeCycles.plan off i route xs
    let c := ResumedStore.closing off i D tr
    GroupedSlots.resume (placement i) (reader i).program c (.inl h.closes.1)
      (ResumeCycles.run off i route) xs v =
      NoM.continuation base (memoryRows i aux) (NoM.occupied h) route
        (Original.access i.frame (reader i).admitted) xs v := by
  intro route base c
  have stmt : ResumeCycles.statement off i route xs
      (cast (GroupedSlots.result_eq (placement i) (reader i).program c (.inl h.closes.1) xs) v) =
      NoM.statement base (NoM.occupied h) v :=
    congrArg base.binding.statement (cast_cast
      (GroupedSlots.result_eq (placement i) (reader i).program c (.inl h.closes.1) xs)
      (ResumeCycles.result_eq off i route xs) v)
  let access := Original.access i.frame (reader i).admitted
  let prices := native_staged_prices base (memoryRows i aux) base rfl access
  exact congrArg (fun st : base.host.Statement =>
    (base.source.staged st (withoutInteger base.source base.absent access)).run
      (localTail i).spec (prices.2.1 st)) stmt

/-- The load continuation needs only the output language. There is no
fourth value field or store opening on this branch. -/
private theorem load_return (xs : Selections i.frame) (v : Result (placement i))
    (absent : i.frame.ranks .store = 0) :
    let route := RunSlots.routeAt i D.2
    let base := ResumeCycles.plan off i route xs
    let c := ResumedStore.closing off i D tr
    letI : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
    Protocol.ChunksOneHot (reader i).admitted.widths (Read.readFieldTable (base.trace D.2)) →
    (∀ family α b u, TableKeyLinkAt (reader i).admitted.logT (base.tables D.2 family).table
      (fun j => (Placed.cycle (placement i) base.program D.2 j).key) α b u) →
    Checked (GroupedSlots.resume (placement i) (reader i).program c (.inl h.closes.1)
      (ResumeCycles.run off i route) xs v) D.2
      ((v, D.2) ∈ Router.Slots.Virtual.outputLanguage base.source.routing
        (ResumeCycles.gathers off i route xs) (exitOf (placement i)) ∧ True)
      (fun _ _ => True) (ResumedStore.rate i aux) := by
  intro route base c chunks keys
  let _ : Choreo.HasUniformChallenges (memoryTail i).spec := ⟨(memoryTail i).uniform⟩
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let occ := NoM.occupied h
  let access := Original.access i.frame (reader i).admitted
  let rows := memoryRows i aux
  rw [load_resume off i aux D tr h xs v, ResumedStore.rate_eq i aux base,
    ← ResumeCycles.gathers_eq off i route xs]
  by_cases valid : BadCycle.Valid (placement i) D.2
  case neg =>
    have reject := bad_cycle_staged_original base (NoM.statement base occ v) D.2 valid rows
      (OpeningRows.aligned i aux off route xs)
    exact Checked.weaken (p := (localTail i).spec) reject False.elim (fun _ _ yes => yes)
  have prices := native_staged_prices base rows base rfl access
  have links := selected_keys (oracles := ResumeCycles.oracles i) (placement i) base.program
    base.configuration base.scope base.absent route xs
  refine ActualGather.NoM.live_step base occ v D.2 True
    (withoutInteger base.source base.absent access) (q := (memoryTail i).spec)
    (schedule := (localTail i).spec) prices.1 (prices.2.1 (NoM.statement base occ v))
    (nodeError (phaseLoss base.cycleProjection.linkGroups)) (price rows)
    (NoM.tailPrice base rows) prices.2.2.2 links.1 links.2 ?_
  change NoM.AtLiveMemory base occ v D.2 True (withoutInteger base.source base.absent access)
    (q := (memoryTail i).spec) (MemoryCarry.follows base) (price rows)
  unfold NoM.AtLiveMemory
  dsimp only
  intro body passed _kept _linked _split _coverage _alpha _ram
  have paid : price (s := (memoryTail i).spec) rows = MemoryCarry.cost base :=
    TailBudget.memory_price i aux off route xs
  rw [paid]
  by_cases good : ∀ address, BasePoint i.frame ((placement i).bit D.2) address
  · have cert := load_memory base route xs D.2 absent occ (RunSlots.routeAt_agrees off i xs D.2)
      valid good chunks keys v body passed
    exact cert (MemoryCarry.follows base _)
  · exact Checked.weaken (GuardBases.checked_bases base.source _ base.absent D.2)
      (fun all => (good all).elim) (fun _ _ yes => yes)

end Resume

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
