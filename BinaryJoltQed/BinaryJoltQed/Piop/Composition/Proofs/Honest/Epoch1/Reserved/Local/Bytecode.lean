import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Columns
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Host
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Integer
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Members
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Native
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prepare

/-!
# From the reserved cycle report to the final reduction

The advice selector comes from the native opening. The load and store
counts use the same opening, and the key report supplies their shared
kind and address. The resulting bytecode host binds the record reads
used alongside the advice endpoints in the last reduction.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalBytecode

open Interactive Verifier Verifier.Transcript Protocol Router.Cycles Integer.Bridge
open EvalContext (mleAt slice)
open CrossingRegistration CrossingRegistration.IntegerHost CoveredCycles
open Reduce.Ports (PortClaimsHold)
open Reduce.Ports.Epoch1 (crossingShapes placedRows)
open private LocalColumns.router LocalColumns.added LocalColumns.delta_of_reply LocalColumns.finish from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Columns
open private LocalNative.canonical from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Native
open private HostFinish.unpack from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.HostFinish
open private LocalHost.complete from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Host
open private LocalMembers.of_reports from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Members
open private LocalInteger.pointers LocalInteger.column from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Integer
open private LocalPrepare.claims from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prepare
open private CrossingRegistration.IntegerHost.opening from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

/-- A present added claim reads the reported field. -/
private theorem present (on : Bool) (value : F128) (active : on = true) :
    Memory.Bytecode.AddedClaim.value (addedClaim on value) = value := by
  subst on
  rfl

variable (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- The native opening supplies the bytecode claims, increment, and four native projections. -/
private theorem native (d : B.Data) :
    let h := (joined front fit π ρ cov xs).toJoinHost
    let i := integer front fit π ρ cov xs
    let s := i.checked
    ∀ y : CycleResult h s.links p,
    y.after.output.nativeOpening =
      h.native.batch.openingAt y.after.output.linked y.after.output.point d →
    let base := (h.cells y.after.output).base
    let x := s.slotPoint y
    let r := h.cyclePoint y.after.output
    let bits := fieldTable (s.trace d)
    let a := b.admitted
    (base.variantBits = Router.Cycles.tableAt a (Tables.variantBits a.widths bits) (slice x 0 10) r ∧
      base.pos0 = Router.Cycles.tableAt a (Tables.posTable bits 0) (slice x 6 3) r ∧
      base.pos1 = Router.Cycles.tableAt a (Tables.posTable bits 1) (slice x 9 3) r ∧
      base.shouldBranch = mleAt r (Tables.sbTable bits)) ∧
    (h.cells y.after.output).increment =
      (fun _ => Router.Cycles.tableAt a (Tables.incTable bits) (slice x 0 6) r) ∧
    ∀ claims : MemoryClaims (geometry := portGeometry p.frame) s.native (committedTable b)
        ((Crossings.fromRouter y.after).sources s.records),
      let record := s.bytecode y claims
      JointHostSupport.RouterFields record.base.claims
        (Memory.Bytecode.configuredOpeningsAt a s.native record.base.points (s.trace d)) ∧
      (s.native.configuration.adv = true →
        record.adviceClaim.value = mleAt r
          (Tables.fetch a.widths bits (Memory.Bytecode.adviceRowTable s.native))) := by
  intro h i s y honest base x r bits a
  let input := inputOf a p.frame (gathers front π ρ cov xs) y.after.output.linked.statement
  have cells : h.cells y.after.output =
      (CrossingRegistration.IntegerHost.opening b p input y.after.output.point d).cells :=
    congrArg h.values honest
  have trace : s.trace d = b.trace d := i.same_trace d
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [base, bits]
    rw [cells, trace]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only [bits]
    rw [cells, trace]
    rfl
  · intro claims record
    constructor
    · simp only [JointHostSupport.RouterFields, record, CycleSource.bytecode,
        Memory.Bytecode.configuredOpeningsAt, EvalContext.factorPoint_eq_slice, trace]
      erw [cells]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro enabled
      have reserved : (bytecodeOccupancy p.frame).advice = true :=
        congrArg Option.isSome front.selected
      have active : h.advicePresent = true := s.advice_occupancy.symm.trans reserved
      refine (present (Memory.Bytecode.advicePresent s.native (bytecodeOccupancy p.frame))
        (h.advice y.after.output) (by rw [Memory.Bytecode.advicePresent, reserved, enabled]; rfl)).trans ?_
      dsimp only [JoinHost.advice, CycleValues.adviceValue, bits]
      rw [dite_eq_left active, cells, trace]
      rfl

/-- The prepared record is an immediate member whose terminal is correct at every host point. -/
private theorem record_host (m : MJoin b) (i : IntegerSource m p)
    (cert : PointerCertificateView b) (d : B.Data) :
    let h := m.toJoinHost
    let s := i.checked
    ∀ y : CycleResult h s.links p,
    ∀ prep : RecordPreparation b cert (Integer.Bridge.readPlan b).length,
    ((m.mInput y.after.output y.after.outcome, prep), d) ∈
      recordPreparationOutputLanguage b cert m.weights (h.bitPoint y.after.output)
        (h.cyclePoint y.after.output) (Integer.Bridge.readPlan b).get →
    ∀ claims, CheckedPorts.BeforeCoefficients s y claims d →
    let recClaim := integerRecord m y.after prep
    ∀ rest : s.BytecodeResult [recClaim] → Batches B,
    (∀ out : s.BytecodeResult [recClaim],
      out.address.points = (s.bytecode y claims).base.points →
      (out.address, s.trace d) ∈ Memory.Bytecode.configuredOutputLanguage b.admitted s.native
        (bytecodeOccupancy p.frame) →
      PacketClaims.Blocks (s.packet y claims out.ports.draws out.ports.point out.ports.fields)
        (placedRows p.frame (p.bit d)) →
      out.hosted.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
        recClaim.member.outputs d (Hosted.tailPoint recClaim.shape.windowLength out.hosted.1) →
      (rest out).CompleteAt d) →
    (s.withBytecode y claims [recClaim] rest).CompleteAt d := by
  intro h s y prep prepared claims valid recClaim rest next
  refine LocalHost.complete s y claims d recClaim rfl
    (recordHost_input_of_preparation b cert m.weights (h.bitPoint y.after.output)
      (h.cyclePoint y.after.output) (Integer.Bridge.readPlan b).get
      (m.mInput y.after.output y.after.outcome, prep) d prepared)
    ?_ rest next valid
  intro e endpoint same
  exact record_terminal b cert m.weights (h.bitPoint y.after.output)
    (h.cyclePoint y.after.output) prep.pointerDraws e endpoint.windowPoint endpoint rfl same

/-- After checking the input, the rest of the proof uses only the returned openings. -/
private theorem suffix (m : MJoin b) (i : IntegerSource m p)
    (cert : PointerCertificateView b) (access : FrontAccess front) (d : B.Data)
    (binary : ∀ j k, (committedTable b).cells d j k = 0 ∨ (committedTable b).cells d j k = 1)
    (hot : ChunksOneHot b.admitted.widths (fieldTable (i.checked.trace d)))
    (replies : ExchangeSupport.Replies p b.bytecode d xs)
    (registered : m.toJoinHost.registered.store = xs.store.entry (Placed.fixed p b.bytecode ρ))
    (advice : PortClaimsHold (committedTable b) d
      (front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))))
    (agrees : access.opening.Holds d) :
    let h := m.toJoinHost
    let s := i.checked
    ∀ y : CycleResult h s.links p,
    let base := (h.cells y.after.output).base
    let x := s.slotPoint y
    let r := h.cyclePoint y.after.output
    let bits := fieldTable (s.trace d)
    let a := b.admitted
    (base.variantBits = Router.Cycles.tableAt a (Tables.variantBits a.widths bits) (slice x 0 10) r ∧
      base.pos0 = Router.Cycles.tableAt a (Tables.posTable bits 0) (slice x 6 3) r ∧
      base.pos1 = Router.Cycles.tableAt a (Tables.posTable bits 1) (slice x 9 3) r ∧
      base.shouldBranch = mleAt r (Tables.sbTable bits)) →
    (∀ load, (s.keyOpenings y).values.increment load =
      Router.Cycles.tableAt a (Tables.incTable bits) (slice x 0 6) r) →
    (∀ on, ((s.keyOpenings y).cells.cells on).address =
      mleAt r (fun j => addressValue a.widths (slice x 0 6) (s.trace d j))) →
    ∀ prep : RecordPreparation b cert (Integer.Bridge.readPlan b).length,
    ((m.mInput y.after.output y.after.outcome, prep), d) ∈
      recordPreparationOutputLanguage b cert m.weights (h.bitPoint y.after.output)
        (h.cyclePoint y.after.output) (Integer.Bridge.readPlan b).get →
    ∀ claims, ValueSupport.Reports s y d claims → CheckedPorts.BeforeCoefficients s y claims d →
      (s.withBytecode y claims [integerRecord m y.after prep] fun output =>
        let pointer := integerTensors m y.after prep
          (shapes := crossingShapes (.ofPlaced p.frame)) output.hosted
        let tensors := front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))
        s.finish y claims output.address
          (fun _ => ⟨integerColumn m y.after prep, pointer ++ tensors⟩)
          output.ports.draws output.ports.point output.ports.fields access.opening).CompleteAt d := by
  intro h s y base x r bits a four increment address prep prepared claims memory valid
  refine record_host m i cert d y prep prepared claims valid _ ?_
  intro out points truth blocks first
  let pointers := integerTensors m y.after prep (shapes := crossingShapes (.ofPlaced p.frame)) out.hosted
  let tensors := front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))
  refine LocalColumns.finish s y claims out d rfl binary
    ⟨integerColumn m y.after prep, pointers ++ tensors⟩ access.opening agrees
    (LocalNative.canonical s y d claims four binary hot memory out points truth) ?_ ?_ blocks ?_
  · refine LocalColumns.added s y (integerColumn m y.after prep) d binary ⟨increment, address⟩
      (LocalInteger.column m y.after prep d (s.nativeInput y claims out.address)
        (HostFinish.unpack (h.cyclePoint y.after.output)) prepared)
  · intro claim mem
    rcases List.mem_append.mp mem with ptr | tensor
    · exact LocalInteger.pointers m y.after prep d (shapes := crossingShapes (.ofPlaced p.frame))
        out.hosted first claim ptr
    · exact advice claim tensor
  · exact LocalColumns.delta_of_reply s y claims out d binary xs.store (Placed.fixed p b.bytecode ρ)
      registered (fun x hx => (replies.2.1 x (Option.mem_toList.mpr (Option.mem_def.mpr hx))).1)

/-- The record, port and address equations give every input of the final reduction. -/
private theorem complete (cert : PointerCertificateView b) (access : FrontAccess front)
    (stmt : Result front π ρ cov xs) (d : B.Data)
    (halt : Memory.Bytecode.configuredHaltCheck b.admitted b.bytecode = true)
    (entry : EntryPc b.admitted.widths (fieldTable (Placed.trace p d)) b.bytecode.pub)
    (hot : ChunksOneHot b.admitted.widths (fieldTable (Placed.trace p d)))
    (live : ∀ f, ∀ g < (p.frame.census f).live, ρ f g = ((Placed.table p d f).row g).cycle)
    (replies : ExchangeSupport.Replies p b.bytecode d xs)
    (advice : PortClaimsHold (committedTable b) d
      (front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))))
    (agrees : access.opening.Holds d) :
    let m := joined front fit π ρ cov xs
    let h := m.toJoinHost
    let i := integer front fit π ρ cov xs
    let s := i.checked
    CrossingWeight.Decode s d →
    ∀ y : CycleResult h s.links p,
      (∃ tr, CycleSupport.Fields s stmt d tr y.result) →
      ∀ prep : RecordPreparation b cert (Integer.Bridge.readPlan b).length,
      ((m.mInput y.after.output y.after.outcome, prep), d) ∈
        recordPreparationOutputLanguage b cert m.weights (h.bitPoint y.after.output)
          (h.cyclePoint y.after.output) (Integer.Bridge.readPlan b).get →
      ∀ claims, ValueSupport.Reports s y d claims →
      (s.withBytecode y claims [integerRecord m y.after prep] fun output =>
        let pointer := integerTensors m y.after prep
          (shapes := crossingShapes (.ofPlaced p.frame)) output.hosted
        let tensors := front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))
        s.finish y claims output.address
          (fun _ => ⟨integerColumn m y.after prep, pointer ++ tensors⟩)
          output.ports.draws output.ports.point output.ports.fields access.opening).CompleteAt d := by
  intro m h i s dec y fields prep prepared claims memory
  have binary : ∀ j k, (committedTable b).cells d j k = 0 ∨ (committedTable b).cells d j k = 1 := by
    intro j k
    change (if b.pointer.cell d j k then (1 : F128) else 0) = 0 ∨
      (if b.pointer.cell d j k then (1 : F128) else 0) = 1
    split <;> simp
  have honest := (LocalPrepare.claims m i stmt d y fields).1.1
  obtain ⟨four, inc, rest⟩ := native front fit π ρ cov xs d y honest
  obtain ⟨ten, adv⟩ := rest claims
  have keys : ((keyBatch h s.links).crossing y.result).cells =
      (s.links.openingAt y.after.output.linked y.after.output.point d).cells := by
    rw [y.same]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, key, _⟩ := fields
    exact congrArg (fun u => u.cells) key
  obtain ⟨increment, address, kind⟩ := LocalColumns.router s y d keys inc
  have route : CrossingWeight.Route s d :=
    CrossingWeight.route_of_registration s d (fromM front π cov) ρ xs rfl
      (fun f _ => live f)
  have members : JointHostSupport.Members s y claims d := by
    refine LocalMembers.of_reports s y d claims route dec fields ?_ memory
    rw [y.same] at honest
    exact ⟨congrArg (fun u => (h.values u).loadCount) honest,
      congrArg (fun u => (h.values u).storeCount) honest⟩
  have valid := JointHostSupport.before_of_openings s y claims d halt entry hot
    ⟨JointHostSupport.base_openings s y claims d binary ten memory.values memory.openings,
      adv, fun active => (s.bytecode_kind y claims active).trans (kind active)⟩ members
  exact suffix front ρ xs m i cert access d binary hot replies rfl advice agrees y four
    increment address prep prepared claims memory valid

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalBytecode
