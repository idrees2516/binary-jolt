import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.ReadSupport
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Join
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prepare
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Sources
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Terminal
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.ValueSupport

/-!
# From the slot report to the joint bytecode host

The record, column and pointer claims use the same preparation. The two
memory batches preserve the oracle data on which that preparation holds.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalResume

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open CoveredCycles Router.Slots.Virtual
open Reduce.Ports.Epoch1 (crossingShapes)
open private LocalCycles.complete from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Cycles
open private LocalJoin.cycle_input from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Join
open private LocalTerminal.terminal from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Terminal
open private LocalSources.sources_agree from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Sources
open private LocalPrepare.trace_input LocalPrepare.shared from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prepare

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

/-- The checked read and value outputs are exactly the arguments of the next host. -/
private theorem memory (m : MJoin b) (i : IntegerSource m p)
    (y : CycleResult m.toJoinHost i.checked.links p) (d : B.Data) :
    let s := i.checked
    let g := portGeometry p.frame
    let src := (Crossings.fromRouter y.after).sources s.records
    let hooks := readHooks (geometry := g) s.native src
    Memory.Read.ConfiguredInputHolds (readConfig s.native) s.trace hooks
      (y.reads s.native).toInput (fun _ => (slotTarget g y.fields).getD 0) d →
    ∀ rest : MemoryClaims (geometry := g) s.native (committedTable b) src →
        Reduce.Ports.Epoch1.Input (.ofPlaced p.frame) → Batches B,
    (∀ claims, ValueSupport.Reports s y d claims →
      (rest claims (y.ports s.records claims)).CompleteAt d) →
    (s.withMemory y rest).CompleteAt d := by
  intro s g src hooks read rest next
  have binary : ∀ j k, (committedTable b).cells d j k = 0 ∨ (committedTable b).cells d j k = 1 := by
    intro j k
    change (if b.pointer.cell d j k then (1 : F128) else 0) = 0 ∨
      (if b.pointer.cell d j k then (1 : F128) else 0) = 1
    split <;> simp
  exact ReadSupport.complete_withMemory s y d rest read
    (ValueSupport.complete_value s y d rest binary next)

variable (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- Every supported draw carries the record evidence through the two memory batches. -/
private theorem resume (cert : PointerCertificateView b) (access : FrontAccess front)
    (out : Result front π ρ cov xs) (d : B.Data)
    (truth : (out, d) ∈ configuredHonestOutputLanguage (routing p)
      (families p.frame).exitShape (gathers front π ρ cov xs))
    (count : Native.Counted (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      (gathers front π ρ cov xs) out)
    (selected : BytecodeRowSelected b.admitted.widths (fieldTable (Placed.trace p d)))
    (valid : Constraints.Run.Epoch1.StraddleRecordsHold b.bytecode.configuration b.admitted.widths
      (fieldTable (Placed.trace p d)) (Placed.rows p d) b.bytecode.pub)
    (pointers : PointersAgree b d π) (hot : b.pointer.OneHot b.live d)
    (coverage : ∀ cycle, liveCountTable b d cycle = b.adviceTable d cycle) :
    let m := joined front fit π ρ cov xs
    let h := m.toJoinHost
    let i := integer front fit π ρ cov xs
    let s := i.checked
    let g := portGeometry p.frame
    (∀ y : CycleResult h s.links p,
      (∃ tr, CycleSupport.Fields s out d tr y.result) →
      let src := (Crossings.fromRouter y.after).sources s.records
      Memory.Read.ConfiguredInputHolds (readConfig s.native) s.trace
        (readHooks (geometry := g) s.native src) (y.reads s.native).toInput
        (fun _ => (slotTarget g y.fields).getD 0) d) →
    (∀ y : CycleResult h s.links p,
      (∃ tr, CycleSupport.Fields s out d tr y.result) →
      ∀ prep : RecordPreparation b cert (Integer.Bridge.readPlan b).length,
      ((m.mInput y.after.output y.after.outcome, prep), d) ∈
        recordPreparationOutputLanguage b cert m.weights (h.bitPoint y.after.output)
          (h.cyclePoint y.after.output) (Integer.Bridge.readPlan b).get →
      ∀ claims, ValueSupport.Reports s y d claims →
      (s.withBytecode y claims [integerRecord m y.after prep] fun output =>
        let pointer := integerTensors m y.after prep
          (shapes := crossingShapes (.ofPlaced p.frame)) output.hosted
        let advice := front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))
        s.finish y claims output.address
          (fun _ => ⟨integerColumn m y.after prep, pointer ++ advice⟩)
          output.ports.draws output.ports.point output.ports.fields access.opening).CompleteAt d) →
    (batches front fit π ρ cov cert access xs out).CompleteAt d := by
  intro m h i s g read next
  refine LocalCycles.complete front fit π ρ cov xs cert access out d count
    (LocalTerminal.terminal b p front fit π ρ cov xs)
    (LocalSources.sources_agree front fit π ρ cov xs)
    (LocalJoin.cycle_input front fit π ρ cov xs out d truth count selected valid valid.2.1) ?_
  intro y fields _ counts
  have trace := LocalPrepare.trace_input front fit π ρ cov xs out d pointers hot coverage
    y fields counts
  let afterRead := fun (prep : RecordPreparation b cert (Integer.Bridge.readPlan b).length)
      (claims : MemoryClaims (geometry := g) s.native (committedTable b)
        ((Crossings.fromRouter y.after).sources s.records))
      (_ : Reduce.Ports.Epoch1.Input (.ofPlaced p.frame)) =>
    s.withBytecode y claims [integerRecord m y.after prep] fun output =>
      let pointer := integerTensors m y.after prep
        (shapes := crossingShapes (.ofPlaced p.frame)) output.hosted
      let advice := front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))
      s.finish y claims output.address
        (fun _ => ⟨integerColumn m y.after prep, pointer ++ advice⟩)
        output.ports.draws output.ports.point output.ports.fields access.opening
  refine LocalPrepare.shared m cert y.after d (fun prep => s.withMemory y (afterRead prep)) trace ?_
  intro prep prepared
  exact memory m i y d (read y fields) (afterRead prep) (next y fields prep prepared)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalResume
