import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Advice
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Bytecode
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Read
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Resume
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Run

/-!
# A complete reserved play at the committed cycles

The endpoint order changes the bridge registration after the joint batch.
The placement, bytecode, and original sheets stay fixed, so the same
execution witnesses every continuation at the selected points.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Hosted Verifier Verifier.Transcript
open Integer Integer.Bridge
open Integer.Records (SparseOutput)
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open CrossingRegistration CrossingRegistration.IntegerHost
open private LocalAdvice.advice_tensors from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Advice
open private LocalBytecode.complete from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Bytecode
open private LocalGate.facts LocalGate.listed from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Gate
open private LocalRows.keys from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Rows
open private LocalDecode.decode from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Decode
open private LocalIO.at_host from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.IO
open private LocalRead.input from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Read
open private LocalResume.resume from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Resume
open private LocalInteger.opening from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Integer
open private supported from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Run

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)

/-- The selected reader checks the halt row of the committed execution. -/
private theorem halt (committed : Committed i d) {a : Admitted}
    (n : Memory.Bytecode.NativeConfiguration a) (admitted : a = (reader i).admitted)
    (program : HEq n (reader i).program) :
    Memory.Bytecode.configuredHaltCheck a n = true := by
  subst a
  rw [eq_of_heq program]
  exact JointHostSupport.halt_of_execution i committed.execution

variable {π : ℕ → ℕ} (ρ : UnreservedVerifier.Route) (k : PackedInput.Input i)

/-- Rebinding the native endpoint order leaves the advice addresses unchanged. -/
private theorem advice (x : (SparseReport.selected k.u k.v k.a).bundle.Data)
    (original : (SparseReport.selected k.u k.v k.a).queries.original.f x = k.read d.2) :
    let stage := (k.u.front k.v k.a).stage
    let q := (SparseReport.selected k.u k.v k.a).queries
    ∀ (split : stage.Split) (draw : SparseOutput stage.Stage (stage.sparseShape split).drawCount),
    let batch := Prologue.ofSparse q split draw
    ∀ output : HostOutput (outerShape k.host.bridge.logT) batch.batch.shapes,
    let r := k.host.setup.rebind split draw output
    let b := r.order.registeredView
    let front := r.layout
    front.front.endpoints.Holds stage.plan (stage.plan.recordsOf (k.read d.2)) →
    Reduce.Ports.PortClaimsHold (committedTable b) x
      (front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b))) := by
  intro stage q split draw batch output r b front holds
  have physical : front.physical = k.u.physical := by
    change physicalAt k.host.placed.frame k.u.integer (packedPlan k.u.packing) = k.u.physical
    rw [k.host.same, k.u.physical_eq]
  rw [physical]
  have sheets : b.pointer.committedSheetsLog = k.u.packing.placement.logSheets :=
    k.host.placed.sheets.trans ((congrArg
      (fun f : Spec.Epoch1.PlacedHeader => f.placement.logSheets) k.host.same).trans k.u.sheets.symm)
  rw [← original] at holds
  exact LocalAdvice.advice_tensors k.u k.v (view := b) (read := q.original.f)
    k.host.commitment.traceLength sheets k.selected.flat k.a x split
    (stage.sparseShape split) batch.draws batch.batch (nativeShape := outerShape b.logT) output holds

/-- When both sets of pointers agree, the honest play on the selected reader succeeds except
when the prime sampler aborts. -/
private theorem play (committed : Committed i d) (names : NamesCycles i d.2 π ρ) :
    1 - primeAbortProbability
        (sampledSource k.a.plan (k.u.front k.v k.a).stage.plan.system k.u.cursor) ≤
      honestSuccess (SparseReport.run k.host π ρ k.seed) (SparseReport.moves k.host).uniform.draw
        () (k.read d.2) true Set.univ := by
  refine supported i d ρ k committed names ?_
  intro stage q x original joint rs reads split draw batch output r b front fit
    bridge hot pointers live endpoints pending cov covered xs replies out truth count
  obtain ⟨listed, scope⟩ := LocalGate.listed i d committed k.host.bridge.bytecode
    k.selected.admitted k.selected.bytecode
  obtain ⟨entry, chunks, lanes⟩ := LocalGate.facts i d k x committed joint
  obtain ⟨selected, valid⟩ := LocalRows.keys i d k x committed joint
  obtain ⟨keep, outputs⟩ := LocalIO.at_host i d k x committed joint
  let source := (CoveredCycles.integer front fit π ρ cov xs).checked
  have dec := LocalDecode.decode i d committed source x k.selected.frame joint.1
  have guard := halt i d committed k.host.bridge.bytecode k.selected.admitted k.selected.bytecode
  refine LocalResume.resume front fit π ρ cov xs r.certificate r.access out x truth count
    selected valid pointers hot bridge.coverage ?_ ?_
  · exact LocalRead.input front fit π ρ cov xs out x truth count listed scope valid chunks
      lanes keep outputs dec
  · exact LocalBytecode.complete front fit π ρ cov xs r.certificate r.access out x guard
      entry chunks live replies (advice i d k x original split draw output endpoints)
      (LocalInteger.opening front r.access x pending) dec

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
