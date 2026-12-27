import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.AdviceReads

/-!
# Advice tensors for the reserved arithmetic front

The reserved packing reads the advice words. The reported advice endpoints therefore give true
tensor claims on the original sheets.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalAdvice

open Interactive Hosted Integer Integer.Records Integer.Bridge Verifier.Transcript

variable (u : FrontPacking) (v : u.ReaderValid)

variable {bundle : OracleBundle} {view : BridgeView bundle}
    {read : bundle.Data → u.packing.placement.Witness}
    (time : view.admitted.logT = u.packing.placement.logT)
    (sheets : view.pointer.committedSheetsLog = u.packing.placement.logSheets)
    (flat : ∀ d j z, view.pointer.cell d j z = read d
      (Fin.ofNat _ (z.val / 256)) (Fin.ofNat _ j.val) (Fin.ofNat 256 z.val))

include time sheets flat in
/-- The reported endpoints therefore give true tensor claims on the same original sheets. -/
private theorem advice_tensors (a : u.Arithmetic) (data : bundle.Data)
    (split : (u.front v a).stage.Split)
    (sparse : SparseShape) (draws : Fin sparse.drawCount → F128)
    (batch : SparseBatch (u.front v a).stage.extended) {nativeShape : NativeShape}
    (output : HostOutput nativeShape batch.shapes) :
    let endpoints := (u.front v a).stage.endpoints (nativeShape := nativeShape) split sparse draws
      batch output
    endpoints.Holds (u.front v a).stage.plan ((u.front v a).stage.plan.recordsOf (read data)) →
    Reduce.Ports.PortClaimsHold (committedTable view) data
      (endpoints.advice.map (u.physical.adviceClaim (committedTable view))) := by
  intro endpoints valid tensor member
  obtain ⟨claim, belongs, rfl⟩ := List.mem_map.mp member
  exact (advice_endpoint_tensor_eq (reads_advice u v time sheets flat data) (u.front v a).stage
    split sparse draws batch output claim belongs).trans
    (valid claim (List.mem_append_right _ belongs)).symm

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalAdvice
