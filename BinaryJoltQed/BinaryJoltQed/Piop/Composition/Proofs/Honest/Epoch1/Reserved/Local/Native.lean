import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.HostFinish

/-!
# Canonical claims from a reserved bytecode output

The first four router projections and the memory returns are independent
of the number of hosted windows that follow the native address.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalNative

open Interactive Verifier Verifier.Transcript Protocol Memory Integer.Bridge
open EvalContext (mleAt slice)
open Router.Cycles (ConfiguredOracles)
open Reduce.Cycles (TableView pointOf foldOf CanonicalClaimsHold sheetZero)
open CrossingRegistration
open Spec.Epoch1 (Shape Instance)
open Commitment (reader Bundle Committed)
open private low_bits from BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private folds_at from BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Configured
open private sum_table from BinaryJoltQed.Piop.Reduce.Cycles.Proofs.Columns
variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle}
    {p : Placement v} {host : JoinHost a o} (source : CycleSource host p)
    (y : CycleResult host source.links p) (d : o.bundle.Data)
    (m : MemoryClaims (geometry := portGeometry p.frame) source.native v
      ((Crossings.fromRouter y.after).sources source.records))
    {pre : List (Reduce.Ports.HostedClaim o.bundle)}

/-- Unpacking a vector made from coordinates returns those coordinates. -/
private theorem unpack {n : ℕ} (x : Fin n → F128) : pointOf (Vector.ofFn x) = x := by
  funext i
  simp [pointOf]

/-- The address returned by this host uses the earlier three cycle points.
Both RAM openings retain the read address. The increment uses the read's
six bit coordinates and the value cycle point.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
private theorem native_claims (four :
      let base := (host.cells y.after.output).base
      let x := source.slotPoint y
      let r := host.cyclePoint y.after.output
      let bits := fieldTable (source.trace d)
      base.variantBits = Router.Cycles.tableAt a (Tables.variantBits a.widths bits) (slice x 0 10) r ∧
        base.pos0 = Router.Cycles.tableAt a (Tables.posTable bits 0) (slice x 6 3) r ∧
        base.pos1 = Router.Cycles.tableAt a (Tables.posTable bits 1) (slice x 9 3) r ∧
        base.shouldBranch = mleAt r (Tables.sbTable bits))
    (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (memory : ValueSupport.Reports source y d m)
    (out : source.BytecodeResult pre)
    (points : out.address.points = (source.bytecode y m).base.points)
    (truth : (out.address, source.trace d) ∈ Bytecode.configuredOutputLanguage a
      source.native (bytecodeOccupancy p.frame)) :
    CanonicalClaimsHold (source.nativeInput y m out.address) (fieldTable (source.trace d)) := by
  let s := source
  let r := Read.ConfiguredOutput.native (readPlan (portGeometry p.frame)).toPortPlan m.read
  let cfg := valueTables (geometry := portGeometry p.frame) s.native v
    ((Crossings.fromRouter y.after).sources s.records)
  have same : cfg.trace d = fieldTable (source.trace d) :=
    RecordValueChecked.same_trace s y d binary
  have bit : r.p = slice (s.slotPoint y) 0 6 := memory.point.trans (low_bits (s.slotPoint y))
  have values : m.value.values = Value.nativeValuesAt cfg r.aRam r.p m.value.r₅ d :=
    memory.openings.1
  have folds : foldOf (source.nativeInput y m out.address) = fun group =>
      mleAt out.address.aBc (Bytecode.configuredFoldTable a s.native (bytecodeOccupancy p.frame)
        out.address.points out.address.coefficients group) := by
    funext group
    cases group <;> simp only [foldOf, CycleSource.nativeInput, bytecodeFolds,
      Vector.getElem_ofFn] <;> rfl
  unfold CanonicalClaimsHold
  rw [folds]
  simp only [CycleSource.nativeInput, unpack]
  erw [unpack r.r₄, unpack r.aRam, unpack m.value.r₅]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, four.2.2.2, ?_⟩
  · have address : out.address.addressClaim = Bytecode.configuredAddressClaimAt a s.native
        (bytecodeOccupancy p.frame) out.address.points out.address.coefficients out.address.aBc
        (source.trace d) := truth.1
    rw [address, Bytecode.configured_address_claim_eq_opening a s.native (bytecodeOccupancy p.frame)
      out.address.points out.address.coefficients out.address.aBc (source.trace d),
      folds_at s.native (bytecodeOccupancy p.frame) out.address.points out.address.coefficients
        out.address.aBc, points]
    rfl
  · exact congrArg (fun u => u.ramRa) memory.values
  · rw [values]
    change mleAt m.value.r₅ (Value.ramAddressTable cfg d r.aRam) = _
    unfold Value.ramAddressTable
    rw [same]
    exact sum_table r.aRam m.value.r₅ (Tables.ramRa a.widths (fieldTable (source.trace d)))
  · exact four.1.trans (sum_table _ _ _)
  · exact four.2.1.trans (sum_table _ _ _)
  · exact four.2.2.1.trans (sum_table _ _ _)
  · rw [values]
    change mleAt m.value.r₅ (Value.incrementTable cfg d r.p) = _
    unfold Value.incrementTable
    rw [same, bit]
    exact sum_table (slice (s.slotPoint y) 0 6) m.value.r₅
      (Tables.incTable (fieldTable (source.trace d)))

/-- The sheet-zero identity and one-hot equations also settle every certified
digit mirror, including the RAM digits outside the bytecode test. -/
private theorem canonical (four :
      let base := (host.cells y.after.output).base
      let x := source.slotPoint y
      let r := host.cyclePoint y.after.output
      let bits := fieldTable (source.trace d)
      base.variantBits = Router.Cycles.tableAt a (Tables.variantBits a.widths bits) (slice x 0 10) r ∧
        base.pos0 = Router.Cycles.tableAt a (Tables.posTable bits 0) (slice x 6 3) r ∧
        base.pos1 = Router.Cycles.tableAt a (Tables.posTable bits 1) (slice x 9 3) r ∧
        base.shouldBranch = mleAt r (Tables.sbTable bits))
    (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (hot : ChunksOneHot a.widths (fieldTable (source.trace d)))
    (memory : ValueSupport.Reports source y d m)
    (out : source.BytecodeResult pre)
    (points : out.address.points = (source.bytecode y m).base.points)
    (truth : (out.address, source.trace d) ∈ Bytecode.configuredOutputLanguage a
      source.native (bytecodeOccupancy p.frame)) :
    PacketClaims.Canonical v (source.nativeInput y m out.address) d := by
  have same : (fun j => sheetZero (v.traceRow d j)) = fieldTable (source.trace d) :=
    RecordValueChecked.same_trace source y d binary
  unfold PacketClaims.Canonical
  rw [same]
  refine ⟨native_claims source y d m four binary memory out points truth, ?_⟩
  intro k _
  rw [(chunksOneHot_iff_mirrorResidual _ _).mp hot k, _root_.map_zero]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalNative
