import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Join

/-!
# The prepared part of the reserved join

On the pointer route read from the data, record preparation recovers the honest outputs
of every provider before the crossings. The two crossing sums remain separate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Interactive Interaction Verifier.Transcript
open Integer (multilinearAt)
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
open private Integer.Bridge.gather_on_live Integer.Bridge.endpoint_live
  Integer.Bridge.pushed_at_point from BinaryJoltQed.Piop.Integer.Bridge.Proofs.Configured
open private Integer.Bridge.mProducts from BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}

/-- The pushed weights from the record member are the extensions of the actual
pointer indicators, with off-live weights zero even for padded record ranks. -/
theorem prepared_push (m : MJoin v) (c : PointerCertificateView v)
    (after : m.toJoinHost.AfterBatch) (d : B.Data)
    (prep : (m.mInput after.output after.outcome, d) ∈
      recordPreparationInputLanguage v c m.weights (m.toJoinHost.bitPoint after.output)
        (m.toJoinHost.cyclePoint after.output) (Integer.Bridge.readPlan v).get) :
    ∀ source, (m.mInput after.output after.outcome).pushed source =
      multilinearAt (m.toJoinHost.cyclePoint after.output)
        (atBitPoint (m.toJoinHost.bitPoint after.output) (pushedWeightTable v (m.weights source) d)) := by
  intro source
  exact (prep.1 source).trans (Integer.Bridge.pushed_at_point v c d (m.weights source) _ _
    (Integer.Bridge.gather_on_live v m.coverage.membershipPoint m.coverage.coefficients
      (Integer.Bridge.endpoint_live v) source)).symm

/-- Two record input projections determine the entire initial block of the join.
Any crossing values after that block are irrelevant to this equality. -/
theorem take_record {n : ℕ} (xs ys : List F128) (len : xs.length = ys.length)
    (push : ∀ j : Fin v.sourceCount, xs.getD j 0 = ys.getD j 0)
    (reads : ∀ j : Fin n, xs.getD (v.sourceCount + j.val) 0 =
      ys.getD (v.sourceCount + j.val) 0) :
    xs.take (v.sourceCount + n) = ys.take (v.sourceCount + n) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_take, len]
  intro i hx hy
  rw [List.length_take] at hx hy
  have same : xs.getD i 0 = ys.getD i 0 := by
    by_cases h : i < v.sourceCount
    · exact push ⟨i, h⟩
    · have eq := reads ⟨i - v.sourceCount, by omega⟩
      simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using eq
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at same
  rw [List.getElem_take, List.getElem_take]
  exact same

/-- On the pointer route selected by the data, preparation recovers exactly the part
of the joined output before the crossing provider. The two crossing sums are separate. -/
theorem prepared_join (m : MJoin v) (s : IntegerSource m p)
    (c : PointerCertificateView v) (after : m.toJoinHost.AfterBatch) (d : B.Data)
    (agree : PointersAgree v d m.pointer) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d)
    (prep : (m.mInput after.output after.outcome, d) ∈
      recordPreparationInputLanguage v c m.weights (m.toJoinHost.bitPoint after.output)
        (m.toJoinHost.cyclePoint after.output) (Integer.Bridge.readPlan v).get) :
    let reg := m.toJoinHost.registered
    let off := ((reg.integer.toList ++ reg.products ++ reg.bigint.toList).map
      Router.Cycles.Join.Provider.outputCount).sum
    (List.ofFn after.output.values).take off =
      (reg.honestOutputs d (m.toJoinHost.bitPoint after.output)
        (m.toJoinHost.cyclePoint after.output)).take off := by
  intro reg off
  let bits := m.toJoinHost.bitPoint after.output
  let x := m.toJoinHost.cyclePoint after.output
  let reads := Integer.Bridge.readPlan v
  let values := reg.honestOutputs d bits x
  have products : reg.products = [] := List.map_eq_nil_iff.mp
    (reg.products_kind.trans (congrArg Router.Cycles.Join.Families.binaryKinds s.families))
  have big : reg.bigint.map Router.Cycles.Join.Provider.kind = none :=
    reg.bigint_kind.trans (congrArg Router.Cycles.Join.Families.bigintKind s.families)
  have absent : reg.bigint = none := by simpa using big
  have integer : reg.integer = some (mProvider v m.weights m.coverage.gatherValues m.pointer) :=
    m.integer_eq
  have width : off = v.sourceCount + reads.length := by
    unfold off
    rw [integer, products, absent]
    change (mProvider v m.weights m.coverage.gatherValues m.pointer).outputCount + 0 = _
    rw [Nat.add_zero, Router.Cycles.Join.Provider.outputCount, Router.Cycles.Join.Provider.products]
    erw [Integer.Bridge.mProducts, List.length_ofFn]
    rfl
  have honest : (mRecordInput v reads.length values (multilinearAt x (v.adviceTable d))
      (multilinearAt x (v.otherCountTable d)), d) ∈
      recordTraceLanguage v m.weights bits x reads.get := by
    unfold values Router.Cycles.Join.Registered.honestOutputs Router.Cycles.Join.Registered.joinProviders
    erw [integer, List.flatMap_cons]
    exact (mRecordInput_honest v m.weights m.coverage.gatherValues m.pointer _ d bits x _ _
      agree).mpr ⟨rfl, rfl, parity, hot, Integer.Bridge.gather_on_live v m.coverage.membershipPoint
        m.coverage.coefficients (Integer.Bridge.endpoint_live v)⟩
  rw [width]
  refine take_record (v := v) _ _ ?_ (fun j =>
    (prepared_push m c after d prep j).trans (honest.1 j).symm)
    (fun j => (prep.2.2.1 j).trans (honest.2.1 j).symm)
  change (List.ofFn after.output.values).length = (reg.honestOutputs d bits x).length
  exact (List.length_ofFn (f := after.output.values)).trans
    (Router.Cycles.Join.providerOutputs_length reg.joinProviders d bits x).symm

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
