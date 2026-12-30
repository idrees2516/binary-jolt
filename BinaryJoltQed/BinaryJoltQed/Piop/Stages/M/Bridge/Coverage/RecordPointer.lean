import BinaryJoltQed.Piop.Stages.M.Tail.RecordReduction

/-!
# The pointer tensor claims of the M record reduction

After its record rounds the M record reduction sends, at the record point $\rho$, one value per
certificate read: the $d$ digits, the mirrored reflections and the padding read. Its output
claims (`MRecordPointerClaims`) say that each value $v_k$ is the multilinear extension at
$\rho$ of read $k$'s table over the record slots. The verifier hands them to `reduce.cycles` as
tensor claims on the committed Boolean table
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375`,
`RecordReduction::verifier_claims`, which calls
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:182-206`, `claims_with`).

Read $k$ of a record is affine in that record's stored digit indicators:
$\mathrm{read}_k(i) = a_k + \sum_{u, e} w_k(u, e)\,\mathrm{stored}(i, u, e)$, and each stored
indicator is one committed cell at its packed address, or zero for an unallocated rank. The tensor
claim of read $k$ therefore has the cell weight
$\hat\omega_k(j, z) = \sum_i \mathrm{eq}(\rho, i) \sum_{u, e} [\mathrm{address}(i, u, e) = (j, z)]\,
w_k(u, e)$ and the value $v_k + a_k$: the public constant moves to the value side, where it adds in
characteristic two.

`M.MRecordPointerTensorClaims` states those claims at the level of this layer: as sums over the
committed cells of the pointer layout instead of the `TensorClaim` structure of the cycle
reduction, which lives in definitions this layer does not import. The cell weight
`M.pointerReadWeight` and the value are literally the `weight` and `value` fields of
`Integer.Bridge.pointerClaims`, and `M.pointerCell` is the `cells` field of
`Integer.Bridge.committedTable`, so outside this layer the two statements are the same by
unfolding.

## Main definitions

* `M.pointerCell`: a committed Boolean cell of the pointer layout as a field element.
* `M.pointerReadWeight`: the cell weight of a pointer read's tensor claim.
* `M.MRecordPointerTensorClaims`: the pointer tensor claims on the output of the record
  reduction.

## Main statements

* `M.mRecordPointerClaims_iff_tensor`: the output claims of the record reduction hold exactly
  when its pointer tensor claims hold.
* `M.mRecordPointerClaims_tensor`: the forward direction, which `reduce.cycles` uses.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer (cubeWeight multilinearAt)
open Integer.Bridge

namespace M

variable {O : OracleBundle} (view : BridgeView O) (certificate : PointerCertificateView view)

/-- **A committed Boolean cell** of the pointer layout, as $0$ or $1$, at a cycle and a
committed column.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs:735-749` -/
def pointerCell (d : O.Data) (cycle : Fin (2 ^ view.logT))
    (column : Fin (256 * 2 ^ view.pointer.committedSheetsLog)) : F128 :=
  if view.pointer.cell d cycle column then 1 else 0

/-- **The cell weight of pointer read `read`'s tensor claim** at the record point $\rho$:
$\sum_i \mathrm{eq}(\rho, i) \sum_{u, e} [\mathrm{address}(i, u, e) = (j, z)]\, w(u, e)$, where
$w(u, e)$ is the read's weight on the stored indicator of entry $e$ of digit $u$. A missing rank
contributes no cell.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:182-206` -/
def pointerReadWeight (cyclePoint : Fin view.logT → F128)
    (mirror : Fin certificate.mirrorCount → F128) (recordPoint : Fin view.logRecords → F128)
    (read : Fin certificate.readCount) (cycle : Fin (2 ^ view.logT))
    (column : Fin (256 * 2 ^ view.pointer.committedSheetsLog)) : F128 :=
  ∑ record : Fin (2 ^ view.logRecords), cubeWeight recordPoint record * ∑ digit, ∑ entry,
    if view.pointer.address record digit entry = some (cycle.val, column.val) then
      certificate.readWeight cyclePoint mirror read digit entry
    else 0

/-- **The pointer tensor claims** on the output of the M record reduction: for every read $k$,
the cell weights $\hat\omega_k$ summed against the committed cells give $v_k + a_k$, the sent
value plus the read's public constant at $r_3$ and the drawn mirror coefficients. These are the
claims `reduce.cycles` checks.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375` -/
def MRecordPointerTensorClaims (y : MRecordOutput view certificate) (d : O.Data) : Prop :=
  ∀ read, ∑ cycle, ∑ column,
      pointerReadWeight view certificate y.input.cyclePoint (mirrorCoefficients y.input.draws)
          y.point read cycle column * pointerCell view d cycle column =
    y.reads read +
      certificate.readConstant y.input.cyclePoint (mirrorCoefficients y.input.draws) read

/-- Summing one stored address against the cells picks its cell, with zero for an absent rank. -/
private theorem sum_address_cell (d : O.Data) (record : Fin (2 ^ view.logRecords))
    (digit : Fin view.pointer.digitCount) (entry : Fin (2 ^ view.pointer.width digit - 1))
    (w : F128) :
    (∑ cycle, ∑ column,
      (if view.pointer.address record digit entry = some (cycle.val, column.val)
        then w else 0) * pointerCell view d cycle column) =
      w * view.pointer.stored d record digit entry := by
  unfold PointerLayout.stored
  cases h : view.pointer.address record digit entry with
  | none => simp
  | some pair =>
    obtain ⟨t, y⟩ := pair
    by_cases hb : t < 2 ^ view.logT ∧ y < 256 * 2 ^ view.pointer.committedSheetsLog
    · let i : Fin (2 ^ view.logT) := ⟨t, hb.1⟩
      let j : Fin (256 * 2 ^ view.pointer.committedSheetsLog) := ⟨y, hb.2⟩
      erw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
      · simp [i, j, pointerCell, hb]
      · intro b hne
        simp [i, show y ≠ b.val from fun h => hne (Fin.ext h.symm)]
      · intro a hne
        simp [show t ≠ a.val from fun h => hne (Fin.ext h.symm)]
    · simp only [dite_eq_right hb, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have bad : ¬ (t = i.val ∧ y = j.val) := by
        rintro ⟨rfl, rfl⟩
        exact hb ⟨i.isLt, j.isLt⟩
      simp [bad]

/-- Commute a finite sum past both indices of a rectangular array. -/
private theorem sum_rect {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → F128) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [Finset.sum_comm (f := fun k i => ∑ j, f i j k)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **The cell sum of a pointer read's weight** is the read's extension at $\rho$ plus its
public constant: the stored indicators are the committed cells at their addresses, and the
equality weights of the records sum to one. -/
theorem sum_pointerReadWeight_mul_cell (cyclePoint : Fin view.logT → F128)
    (mirror : Fin certificate.mirrorCount → F128) (recordPoint : Fin view.logRecords → F128)
    (d : O.Data) (read : Fin certificate.readCount) :
    (∑ cycle, ∑ column,
      pointerReadWeight view certificate cyclePoint mirror recordPoint read cycle column *
        pointerCell view d cycle column) =
      multilinearAt recordPoint (certificate.readTable d cyclePoint mirror read) +
        certificate.readConstant cyclePoint mirror read := by
  simp only [multilinearAt, PointerCertificateView.readTable_eq, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_cubeWeight, one_mul]
  rw [add_comm (certificate.readConstant _ _ _), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [pointerReadWeight, Finset.sum_mul, mul_assoc]
  rw [sum_rect]
  refine Finset.sum_congr rfl fun record _ => ?_
  simp only [← Finset.mul_sum]
  congr 1
  rw [sum_rect]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_rect]
  exact Finset.sum_congr rfl fun entry _ => sum_address_cell view d record u entry _

/-- **The output claims of the M record reduction are its pointer tensor claims**: every sent
read is the true certificate read at $\rho$ exactly when every pointer tensor claim holds. -/
theorem mRecordPointerClaims_iff_tensor (y : MRecordOutput view certificate) (d : O.Data) :
    MRecordPointerClaims view certificate y d ↔
      MRecordPointerTensorClaims view certificate y d := by
  unfold MRecordPointerClaims MRecordPointerTensorClaims
  refine forall_congr' fun read => ?_
  rw [sum_pointerReadWeight_mul_cell]
  exact ⟨fun h => by rw [h]; rfl, fun h => ((add_left_inj _).mp h).symm⟩

/-- **The output claims of the M record reduction give the pointer tensor claims** that
`reduce.cycles` reads.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375` -/
theorem mRecordPointerClaims_tensor {y : MRecordOutput view certificate} {d : O.Data}
    (post : MRecordPointerClaims view certificate y d) :
    MRecordPointerTensorClaims view certificate y d :=
  (mRecordPointerClaims_iff_tensor view certificate y d).mp post

end M

end BinaryJoltQed.Piop.Stages
