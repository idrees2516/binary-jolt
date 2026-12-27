import BinaryJoltQed.Piop.Composition.Proofs.Reduction.Registered
import BinaryJoltQed.Piop.Straddle.Proofs.ValueCheck.Identity
import BinaryJoltQed.Piop.Straddle.Proofs.ValueCheck.Tiles

/-!
# A crossing family's share of the registered sum

A crossing family registers a trace gather and a RAM gather after its values, under the three
coefficients $(\lambda, \ell, h)$ that it draws after them
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`). The
trace gather pushes the trace weight scaled by $\lambda$ to the cycles with share $\lambda t$; the
RAM gather reads both old words, scaled by $\ell$ and $h$, with share $\ell l + h h'$. So the two
residuals sum to $\lambda e_0 + \ell e_1 + h e_2$, where $e_k$ is the true value of the $k$-th
weight minus the sent one (`CrossingGather.share_eq`). The errors are the straddle library's
discrepancies at the value witness the registration reads, so the share is its registered
residual (`CrossingGather.share_eq_registeredResidual`, from `Straddle.registeredResidual_eq`).

## Main results

* `Router.Cycles.Join.CrossingGather.gather_residual`,
  `Router.Cycles.Join.CrossingGather.ram_residual`: each residual, $\chi_0 e_0$ and
  $\chi_1 e_1 + \chi_2 e_2$.
* `Router.Cycles.Join.CrossingGather.share_eq`: the two residuals are $\sum_k \chi_k e_k$.
* `Router.Cycles.Join.CrossingGather.share_eq_registeredResidual`: they are the straddle
  library's registered residual.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Router.Cycles.Join.CrossingGather

open Interactive
open Verifier.Transcript (F128)
open Straddle (tileWeights trueFields)
open VirtualOperands (Omega RecordTable pair pair_smul)
open Router.Slots.Virtual (RoutedGather liveWeight)
open Composition.Epoch1 (registeredWitness)

variable {bundle : OracleBundle}

/-- The crossing gather with the coefficients `χ` in place of its own: the same values and
weights, scaled at registration by the drawn $(\lambda, \ell, h)$. -/
def withCoefficients (c : CrossingGather bundle) (χ : Fin 3 → F128) : CrossingGather bundle :=
  { c with coefficients := χ }

/-- **The errors of a crossing family's three registered values**: the true value of the trace
weight and of the two old-word weights at the value witness the registration reads, minus the
sent values (`Straddle.ValueFields.discrepancy`). They read no committed table, which is set to
zero here (`errors_eq`). -/
def errors (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data) : Fin 3 → F128 :=
  c.sent.discrepancy (trueFields logT c.shape (registeredWitness c data fun _ _ _ => 0)
    c.recordPoint c.theta)

/-- The errors read no committed table. -/
theorem errors_eq (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (committed : VirtualOperands.Committed F128) :
    c.sent.discrepancy (trueFields logT c.shape (registeredWitness c data committed)
      c.recordPoint c.theta) = c.errors logT data := by
  simp only [errors, Straddle.ValueFields.discrepancy, trueFields]
  rfl

/-- The errors do not depend on the coefficients. -/
theorem errors_withCoefficients (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (χ : Fin 3 → F128) : (c.withCoefficients χ).errors logT data = c.errors logT data :=
  rfl

/-- On the live ranks the masked old-word pairing is the straddle library's old-word value: the
live mask removes only zero tile weights. -/
theorem lane_pair (c : CrossingGather bundle) (w : Straddle.ValueWitness F128)
    (k : Straddle.Component) (lane : ℕ) (a : F128) :
    pair c.shape.logRecords (liveWeight (c.shape.table w) fun g b =>
        a * Omega.eval (tileWeights c.family c.shape.census c.recordPoint c.theta k) g b)
      (fun g => w.oldWords g lane) =
    a * Straddle.ramValue c.shape w lane
      (tileWeights c.family c.shape.census c.recordPoint c.theta k) := by
  simp only [pair, Straddle.ramValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b hb => ?_
  let z := Omega.eval (tileWeights c.family c.shape.census c.recordPoint c.theta k) g b
  have mask : (if g < c.shape.census.live then a * z else 0) = a * z := by
    by_cases live : g < c.shape.census.live
    · exact ite_eq_left live
    have absent : c.shape.census.unrank g = none := by
      cases hu : c.shape.census.unrank g with
      | none => rfl
      | some p => exact (live ((c.shape.census.unrank_isSome_iff g).mp (by simp [hu]))).elim
    trans (0 : F128)
    · exact ite_eq_right live
    unfold z
    rw [Straddle.tileWeights_eval c.shape.census (c.valid.1.trans c.valid.2) c.recordPoint
      c.theta k (Finset.mem_range.mp hb), absent]
    exact (mul_zero a).symm
  exact (congrArg (fun t : F128 => t * w.oldWords g lane b) mask).trans
    (mul_assoc a z (w.oldWords g lane b))

/-- **A crossing family's trace gather residual** is $\lambda e_0$: the trace weight scaled by
its coefficient $\lambda$, minus $\lambda$ times the sent trace value, at the value witness the
registration reads, for any committed table.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem gather_residual (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (committed : VirtualOperands.Committed F128) :
    c.gather.residual logT data = c.coefficients 0 * c.sent.discrepancy
      (trueFields logT c.shape (registeredWitness c data committed) c.recordPoint c.theta) 0 := by
  let truth := trueFields logT c.shape (registeredWitness c data committed) c.recordPoint c.theta
  let ω := tileWeights c.family c.shape.census c.recordPoint c.theta
  change [pair logT (c.table.push (fun g b => c.coefficients 0 * Omega.eval (ω .trace) g b))
    (c.source data)].sum - c.coefficients 0 * c.sent.trace =
      c.coefficients 0 * (truth.trace - c.sent.trace)
  rw [List.sum_singleton, RecordTable.push_smul, pair_smul, mul_sub]
  rfl

/-- **A crossing family's RAM gather residual** is $\ell e_1 + h e_2$: the two old words read
with the low and high weights scaled by $\ell$ and $h$, minus the same combination of the sent
values, at the value witness the registration reads, for any committed table.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem ram_residual (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (committed : VirtualOperands.Committed F128) :
    c.ram.residual logT data =
      c.coefficients 1 * c.sent.discrepancy (trueFields logT c.shape
          (registeredWitness c data committed) c.recordPoint c.theta) 1 +
        c.coefficients 2 * c.sent.discrepancy (trueFields logT c.shape
          (registeredWitness c data committed) c.recordPoint c.theta) 2 := by
  let w := registeredWitness c data committed
  let truth := trueFields logT c.shape w c.recordPoint c.theta
  let ω := tileWeights c.family c.shape.census c.recordPoint c.theta
  have lane := c.lane_pair w
  change [pair c.shape.logRecords (liveWeight (c.shape.table w)
      (fun g b => c.coefficients 1 * Omega.eval (ω .low) g b)) (fun g => w.oldWords g 0),
    pair c.shape.logRecords (liveWeight (c.shape.table w)
      (fun g b => c.coefficients 2 * Omega.eval (ω .high) g b)) (fun g => w.oldWords g 1)].sum -
    (c.coefficients 1 * c.sent.low + c.coefficients 2 * c.sent.high) =
      c.coefficients 1 * (truth.low - c.sent.low) + c.coefficients 2 * (truth.high - c.sent.high)
  rw [List.sum_cons, List.sum_singleton, lane .low 0 (c.coefficients 1),
    lane .high 1 (c.coefficients 2), add_sub_add_comm, mul_sub, mul_sub]
  rfl

/-- **A crossing family's share of the registered sum.** The residuals of its trace gather and
its RAM gather sum to $\lambda e_0 + \ell e_1 + h e_2$, with $(\lambda, \ell, h)$ its coefficients
and $e$ the errors of its three values at the value witness the registration reads, for any
committed table (`gather_residual`, `ram_residual`).
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem share_eq (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (committed : VirtualOperands.Committed F128) :
    ([c.gather, c.ram].map fun g => g.residual logT data).sum =
      ∑ k, c.coefficients k * c.sent.discrepancy
        (trueFields logT c.shape (registeredWitness c data committed) c.recordPoint c.theta) k := by
  rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton,
    c.gather_residual logT data committed, c.ram_residual logT data committed,
    Fin.sum_univ_three, ← add_assoc]

/-- **The share is the straddle library's registered residual.** When the trace claim passes
the registration's checks (`checked`), the residuals of the trace and RAM gathers sum to
`Straddle.registeredResidual` at the value witness the registration reads and the family's
coefficients (`share_eq`, `Straddle.registeredResidual_eq`).
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem share_eq_registeredResidual (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (committed : VirtualOperands.Committed F128)
    (checked : VirtualOperands.validate c.shape.logRecords
      [Straddle.traceClaim c.shape c.recordPoint c.theta c.sent] = .ok ()) :
    ([c.gather, c.ram].map fun g => g.residual logT data).sum =
      Straddle.registeredResidual logT c.shape (registeredWitness c data committed)
        c.recordPoint c.theta c.sent checked c.coefficients := by
  rw [share_eq logT c data committed, Straddle.registeredResidual_eq]

/-- **The share at drawn coefficients** is the dot product of the coefficients with the errors.
-/
theorem share_withCoefficients (logT : ℕ) (c : CrossingGather bundle) (data : bundle.Data)
    (χ : Fin 3 → F128) :
    ([(c.withCoefficients χ).gather, (c.withCoefficients χ).ram].map fun g =>
      g.residual logT data).sum = dotProduct χ (c.errors logT data) :=
  share_eq logT (c.withCoefficients χ) data fun _ _ _ => 0

end BinaryJoltQed.Piop.Router.Cycles.Join.CrossingGather
