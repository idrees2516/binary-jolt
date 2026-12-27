import BinaryJoltQed.Piop.Binary.Defs.Product
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Integer.Bridge.Statements
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Cube

/-!
# The product zero-check: degree, terminal and sum

This file proves the three facts that the host batch needs from the product member.

* The summand has degree at most three in every variable, so the degree cut of
  `productMember` never applies (`degreeOf_productPolynomial_le`, `productMember_summand`).
* The terminal check computes the summand at the final point from honest output values
  (`eval_productPolynomial`, `productMember_terminal`).
* The sum over the record cube is the residual table's extension at $\tau$
  (`cubeSum_productPolynomial`). It is zero when every record satisfies its product equation
  (`cubeSum_productPolynomial_eq_zero`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Piop.Hosted MvPolynomial
open Integer (cubeWeight multilinearAt)
open Integer.Records (pointEq)
open Integer.Bridge (tableExtension boundedPolynomial degreeOf_tableExtension
  eval_tableExtension eval_tableExtension_vertex cubeSum_eq_sum bitVertex)

variable {O : OracleBundle}

/-- The equality weights pair symmetrically: $\mathrm{eq}(x, y) = \mathrm{eq}(y, x)$. -/
theorem pointEq_comm {m : ℕ} (x y : Fin m → F128) : pointEq x y = pointEq y x := by
  unfold pointEq
  exact Finset.prod_congr rfl fun j _ => by ring

/-- **The equality polynomial at a point** $\rho$ is $\mathrm{eq}(\tau, \rho)$, the value that
Rust computes with `points::eq`. -/
theorem eval_equalityExtension {m : ℕ} (tau point : Fin m → F128) :
    eval point (equalityExtension tau) = pointEq tau point := by
  rw [equalityExtension, eval_tableExtension, multilinearAt,
    Fin.sum_univ_eq_sum_range (fun i => cubeWeight point i * cubeWeight tau i) (2 ^ m),
    Integer.Records.LayoutProof.sum_cubeWeight_mul, pointEq_comm]

/-- **The degree bound of the zero-check**: the summand has degree at most three in every
record variable. The equality factor and the two factors are linear in each variable, and the
trace and committed parts are linear too.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::degrees` -/
theorem degreeOf_productPolynomial_le (view : BinaryView O) (tau : Fin view.logRecords → F128)
    (data : O.Data) (round : Fin view.logRecords) :
    (productPolynomial view tau data).degreeOf round ≤ 3 := by
  unfold productPolynomial equalityExtension
  have hE := degreeOf_tableExtension
    (fun record : Fin (2 ^ view.logRecords) => cubeWeight tau record) round
  have hL := degreeOf_tableExtension (view.recordTable (view.left data)) round
  have hR := degreeOf_tableExtension (view.recordTable (view.right data)) round
  have hV := degreeOf_tableExtension (view.recordTable (view.virtualPart data)) round
  have hH := degreeOf_tableExtension (view.recordTable (view.high data)) round
  have hLR := (degreeOf_mul_le round _ _).trans (Nat.add_le_add hL hR)
  have hLRV := (degreeOf_add_le round _ _).trans (max_le hLR (hV.trans one_le_two))
  have hSum := (degreeOf_add_le round _ _).trans (max_le hLRV (hH.trans one_le_two))
  exact ((degreeOf_mul_le round _ _).trans (Nat.add_le_add hE hSum)).trans (by norm_num)

/-- **The degree cut of the product member never applies**: its summand is the zero-check's
polynomial itself. -/
theorem productMember_summand (view : BinaryView O) (tau : Fin view.logRecords → F128)
    (data : O.Data) :
    (productMember view tau).summand data = productPolynomial view tau data := by
  show boundedPolynomial 3 (productPolynomial view tau data) = _
  rw [boundedPolynomial, ite_eq_left (degreeOf_productPolynomial_le view tau data)]

/-- **The summand at a point** is the terminal value computed from the honest output values
there. -/
theorem eval_productPolynomial (view : BinaryView O) (tau : Fin view.logRecords → F128)
    (data : O.Data) (point : Fin view.logRecords → F128) :
    eval point (productPolynomial view tau data) =
      productTerminal tau point (productOutputs view data point) := by
  rw [productPolynomial, map_mul, eval_equalityExtension]
  simp only [map_add, map_mul, eval_tableExtension]
  rfl

/-- **Terminal agreement**: when the member's reported values are the honest values at its
point, the terminal check computes its summand at that point.

How to read it: `host` is what the terminal check reads. The premise says that the member's
own outputs are honest. The other host values do not matter.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductHost::terminal` -/
theorem productMember_terminal (view : BinaryView O) (tau : Fin view.logRecords → F128)
    (data : O.Data) (host : HostView view.logRecords 4)
    (hHonest : host.ownOutputs = (productMember view tau).outputs data host.windowPoint) :
    (productMember view tau).expectedFinalClaim host =
      eval host.windowPoint ((productMember view tau).summand data) := by
  show productTerminal tau host.windowPoint host.ownOutputs = _
  rw [productMember_summand, eval_productPolynomial, hHonest]
  rfl

/-- **The sum of the zero-check**: over the record cube, the summand sums to the extension of
the residual table at $\tau$, that is $\sum_i \mathrm{eq}(\tau, i)(A_i B_i + V_i + H_i)$. -/
theorem cubeSum_productPolynomial (view : BinaryView O) (tau : Fin view.logRecords → F128)
    (data : O.Data) :
    cubeSum (productPolynomial view tau data) =
      multilinearAt tau (view.recordTable (view.residual data)) := by
  rw [cubeSum_eq_sum, multilinearAt]
  refine Finset.sum_congr rfl fun record _ => ?_
  simp only [productPolynomial, equalityExtension, map_mul, map_add, eval_tableExtension_vertex]
  rfl

/-- **Zero sum when the roles hold**: if every record satisfies its product equation, the
zero-check's input claim zero is the true sum, for every $\tau$.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductHost::input` -/
theorem cubeSum_productPolynomial_eq_zero (view : BinaryView O)
    (tau : Fin view.logRecords → F128) (data : O.Data) (hRoles : view.RolesHold data) :
    cubeSum (productPolynomial view tau data) = 0 := by
  rw [cubeSum_productPolynomial, multilinearAt]
  refine Finset.sum_eq_zero fun record _ => ?_
  rw [show view.recordTable (view.residual data) record = 0 from hRoles record record.isLt,
    mul_zero]

end BinaryJoltQed.Piop.Binary
