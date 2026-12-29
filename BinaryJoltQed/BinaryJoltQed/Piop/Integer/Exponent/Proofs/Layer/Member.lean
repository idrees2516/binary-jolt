import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Layer.Checks
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Integer.Bridge.Statements
import BinaryJoltQed.Piop.Chains.Proofs.Composition

/-!
# One BitZ layer inside a shared tick

Inside a shared tick a BitZ layer splits into an opening, Sum-check rounds batched with a Keccak
layer, a report and a closing. This file gives those pieces for one integer layer and proves
what `Chains.Layer.Sound` asks of them.

* The opening binds the parent claim and sends nothing. The parent claim is a Sum-check claim
  about the summand `eq(ζ, X) · ∏_h Ṽ_h(X)`, of degree at most `5` in each variable.
* The report is the four children at the round point. The verifier's term is
  `eq(ζ, r) · ∏_h v_h`, which is the summand at `r` on the honest report.
* The closing draws the two-coordinate selector. A wrong report passes it only on a collision,
  at error `2 / 2 ^ 128`. Unlike the lone layer, it does not check the product of the children:
  the tick's terminal check covers that.

## Main definitions

* `eqWeight`, `memberSummand`, `memberReport`, `memberTerm`: the Sum-check part.
* `memberOpening`, `memberClosing`: the steps around the rounds.

## Main statements

* `cubeSum_memberSummand`, `degreeOf_memberSummand_le`, `memberReport_term`.
* `memberOpening_secure`, `memberClosing_secure`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.LayerProof

open Interactive Interaction Sumcheck BF128Ghash ExponentModel OracleComp MvPolynomial
open scoped ENNReal Interactive.Choreo.ProtocolNotation
open BinaryJoltQed.Piop.Hosted (Step Secure)
open BinaryJoltQed.Piop.Chains (restrict doneSecure)

local notation "F" => ConcreteBF128Ghash

attribute [local instance] fieldComparison lawfulFieldComparison

/-! ### The summand, the report and the term -/

/-- **The equality weight of two points**: the product over coordinates of
`(1 - x k) · (1 - r k) + x k · r k`. It is Rust's `eq`, which in characteristic two multiplies
the factors `1 + x k + r k`.
`crates/binary-jolt-verifier/src/points.rs:86` (`eq`) -/
def eqWeight {n : ℕ} (x r : Fin n → F) : F :=
  ∏ k, ((1 - x k) * (1 - r k) + x k * r k)

variable {m q : ℕ}

section Summand

variable (a : ExponentSchedule m) (p : Fin m → ZMod q) (l : ℕ)

/-- A parent is the product of its four children, on every layer of the forest. -/
theorem nodeTable_eq_prod (hl : l < a.layerCount) (t : ℕ → ℕ → F)
    (i : Fin (2 ^ a.parentVars l)) :
    nodeTable a p t l i = ∏ h : Fin 4, childTable a p t l h i := by
  unfold nodeTable
  rw [show a.layerCount - l = (a.layerCount - l - 1) + 1 by omega, forestValue]
  rfl

/-- **The summand of a layer in a shared tick**, for the tables `t` and the parent point `x`:
`eq(x, X) · ∏_h Ṽ_h(X)`, with `Ṽ_h` the multilinear extension of child `h`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:410-413` (`Tick::verify`, `bitz_term`) -/
def memberSummand (t : ℕ → ℕ → F) (x : Fin (a.parentVars l) → F) :
    MvPolynomial (Fin (a.parentVars l)) F :=
  eqPolynomial x * ∏ h : Fin 4, Bridge.tableExtension (childTable a p t l h)

/-- **The honest report**: the four children at the round point `r`, for the tables `t`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:408-409` (`Tick::verify`, `children`) -/
def memberReport (t : ℕ → ℕ → F) (r : Fin (a.parentVars l) → F) : Fin 4 → F :=
  fun h => multilinearAt r (childTable a p t l h)

/-- **The verifier's term** from the parent point `x`, the round point `r` and the reported
children `values`: `eq(x, r) · ∏_h values h`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:410-413,438-439,443`
(`Tick::verify`, `bitz_term`) -/
def memberTerm {n : ℕ} (x r : Fin n → F) (values : Fin 4 → F) : F :=
  eqWeight x r * ∏ h, values h

/-- **The parent claim is a Sum-check claim about the summand.** The sum of `memberSummand`
over the Boolean cube is the parent table's extension at `x`. The premise `hl` says the layer
lies inside the forest, where each parent is the product of its children. -/
theorem cubeSum_memberSummand (hl : l < a.layerCount) (t : ℕ → ℕ → F)
    (x : Fin (a.parentVars l) → F) :
    Hosted.cubeSum (memberSummand a p l t x) = multilinearAt x (nodeTable a p t l) := by
  rw [Bridge.cubeSum_eq_sum, multilinearAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : eval (Bridge.bitVertex i) (eqPolynomial x) = cubeWeight x i := by
    rw [eqPolynomial_symm]
    exact (Bridge.cubeWeight_eq_eval x i).symm
  rw [memberSummand, map_mul, hw, map_prod]
  simp only [Bridge.eval_tableExtension_vertex, nodeTable_eq_prod a p l hl t i]

/-- **The summand has degree at most `5` in each variable**: one for the equality factor and
one for each of the four children. Rust's degree is `ARITY + 1`.
`crates/binary-jolt-verifier/src/chains.rs:141` (`Tick::shared_degrees`) -/
theorem degreeOf_memberSummand_le (t : ℕ → ℕ → F) (x : Fin (a.parentVars l) → F)
    (j : Fin (a.parentVars l)) : (memberSummand a p l t x).degreeOf j ≤ 5 := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hprod : degreeOf j (∏ h : Fin 4, Bridge.tableExtension (childTable a p t l h)) ≤ 4 :=
    (degreeOf_prod_le _ _ _).trans
      ((Finset.sum_le_sum fun h _ => Bridge.degreeOf_tableExtension _ j).trans (by simp))
  have heq := eqPolynomial_degreeOf (R := F) x j
  omega

/-- **The honest report gives the summand's value.** The term of the honest children at `r`
is the summand at `r`. -/
theorem memberReport_term (t : ℕ → ℕ → F) (x r : Fin (a.parentVars l) → F) :
    memberTerm x r (memberReport a p l t r) = eval r (memberSummand a p l t x) := by
  simp only [memberTerm, memberReport, memberSummand, eqWeight, map_mul, map_prod,
    Bridge.eval_tableExtension, eqPolynomial_expanded, map_add, map_sub, map_one, eval_C,
    eval_X]

end Summand

/-! ### The opening and the closing -/

variable (l : ℕ)

variable (s : SplitSources) (a : ExponentSchedule s.system.logBits)
  (p : Fin s.system.logBits → ZMod q) (table : (exponentOracles s a).Data → ℕ → ℕ → F)

/-- **The opening of a layer in a shared tick**: it keeps the parent claim and sends and draws
nothing.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:383` (`Tick::verify`, `value`) -/
def memberOpening : Step (exponentOracles s a) (LayerState a l) (LayerState a l)
    OracleProtocolSpec.done :=
  fun x => Choreo.done x (OracleMap.id _)

/-- **The closing of a layer in a shared tick.** From the parent claim, the round point and the
four reported children, it draws the selector `λ`. The next claim is at the child point, with
value the children interpolated at `λ`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:453` (`Tick::verify`, `draw_child`) -/
def memberClosing :
    Choreo.OracleScript (LayerState a l × (Fin (a.parentVars l) → F) × (Fin 4 → F))
      (exponentOracles s a) (LayerState a (l + 1)) (exponentOracles s a) selectorProtocolSpec :=
  protocol
    input ending, oracles tables
    verifier sends challenge selector : Fin 2 → ConcreteBF128Ghash
    output ⟨a.childPoint l ending.2.1 selector,
        ∑ child : Fin 4, cubeWeight selector child * ending.2.2 child⟩, oracles tables

/-- The honest reports for the tables `table`: the reported children are the children at the
round point. -/
def honestReports :
    Set ((LayerState a l × (Fin (a.parentVars l) → F) × (Fin 4 → F)) × (exponentOracles s a).Data) :=
  {z | z.1.2.2 = memberReport a p l (table z.2) z.1.2.1}

/-- **The opening is secure** from true parent claims to true Sum-check claims about
`memberSummand`, with any side condition `extra`, at error zero. -/
theorem memberOpening_secure (hl : l < a.layerCount) (extra : (exponentOracles s a).Data → Prop) :
    Secure True (memberOpening l s a) (restrict (correct s a p table l) extra)
      (restrict {c | c.1.claim = Hosted.cubeSum (memberSummand a p l (table c.2) c.1.point)}
        extra)
      (restrict {c | c.1.claim = Hosted.cubeSum (memberSummand a p l (table c.2) c.1.point)}
        extra)
      (fun _ => 0) := by
  have hset : restrict (correct s a p table l) extra =
      restrict {c | c.1.claim = Hosted.cubeSum (memberSummand a p l (table c.2) c.1.point)}
        extra := by
    ext c
    simp only [restrict, correct, Set.mem_ofPred_eq, cubeSum_memberSummand a p l hl]
  rw [← hset]
  exact doneSecure _

/-- **A wrong report passes the selector only on a collision.** The closing is round-by-round
sound from honest reports to true next claims, with any side condition `extra`, at error
`2 / 2 ^ 128`. This is the selector half of the lone layer's child check. -/
theorem memberClosing_sound (extra : (exponentOracles s a).Data → Prop) :
    (Choreo.oracleVerifier (memberClosing l s a)).rbrSoundnessUsing
      (restrict (honestReports l s a p table) extra)
      (restrict (correct s a p table (l + 1)) extra)
      ⟨Choreo.uniformDraw selectorProtocolSpec⟩ (fun _ => 2 * fieldAtom) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨z, d⟩ hz => ?_
  let w := fun i => multilinearAt z.2.1 (childTable a p (table d) l i)
  let good (u : Fin 2 → F) := extra d ∧ multilinearAt u z.2.2 = multilinearAt u w
  refine .oracleChallenge good (fun _ => ?_) fun u => .done fun hn ha => hn ?_
  · change Pr{let u ← $ᵗ (Fin 2 → F)}[good u] ≤ 2 * fieldAtom
    by_cases he : extra d
    · have hv : z.2.2 ≠ w := fun h => hz ⟨h, he⟩
      have hc := mle_collision (n := 2) z.2.2 w hv
      rw [Nat.cast_ofNat] at hc
      exact (prEvent_mono _ _ _ fun _ ht => ht.2).trans hc
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ ht => he ht.1).trans_le bot_le
  · obtain ⟨-, ho, he⟩ := (Choreo.oracleVerifier_validAcceptance_iff _ z d _ _).mp ha
    exact ⟨he, ho.trans (child_interpolation a p (table d) l z.2.1 u)⟩

/-- **The closing is perfectly complete**: honest children interpolate the true next claim. -/
theorem memberClosing_complete (extra : (exponentOracles s a).Data → Prop) :
    Choreo.PerfectlyComplete (memberClosing l s a)
      {x | x.1 ∈ restrict (honestReports l s a p table) extra}
      {y | y.1 ∈ restrict (correct s a p table (l + 1)) extra} := by
  rintro ⟨z, d⟩ w ⟨hz, he⟩ obs hobs
  simp only [Choreo.jointRun, memberClosing, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨u, -, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  refine ⟨by simp, ?_, he⟩
  change _ = multilinearAt (a.childPoint l z.2.1 u) (nodeTable a p (table d) (l + 1))
  rw [child_interpolation a p (table d) l z.2.1 u]
  exact congrArg (multilinearAt u) hz

/-- **The closing is secure** from honest reports to true next claims, with any side condition
`extra`, at error `2 / 2 ^ 128`. -/
theorem memberClosing_secure (extra : (exponentOracles s a).Data → Prop) :
    Secure True (memberClosing l s a) (restrict (honestReports l s a p table) extra)
      (restrict (correct s a p table (l + 1)) extra)
      (restrict (correct s a p table (l + 1)) extra) (fun _ => 2 * fieldAtom) where
  complete _ := memberClosing_complete l s a p table extra
  sound := memberClosing_sound l s a p table extra

end BinaryJoltQed.Piop.Integer.LayerProof
