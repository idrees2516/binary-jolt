import BinaryJoltQed.Piop.Memory.Read.Proofs.MemberClaims
import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Cube
import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.OutputDraw

/-!
# The claimed sums of the pair batch before the first round

The members of the pair batch are sums of products of four tables. Before the first round each
member sums over the Boolean cube to one entry of `pairSums`. The registers member gives the six
register values combined by the six coefficients. The RAM and output members give the entries of
`readSums`, as in the batch without pair reads.

## Main definitions

* `fourMemberValue`: the value of a member when each of its tables is evaluated.
* `pairMemberFactors`: the four tables of each term of each member.
* `pairSums`: the true sums of the three members of the pair batch.

## Main statements

* `fourProductSum_eval`: evaluating a restricted sum of four-table products evaluates each table.
* `registers_fourMemberValue`, `ram_fourMemberValue`, `output_fourMemberValue`: the members of
  the pair batch in terms of those of the batch without pair reads.
* `registers_state_cube_sum`: the registers factors over any register state sum to the three
  register reads over that state.
* `pairBatch_initial_iff`: the initial claim of the pair batch holds exactly when $\beta$
  combines `pairSums` to the claimed sum.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open CPoly Interactive Sumcheck Matrix
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)

attribute [local instance] fieldComparison lawfulFieldComparison

/-- **The value of a member of four-table products** when each table is evaluated by
`evaluate`: the sum over the terms of the products of the four evaluated tables. It is the
four-table counterpart of `memberValue`. -/
def fourMemberValue {n m : ℕ} (evaluate : ((Fin n → Fin 2) → F128) → F128)
    (factors : Fin m → Fin 4 → (Fin n → Fin 2) → F128) : F128 :=
  ∑ term, evaluate (factors term 0) * evaluate (factors term 1) * evaluate (factors term 2) *
    evaluate (factors term 3)

/-- **Evaluating a restricted sum of four-table products evaluates each table.** Suppose that
`evaluate` gives the value of every restricted table at the point `x` (premise `hEval`). Then the
sum of products takes the value `fourMemberValue evaluate factors` at `x`. -/
theorem fourProductSum_eval {n remaining : ℕ} (fixed : FixedChallenges n remaining)
    (x : Fin remaining → F128) (evaluate : ((Fin n → Fin 2) → F128) → F128)
    (hEval : ∀ f, (restrictedTable fixed f).eval x = evaluate f) (terms : ℕ)
    (factors : Fin (terms + 1) → Fin 4 → (Fin n → Fin 2) → F128) :
    (fourProductSumPolynomial fixed terms factors).eval x = fourMemberValue evaluate factors := by
  induction terms with
  | zero =>
    simp only [fourProductSumPolynomial, fourProductPolynomial, CMvPolynomial.eval_mul, hEval,
      fourMemberValue]
    erw [Fin.sum_univ_one]
  | succ terms ih =>
    rw [fourProductSumPolynomial, CMvPolynomial.eval_add, ih, fourMemberValue, fourMemberValue,
      Fin.sum_univ_succ (n := terms + 1)]
    simp only [fourProductPolynomial, CMvPolynomial.eval_mul, hEval]

/-- A fourth factor that evaluates to one leaves the product of the other three. -/
private theorem padFactors_eval {α : Type} (evaluate : (α → F128) → F128)
    (one : evaluate (fun _ => 1) = 1) (factors : Fin 3 → α → F128) :
    evaluate (padFactors factors 0) * evaluate (padFactors factors 1) *
        evaluate (padFactors factors 2) * evaluate (padFactors factors 3) =
      evaluate (factors 0) * evaluate (factors 1) * evaluate (factors 2) := by
  simp [padFactors, one]

section Cube

variable (config : ReadConfig) {oracle : OracleBundle} {plan : PortPlan}
  (hooks : PortHooks config oracle plan) (bits : ReadBits config) (data : oracle.Data)
  (p : Fin 6 → F128) (r₃ : Fin config.logT → F128) (τ : Fin config.logKRam → F128)

/-- **The registers factors over a register state sum to the three reads over that state.**
Take the factors of `registerStateFactors` over the state `state`. Their product, summed over
the Boolean cube, is $\gamma$ times the three register reads over `state`
(`stateRegisterReads`). With `Tables.regVal` as the state this is `registers_cube_sum`.
`crates/binary-jolt-verifier/src/stages/memory/read/registers_read_checking.rs::derive_output_term` -/
theorem registers_state_cube_sum (state : Fin 32 → Fin 64 → Fin (2 ^ config.logT) → F128)
    (γ : Fin 3 → F128) :
    ∑ point : BooleanPoint config,
        registerStateFactors config bits state p r₃ γ 0 point *
          registerStateFactors config bits state p r₃ γ 1 point *
          registerStateFactors config bits state p r₃ γ 2 point =
      γ ⬝ᵥ stateRegisterReads config bits state p r₃ := by
  let table := readFieldTable bits
  let selectors := fun k j =>
    γ 0 * Tables.rs1Ra config.widths table config.pub k j +
    γ 1 * Tables.rs2Ra config.widths table config.pub k j +
    γ 2 * Tables.rdWa config.widths table config.pub k j
  have placed := sum_register_cells config (fun k j =>
    Protocol.eq r₃ (Protocol.bits j) * selectors k j * mleAt p (fun i => state k i j))
  refine Eq.trans ?_ (placed.trans ((read_sum p r₃ selectors state).trans ?_))
  · refine Finset.sum_congr rfl fun point _ => ?_
    simp [registerStateFactors, selectors, table, mul_assoc]
  · refine (combined_reads p r₃ γ (Tables.rs1Ra config.widths table config.pub)
      (Tables.rs2Ra config.widths table config.pub) (Tables.rdWa config.widths table config.pub)
      state).trans ?_
    simp only [stateRegisterReads, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, table]

end Cube

/-- **The true sums of the three members of the pair batch.** The registers member sums to the
six register values combined by the six coefficients: the three reads over the register state
with pair writes, then the three high reads (`pairDot`). The RAM and output members sum to the
entries of `readSums`, as in the batch without pair reads.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def pairSums (config : ReadConfig) {oracle : OracleBundle} {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (bits : ReadBits config) (data : oracle.Data)
    (tag : Fin (2 ^ config.logT) → F128) (high : HighIncrements config.logT) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (draws : PortDraws config.logKRam plan) : Fin 3 → F128 :=
  ![pairDot γ (stateRegisterReads config bits (pairRegisterState config bits high) p r₃,
      trueHighReads config bits tag high p r₃),
    readSums config hooks bits data p r₃ τ γ.1 draws 1,
    readSums config hooks bits data p r₃ τ γ.1 draws 2]

section Claims

variable (config : ReadConfig) (oracle : OracleBundle) (bitsOf : oracle.Data → ReadBits config)
    {plan : PortPlan} (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (data : oracle.Data) (p : Fin 6 → F128) (r₃ : Fin config.logT → F128)
    (τ : Fin config.logKRam → F128) (γ : PairCoefficients) (draws : PortDraws config.logKRam plan)
    (β : Fin 3 → F128) (s : F128)

/-- **The four tables of each term of a member of the pair batch**, as `pairMembers` reads them
from the oracle data `data`. Term zero is the native term, term one the reflected term, and the
rest are the port terms. -/
abbrev pairMemberFactors (member : Fin 3) :
    Fin (endpointCount plan + 2) → Fin 4 → BooleanPoint config → F128 :=
  Fin.cons (padFactors (portStateMemberFactors config hooks (bitsOf data) data
      (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ τ γ.1
      (protectionCoefficient plan draws.2) member))
    (Fin.cons (if member = 0 then pairRegisterFactors config (bitsOf data) (reads.tag data)
          (reads.high data) p r₃ γ.2 else fun _ _ => 0)
      fun term => padFactors (if member = 1 then
          portRamTerms config hooks (bitsOf data) data p r₃
            (protectionCoefficient plan draws.2) draws term
        else fun _ _ => 0))

/-- **The registers member of the pair batch is its native term plus its reflected term**, for
every evaluation `evaluate` of the tables that sends the constant tables one and zero to one and
zero. The native term reads the register state with pair writes. The port terms vanish. -/
theorem registers_fourMemberValue (evaluate : (BooleanPoint config → F128) → F128)
    (one : evaluate (fun _ => 1) = 1) (zero : evaluate (fun _ => 0) = 0) :
    fourMemberValue evaluate
        (pairMemberFactors config oracle bitsOf hooks reads data p r₃ τ γ draws 0) =
      evaluate (registerStateFactors config (bitsOf data)
          (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ γ.1 0) *
        evaluate (registerStateFactors config (bitsOf data)
          (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ γ.1 1) *
        evaluate (registerStateFactors config (bitsOf data)
          (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ γ.1 2) +
      evaluate (pairRegisterFactors config (bitsOf data) (reads.tag data) (reads.high data) p r₃
          γ.2 0) *
        evaluate (pairRegisterFactors config (bitsOf data) (reads.tag data) (reads.high data) p
          r₃ γ.2 1) *
        evaluate (pairRegisterFactors config (bitsOf data) (reads.tag data) (reads.high data) p
          r₃ γ.2 2) *
        evaluate (pairRegisterFactors config (bitsOf data) (reads.tag data) (reads.high data) p
          r₃ γ.2 3) := by
  have native : portStateMemberFactors config hooks (bitsOf data) data
      (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ τ γ.1
      (protectionCoefficient plan draws.2) 0 =
      registerStateFactors config (bitsOf data)
        (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ γ.1 := rfl
  rw [fourMemberValue, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [pairMemberFactors, Fin.cons_zero, Fin.cons_succ, native,
    padFactors_eval evaluate one, zero_ne_one, ↓reduceIte, zero, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- The two conditions on the member index that the RAM and output members decide. -/
private theorem member_conditions :
    ((1 : Fin 3) = 0 ↔ False) ∧ ((2 : Fin 3) = 0 ↔ False) ∧ ((2 : Fin 3) = 1 ↔ False) := by
  decide

/-- **The RAM member of the pair batch has the value of the batch without pair reads.** This
holds for every evaluation `evaluate` of the tables that sends the constant tables one and zero
to one and zero. The register state does not enter the RAM member. -/
theorem ram_fourMemberValue (evaluate : (BooleanPoint config → F128) → F128)
    (one : evaluate (fun _ => 1) = 1) (zero : evaluate (fun _ => 0) = 0) :
    fourMemberValue evaluate
        (pairMemberFactors config oracle bitsOf hooks reads data p r₃ τ γ draws 1) =
      memberValue evaluate (readFactors config hooks (bitsOf data) data p r₃ τ γ.1 draws 1) := by
  have native (state : Fin 32 → Fin 64 → Fin (2 ^ config.logT) → F128) :
      portStateMemberFactors config hooks (bitsOf data) data state p r₃ τ γ.1
        (protectionCoefficient plan draws.2) 1 =
      portRamReadFactors config hooks (bitsOf data) data p r₃
        (protectionCoefficient plan draws.2) := rfl
  rw [fourMemberValue, memberValue, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [pairMemberFactors, readFactors, portMemberFactors, Fin.cons_zero, Fin.cons_succ,
    native, padFactors_eval evaluate one, member_conditions.1, ↓reduceIte, zero, mul_zero,
    zero_add]

/-- **The output member of the pair batch has the value of the batch without pair reads**, for
every evaluation that sends the constant tables one and zero to one and zero. -/
theorem output_fourMemberValue (evaluate : (BooleanPoint config → F128) → F128)
    (one : evaluate (fun _ => 1) = 1) (zero : evaluate (fun _ => 0) = 0) :
    fourMemberValue evaluate
        (pairMemberFactors config oracle bitsOf hooks reads data p r₃ τ γ draws 2) =
      memberValue evaluate (readFactors config hooks (bitsOf data) data p r₃ τ γ.1 draws 2) := by
  have native (state : Fin 32 → Fin 64 → Fin (2 ^ config.logT) → F128) :
      portStateMemberFactors config hooks (bitsOf data) data state p r₃ τ γ.1
        (protectionCoefficient plan draws.2) 2 =
      portOutputFactors config hooks (bitsOf data) data p τ := rfl
  rw [fourMemberValue, memberValue, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [pairMemberFactors, readFactors, portMemberFactors, Fin.cons_zero, Fin.cons_succ,
    native, padFactors_eval evaluate one, member_conditions.2.1, member_conditions.2.2,
    ↓reduceIte, zero, mul_zero, zero_add]

/-- **The initial claim of the pair batch holds exactly when $\beta$ combines the true sums to
the claimed sum.** Read the left side as: the claimed sum `s` with coefficients `β` is the grid
sum of the batch before the first round. The right side is $\beta \cdot$ `pairSums`. The premise
`active` says that the port reads are disjoint, which the RAM member's cube sum needs.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
theorem pairBatch_initial_iff
    (active : PortReadsDisjoint config hooks (bitsOf data) data) :
    ((s, (β, fun _ => initialStatement config)), fun _ => data) ∈
        (Summand.sumOf (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws)).language
          ![0, 1] (config.logKRam + config.logT) ↔
      β ⬝ᵥ pairSums config hooks (bitsOf data) data (reads.tag data) (reads.high data) p r₃ τ γ
        draws = s := by
  refine (Summand.mem_sumOf_language _ _ _ _ _ _).trans ?_
  apply iff_of_eq
  refine congrArg (· = s) (Finset.sum_congr rfl fun member _ => congrArg (β member * ·) ?_)
  refine Eq.trans (Finset.sum_congr rfl fun point _ =>
    fourProductSum_eval (initialStatement config) _ (fun f => f point)
      (initial_factor config point) (endpointCount plan + 1)
      (pairMemberFactors config oracle bitsOf hooks reads data p r₃ τ γ draws member)) ?_
  fin_cases member
  · refine (Finset.sum_congr rfl fun point _ =>
      registers_fourMemberValue config oracle bitsOf hooks reads data p r₃ τ γ draws
        (fun f => f point) rfl rfl).trans ?_
    rw [Finset.sum_add_distrib, registers_state_cube_sum, reflected_cube_sum]
    rfl
  · refine (Finset.sum_congr rfl fun point _ =>
      ram_fourMemberValue config oracle bitsOf hooks reads data p r₃ τ γ draws
        (fun f => f point) rfl rfl).trans ?_
    exact ram_cube_sum config hooks (bitsOf data) data p r₃ τ γ.1 draws active
  · refine (Finset.sum_congr rfl fun point _ =>
      output_fourMemberValue config oracle bitsOf hooks reads data p r₃ τ γ draws
        (fun f => f point) rfl rfl).trans ?_
    exact outputs_cube_sum config hooks (bitsOf data) data p r₃ τ γ.1 draws

end Claims

end BinaryJoltQed.Piop.Memory.Read
