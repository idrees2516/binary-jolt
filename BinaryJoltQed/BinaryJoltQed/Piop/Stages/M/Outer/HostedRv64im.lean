import BinaryJoltQed.Piop.Stages.M.Outer.Blocks
import BinaryJoltQed.Piop.Stages.M.Outer.Hosted

/-!
# The hosted `spartan.outer` of RV64IM after its draws, and the old composite

`Rv64imContext.outerHostedStage` is `spartanOuterHostedStage` on the data after the RV64IM front:
the draws of the sparse prologue are `Rv64imContext.sparseSteps`, the auxiliary claims are the
front's, the payload is the second component of the committed data, and the lane witness is
routed from the configured public rows by the RV64IM lane route tensor, as in
`Rv64imContext.outerStage`.

The older `Rv64imContext.outerStage` runs the prologue inside the stage, as the steps
`Rv64imContext.outerSteps`, with the draw of `γ` as their last step. The new script runs the same
draws as three stages: `Rv64imContext.sparsePrologue`, `Rv64imContext.auxDraw`, then
`outerHostedStage`. The two agree draw by draw: each step of `outerSteps` has the claim before
its draw, the error and the output type of the corresponding draw of `sparseSteps`, and the last
step those of `γ` (`outerSteps_agree`). So the old stage's input claims are the claims before the
sparse prologue, the auxiliary claims, the vanishing residual and the carried claims
(`outerStage_pre_iff`), and its prologue error is the error of the sparse prologue plus that of
`γ` (`outerSteps_loss_sum`). The old stage's error, `hostedOuterStage_errBound`, adds this
prologue sum and charges the batch over `prologueGroup`; the error of `outerHostedStage`,
`spartanOuterHostedStage_errBound`, charges only `τ` and the batch over `hostedOuterGroup`.

## Main definitions

* `Rv64imContext.outerHostedStage`: the hosted `spartan.outer` of RV64IM after its draws.

## Main statements

* `Rv64imContext.outerHostedStage_cert`: it is certified; its error is
  `spartanOuterHostedStage_errBound`, with no term for the draws before it.
* `Rv64imContext.outerSteps_agree`: the old steps are the new draws, then `γ`.
* `Rv64imContext.outerStage_pre_iff`, `Rv64imContext.outerSteps_loss_sum`: the old stage's input
  claims and prologue error are those of the sparse prologue and `γ`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (Block)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- **Every step's claim before its draw** is the claim of each step of the list. -/
theorem sparseBefore_iff {O : OracleBundle} {X : Type} :
    ∀ (steps : List (SparseDraw O X)) (x : X) (d : O.Data),
      SparseBefore steps x d ↔ ∀ t ∈ steps, t.Before x d
  | [], _, _ => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => trivial⟩
  | _ :: ts, x, d => (and_congr Iff.rfl (sparseBefore_iff ts x d)).trans
    (List.forall_mem_cons (p := fun t : SparseDraw O X => t.Before x d)).symm

namespace Rv64imContext

variable (ctx : Rv64imContext) (inputOf : Block → ctx.front.Split → DecoderInput)

/-- What a step of the prologue says to the rest of the protocol: its claim before the draw, its
error and the type of its hosted group's output claims. -/
abbrev DrawProfile : Type 1 :=
  (ctx.FrontOutput → ctx.front.extended.Data → Prop) × ℝ≥0∞ × Type

/-- **The steps of one block are its sparse draws**, read through their claims before the draws,
errors and output types. -/
theorem blockSteps_agree (block : Block) :
    (ctx.blockSteps inputOf block).map (fun s => ((s.Before, s.loss, s.Out) : ctx.DrawProfile)) =
      (ctx.blockSparseDraws inputOf block).map
        (fun t => ((t.Before, t.loss, t.Out) : ctx.DrawProfile)) := by
  unfold blockSteps blockSparseDraws blockDecoderSteps blockDecoderDraws
  simp only [List.map_append]
  congr 1
  · congr 1
    · split <;> rfl
    · split <;> rfl
  · split <;> rfl

/-- **The old steps of the prologue are the sparse draws, then `γ`**, read through their claims
before the draws, errors and output types. -/
theorem outerSteps_agree :
    (ctx.outerSteps inputOf).map (fun s => ((s.Before, s.loss, s.Out) : ctx.DrawProfile)) =
      (ctx.sparseSteps inputOf).map (fun t => ((t.Before, t.loss, t.Out) : ctx.DrawProfile)) ++
        [((fun x d => AuxClaimsHold ctx.front.levels (ctx.frontAuxClaims x) d.2,
          if ctx.front.levels.nonterminalCount = 0 then 0 else (Fintype.card F128 : ℝ≥0∞)⁻¹,
          AuxOpeningClaim ctx.front.levels) : ctx.DrawProfile)] := by
  simp only [outerSteps, sparseSteps, List.map_append, List.map_flatMap, blockSteps_agree]
  rfl

/-- **The old steps' claims before their draws** are those of the sparse draws and the auxiliary
claims. -/
theorem outerSteps_before_iff (x : ctx.FrontOutput) (d : ctx.front.extended.Data) :
    (∀ s ∈ ctx.outerSteps inputOf, s.Before x d) ↔
      SparseBefore (ctx.sparseSteps inputOf) x d ∧
        AuxClaimsHold ctx.front.levels (ctx.frontAuxClaims x) d.2 := by
  have h := congrArg (List.map fun f : ctx.DrawProfile => f.1 x d) (ctx.outerSteps_agree inputOf)
  simp only [List.map_map, List.map_append, List.map_cons, List.map_nil, Function.comp_def] at h
  have lhs : (∀ s ∈ ctx.outerSteps inputOf, s.Before x d) ↔
      ∀ p ∈ (ctx.outerSteps inputOf).map fun s => s.Before x d, p :=
    (List.forall_mem_map (P := id)).symm
  rw [sparseBefore_iff, lhs, h]
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]

variable {admitted : Admitted} (bitsOf : ctx.front.extended.Data → BitTable admitted)
  (bytecode : Memory.Bytecode.NativeConfiguration admitted) (routes : Protocol.Routes.Context)

/-- **The hosted `spartan.outer` of RV64IM after its draws**, on the data after the front: the
draws of `sparseSteps`, the front's auxiliary claims over the committed payload, and the lane
witness routed from the configured public rows by the RV64IM lane route tensor
(`crates/binary-jolt-verifier/src/preprocessing.rs::route_tensors`, lines 371-378). -/
abbrev outerHostedStage :=
  spartanOuterHostedStage (ctx.sparseSteps inputOf) ctx.front.levels ctx.frontAuxClaims Prod.snd
    bitsOf bytecode.pub (rv64imRouteTensors routes)

/-- **The hosted `spartan.outer` of RV64IM after its draws is certified**
(`spartanOuterHostedStage_cert`). It starts after the sparse prologue and the draw of `γ`, so its
error, `spartanOuterHostedStage_errBound`, is `(6 + t) / |F|` for `τ` plus the batch's error over
`hostedOuterGroup`, with no prologue term; those draws are charged by `sparsePrologue` and
`auxDraw`. -/
theorem outerHostedStage_cert : (ctx.outerHostedStage inputOf bitsOf bytecode routes).Cert :=
  spartanOuterHostedStage_cert _ _ _ _ _ _ _

variable (Rest : ctx.FrontOutput → ctx.front.extended.Data → Prop)

/-- **The input claims of the old composite are those of the new script**: at the start of its
prologue, `outerStage` asks for the claims before the sparse prologue, the front's auxiliary
claims (before `γ`), the vanishing lane residual (before `τ`) and the carried claims `Rest`. -/
theorem outerStage_pre_iff (x : ctx.FrontOutput) (d : ctx.front.extended.Data) :
    (ctx.outerStage inputOf bitsOf bytecode routes Rest).Pre (prologueStart _ x) d ↔
      ((ctx.sparsePrologue inputOf).Pre x d ∧
        AuxClaimsHold ctx.front.levels (ctx.frontAuxClaims x) d.2) ∧
        OuterResidualVanishes (bitsOf d) bytecode.pub (rv64imRouteTensors routes) ∧ Rest x d := by
  refine (hostedOuterStage_pre _ _ _ _ Rest x d).trans (and_congr ?_ Iff.rfl)
  refine ⟨fun h => (ctx.outerSteps_before_iff inputOf x d).mp fun s hs => ?_,
    fun h i => (ctx.outerSteps_before_iff inputOf x d).mpr h _ (List.get_mem _ i)⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  exact h i

/-- **The prologue error of the old composite is the error of the sparse prologue plus that of
`γ`**: the sum of the steps' errors in `hostedOuterStage_errBound` at the steps `outerSteps` is
the error of `sparsePrologue` plus that of `auxDraw`, the draw of `γ`, which is `1 / |F|` with two
levels or more. -/
theorem outerSteps_loss_sum
    (Carry : WithValue ctx.FrontOutput (SparseDraws (ctx.sparseSteps inputOf)) →
      ctx.front.extended.Data → Prop) :
    ∑ i, ((ctx.outerSteps inputOf).get i).loss =
      (ctx.sparsePrologue inputOf).errBound + (ctx.auxDraw inputOf Carry).errBound := by
  have h := congrArg (List.map fun f : ctx.DrawProfile => f.2.1) (ctx.outerSteps_agree inputOf)
  simp only [List.map_map, List.map_append, List.map_cons, List.map_nil, Function.comp_def] at h
  refine (Fin.sum_univ_fun_getElem (ctx.outerSteps inputOf) fun s => s.loss).trans ?_
  rw [h, List.sum_append, List.sum_singleton, sparsePrologueStage_errBound, auxDrawStage_errBound]

end Rv64imContext

end BinaryJoltQed.Piop.Stages
