import BinaryJoltQed.Piop.Stages.BatchSide
import BinaryJoltQed.Piop.Stages.Seq

/-!
# The points that draws, batches and sequences pass on

A stage *passes on* a part of its input claims when, on every transcript, the verifier's output
claims carry that part unchanged (`Stage.Keeps`). The stages of Binary Jolt draw new points and
output them beside the points they were given: `memory.read` draws `(a_ram, r₄)` and outputs it
with the bit point `p` and the cycle point `r₃` of its input. This file proves `Stage.Keeps` for
the three building blocks of such stages, so that a stage built from them gets it from the
definition of its output claims.

## Main statements

* `drawStage_keeps`: the one-draw stage passes on its whole input.
* `Batch.stage_keeps`: a batch passes on what every output built by `makeOutput` reads of the
  input claims.
* `Batch.stageWithSide_keeps`: so does a batch with a side family.
* `Stage.Keeps.seq`: two stages in sequence pass on a part when the first passes it to the input
  of the second and the second passes it to its output.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::Evidence::draw` (lines 49-52), the draw.
* `crates/binary-jolt-verifier/src/stages/engine.rs::Batch` (lines 506-564), the batch, whose
  output claims are built from the input claims and the batch point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} {In Mid Mid' Out K : Type}

/-- **The one-draw stage passes on its whole input**: it outputs the input claims `x` beside the
drawn challenge, so any part `f x` of them is the part `f` of the output's claims. -/
theorem drawStage_keeps {C : Type} [SampleableType C] {Pre : In → O.Data → Prop}
    {Post : WithValue In C → O.Data → Prop} {ε : ℝ≥0∞} (f : In → K) :
    (drawStage C Pre Post ε).Keeps f fun w => f w.claims := by
  rintro x d ⟨c, ⟨⟩⟩
  rfl

/-- **A batch passes on what its output reads of the input**: if every output claim that
`makeOutput` builds from the input claims `x`, at any points, coefficients, sent values and
residual, has the part `g` equal to `f x`, then on every transcript the verifier's output does.
The batch's output claims are built only by `makeOutput` (`Batch.eval_stage`). -/
theorem Batch.stage_keeps (B : Batch O In Out) {f : In → K} {g : Out → K}
    (h : ∀ x pts β sent res, g (B.makeOutput x pts β sent res) = f x) : B.stage.Keeps f g := by
  rintro x d ⟨β, rest⟩
  rw [← Generic.Transcript.append_split _ (fun _ => _) rest]
  generalize Generic.Transcript.split _ _ rest = sp
  obtain ⟨rounds, sent, ⟨⟩⟩ := sp
  exact (congrArg (fun e => g e.2.1) (B.eval_stage x d β rounds sent)).trans (h _ _ _ _ _)

/-- **A batch with a side family passes on what its output reads of the input**, as the batch
does (`Batch.stage_keeps`): the side family changes nothing the verifier does. -/
theorem Batch.stageWithSide_keeps (B : Batch O In Out) {ι : Type} (S : B.Side ι) {f : In → K}
    {g : Out → K} (h : ∀ x pts β sent res, g (B.makeOutput x pts β sent res) = f x) :
    (B.stageWithSide S).Keeps f g :=
  B.stage_keeps h

/-- **Two stages in sequence pass on a part of the input** when the first stage passes the part
`f` of its input to the part `g₁` of its output, the second stage passes the part `f₂` of its
input to the part `g` of its output, and the input `input y` built from an output `y` of the
first stage has `f₂ (input y) = g₁ y`. -/
theorem Stage.Keeps.seq {s₁ : Stage O In Mid} {s₂ : Stage O Mid' Out} {input : Mid → Mid'}
    {f : In → K} {g₁ : Mid → K} {f₂ : Mid' → K} {g : Out → K} (h₁ : s₁.Keeps f g₁)
    (h₂ : s₂.Keeps f₂ g) (link : ∀ y, f₂ (input y) = g₁ y) : (s₁.seq s₂ input).Keeps f g :=
  fun x d => evalOutput_bind (P := fun z => g z = f x) fun tr₁ =>
    evalOutput_bind (P := fun z => g z = f x) fun tr₂ _ =>
      (h₂ _ _ tr₂).trans ((link _).trans (h₁ x d tr₁))

end BinaryJoltQed.Piop.Stages
