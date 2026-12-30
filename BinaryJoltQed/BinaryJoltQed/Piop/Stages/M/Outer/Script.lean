import BinaryJoltQed.Piop.Stages.M.Outer.HostedRv64im
import BinaryJoltQed.Piop.Stages.ScopeBlock

/-!
# `spartan.outer` of RV64IM as one block

On RV64IM with a reserved M table the verifier runs `spartan.outer` in three parts
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:397-405` for the sparse
prologue, `stream.rs:415-421` for `γ`, `stream.rs:432` for the batch). This file writes them as
one block, one `run` line per stage in transcript order, and certifies it:

```
protocol
  input x
  run sparse ← fun _ => (ctx.sparsePrologue inputOf).script x
  run drawn ← fun _ => (ctx.outerAuxDraw inputOf).script sparse
  run u, oracles o ← fun _ => (ctx.outerHostedStage inputOf bitsOf bytecode routes).script
    (hostedOuterInputOf _ _ drawn)
  output { hosted := u, prologue := sparse }, oracles o
```

1. `sparse`: the verifier draws the challenges of the sparse prologue, for each reserved M block
   in opcode order the comparison draws, the decoder coefficients and the sign-extension draws;
   it checks nothing and outputs the front's claims `x` with the draws `c`.
2. `drawn`: the verifier draws the auxiliary coefficients `γ`, one per nonterminal level; it
   checks nothing and outputs the claims with `γ`.
3. `u`: the verifier draws the native point `τ` and runs the batch of the native member with the
   hosted members at the draws `c` and `γ`, which ends in the native claims, the sparse endpoint
   values and the auxiliary partials at the batch point.
4. The `output` line keeps the claims `x` and the draws `c` beside `u`: the zero claims of the
   sign extensions at `c` are output claims of the block that no member of the batch reads.

## Main definitions

* `OuterBlockOutput`: the output of the block, the hosted stage's output beside the prologue's.
* `Rv64imContext.outerAuxDraw`: the draw of `γ` with the prologue's claims passing beside it.
* `Rv64imContext.spartanOuterBlock`: the block.
* `Rv64imContext.spartanOuterBlockStage`: the block as a stage, with its input and output claims.

## Main statements

* `Rv64imContext.spartanOuterBlock_eq_bind`: the block is the three stage scripts bound in order.
* `Rv64imContext.spartanOuterBlockStage_cert`: the block is certified, one line at a time.
* `Rv64imContext.spartanOuterBlockStage_errBound`: its error is the sum of the parts' errors.

## Implementation notes

The input claim of the block has three parts, and each is an obligation on the block's input `x`
and the data, not a consequence of anything the block runs.

1. `SparseBefore`: every sparse draw's claim before its draw. For each reserved M block these are
   that every slot passes the comparison (`ComparisonBlock.Passes`), that the decoder pieces
   `inputOf block x.2` hold on the block's records (`DecoderInput.Holds`), and that every
   destination word is sign-extended (`SignExtBlock.Extended`). The integer front does not give
   all of this. Its output language (`IntegerStage.outputLanguage`) is the carried predicate and
   the normalized logical claims on the record bits and the payload: it says nothing about
   comparison validity or sign extension, and it gives the decoder pieces only for the input
   builder `decoderInput` that reads them from the front's split (`decoderInput_holds`,
   `decoderStep_before`). The block accepts any `inputOf`, for which the front gives nothing.
2. `AuxClaimsHold` of `frontAuxClaims x`: the front's auxiliary claims on the committed payload.
   The front's output language gives these (`auxClaimsHold_of_output`).
3. `OuterResidualVanishes`: the vanishing of the lane residual `A B′ + C″` at every row and cycle,
   the relation that the outer zero-check reduces. Rust's native member starts from a constant
   input claim and reads no earlier opening
   (`crates/binary-jolt-verifier/src/verifier/outer.rs:243-247`,
   `crates/binary-jolt-verifier/src/claims/spartan_outer.rs:12-15`). It is a fact of the
   committed trace alone, not an output of the front. The block carries it beside the first two
   lines, as a frame, to the draw of `τ`, whose input claim it is.

Between the lines the claims chain as follows. The prologue outputs every draw's claim at its
challenge (`SparseAfter`); these pass beside the draw of `γ` (`outerAuxDraw`), and split into the
hosted members' input claims (`SparseHosted`), which the hosted stage reads, and the zero claims
of the sign extensions (`SparseUnhosted`), which no member reads and which pass beside the hosted
stage to the `output` line. The draws pass their input claims on unchanged (`sparseFrom_keeps`,
`auxDrawStage_keeps`), so the claims that the `output` line keeps are those that the prologue drew.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (Block)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ## What the draws pass on -/

section Keeps

variable {O : OracleBundle} {X K : Type}

/-- **The sparse draws pass on their input claims**: on every transcript, the output's claims are
the input claims, so a part `k s` of the input is the part `k` of the output's claims. -/
theorem sparseFrom_keeps : ∀ (steps : List (SparseDraw O X)) {S : Type} (f : S → X)
    (Carry : S → O.Data → Prop) (k : S → K),
    (sparseFrom steps f Carry).Keeps k fun y => k y.claims
  | [], _, _, _, _ => Stage.Keeps.mapOut (fun _ _ _ => rfl) _ _
  | t :: ts, S, f, Carry, k => by
    have rest := sparseFrom_keeps ts (fun y : WithValue S t.Draws => f y.claims)
      (fun y d => t.After (f y.claims) y.value d ∧ Carry y.claims d) fun y => k y.claims
    exact Stage.Keeps.mapOut (k := fun y : WithValue S (SparseDraws (t :: ts)) => k y.claims)
      (Stage.Keeps.seq (f₂ := fun y : WithValue S t.Draws => k y.claims)
        (g := fun z : WithValue (WithValue S t.Draws) (SparseDraws ts) => k z.claims.claims)
        (drawStage_keeps k) rest fun _ => rfl) _ _

/-- **The sparse prologue passes on the front's claims.** -/
theorem sparsePrologueStage_keeps (steps : List (SparseDraw O X)) (k : X → K) :
    (sparsePrologueStage steps).Keeps k fun y => k y.claims :=
  Stage.Keeps.mapOut (k := fun y : WithValue X (SparseDraws steps) => k y.claims)
    (sparseFrom_keeps steps id _ k) _ _

/-- **The draw of `γ` passes on its input claims**, with one level, where it draws nothing, as with
two levels or more. -/
theorem auxDrawStage_keeps {logBits : ℕ} (levels : ExponentSchedule logBits) {S : Type}
    (cl : S → AuxClaims levels) (payloadOf : O.Data → levels.Payload)
    (Carry : S → O.Data → Prop) (k : S → K) :
    (auxDrawStage levels cl payloadOf Carry).Keeps k fun y => k y.claims := by
  unfold auxDrawStage
  split
  · exact fun _ _ _ => rfl
  · exact drawStage_keeps k

/-- **The last `run` line and an `output` line that rewrites its output by `g`**, when the stage
evaluates to `(c, y, d)`: the checks `c`, the output `g y` and the data `d`. -/
theorem eval_outputLine_of {In Out B : Type} {s : Stage O In Out} {x : In} {d : O.Data}
    {tr₁ : OracleTranscript s.spec} {c} {y : Out} (g : Out → B)
    (h : (s.script x).eval d tr₁ = (c, y, d)) :
    ((s.script x).bind fun u => outputLine (g u)).eval d
        (Generic.Transcript.append _ (fun _ => _) tr₁ ⟨⟩) = (c, g y, d) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [h]
  exact Prod.ext (List.append_nil c) rfl

end Keeps

/-! ## The block -/

variable {O : OracleBundle} {X : Type} (steps : List (SparseDraw O X)) {logBits : ℕ}
  (levels : ExponentSchedule logBits) (admitted : Admitted) in
/-- **The output of `spartan.outer` with its prologue**: the output of the hosted stage beside the
front's claims and the sparse draws, at which the zero claims of the sign extensions are output
claims. -/
structure OuterBlockOutput where
  /-- The native claims, the sparse endpoint values and the auxiliary point and partials at the
  batch point. -/
  hosted : HostedOuterOutput steps levels admitted
  /-- The front's claims and the draws of the sparse prologue. -/
  prologue : WithValue X (SparseDraws steps)

namespace Rv64imContext

variable (ctx : Rv64imContext) (inputOf : Block → ctx.front.Split → DecoderInput)
  {admitted : Admitted} (bitsOf : ctx.front.extended.Data → BitTable admitted)
  (bytecode : Memory.Bytecode.NativeConfiguration admitted) (routes : Protocol.Routes.Context)

/-- **The draw of `γ` in `spartan.outer` of RV64IM**: `auxDraw` with the claims after the sparse
prologue, every draw's claim at its challenge (`SparseAfter`), passing beside it.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:414-425` -/
abbrev outerAuxDraw :=
  ctx.auxDraw inputOf fun y d => SparseAfter (ctx.sparseSteps inputOf) y.claims y.value d

/-- **The output of `spartan.outer` of RV64IM.** -/
abbrev OuterOutput : Type :=
  OuterBlockOutput (ctx.sparseSteps inputOf) ctx.front.levels admitted

/-- **The messages and challenges of `spartan.outer` of RV64IM**: those of the sparse prologue,
of the draw of `γ` and of the hosted stage, then the `output` line. -/
abbrev spartanOuterBlockSpec : OracleProtocolSpec :=
  (ctx.sparsePrologue inputOf).spec.append fun _ =>
    (ctx.outerAuxDraw inputOf).spec.append fun _ =>
      (ctx.outerHostedStage inputOf bitsOf bytecode routes).specThenOutput

/-- **`spartan.outer` of RV64IM as a block**: the sparse prologue on the front's claims, the draw
of `γ` on its output, the hosted stage on the input `hostedOuterInputOf` built from the claims,
the sparse draws and `γ`, and an `output` line that keeps the prologue's output beside the hosted
stage's. `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:397-432` -/
def spartanOuterBlock :
    Choreo.OracleScript ctx.FrontOutput ctx.front.extended (ctx.OuterOutput inputOf (admitted :=
      admitted)) ctx.front.extended (ctx.spartanOuterBlockSpec inputOf bitsOf bytecode routes)
      Unit Unit :=
  protocol
    input x
    run sparse ← fun _ => (ctx.sparsePrologue inputOf).script x
    run drawn ← fun _ => (ctx.outerAuxDraw inputOf).script sparse
    run u, oracles o ← fun _ => (ctx.outerHostedStage inputOf bitsOf bytecode routes).script
      (hostedOuterInputOf _ _ drawn)
    output { hosted := u, prologue := sparse }, oracles o

/-- **The block is its three `run` lines and the `output` line**, by definition. -/
theorem spartanOuterBlock_eq_bind (x : ctx.FrontOutput) :
    ctx.spartanOuterBlock inputOf bitsOf bytecode routes x =
      ((ctx.sparsePrologue inputOf).script x).bind fun sparse =>
      ((ctx.outerAuxDraw inputOf).script sparse).bind fun drawn =>
      ((ctx.outerHostedStage inputOf bitsOf bytecode routes).script
        (hostedOuterInputOf _ _ drawn)).bind fun u =>
      outputLine ({ hosted := u, prologue := sparse } : ctx.OuterOutput inputOf) :=
  rfl

/-- **`spartan.outer` of RV64IM as a stage.** The verifier draws the sparse challenges `c`, the
auxiliary coefficients `γ` and the native point `τ`, and runs the batch of the native zero-check
with the hosted members (`eval_spartanOuterHosted` states the checks of the batch).

*Input claims*, on the block's input `x`: every sparse draw's claim before its draw
(`SparseBefore`: the comparisons pass, the decoder pieces `inputOf block x.2` are true, the
destination words are sign-extended), the front's auxiliary claims on the committed payload, and
the vanishing of the lane residual `A B′ + C″` at every row and cycle, the relation that the native
zero-check reduces (`crates/binary-jolt-verifier/src/verifier/outer.rs:243-247`). `SparseBefore`
is an obligation on the input, not a claim of the integer front's output: the front's output
language gives neither comparison validity nor sign extension, and gives the decoder pieces only
at `inputOf = ctx.decoderInput` (`decoderInput_holds`). The front's output language does give the
auxiliary claims (`auxClaimsHold_of_output`).

*Output claims*: those of the hosted stage (`HostedOuterPost`: the native values are `A`, `B′`,
`C″` at `(ρ₁, r₁)`, the sparse endpoint values and the auxiliary partials are the honest ones at
their points), and the zero claims of the sign extensions at the drawn challenges
(`SparseUnhosted`), which no member reads.

*Error*: the prologue's, then the draw of `γ`'s, then the hosted stage's, each charged at its own
challenges. `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:397-432` -/
def spartanOuterBlockStage :
    Stage ctx.front.extended ctx.FrontOutput (ctx.OuterOutput inputOf (admitted := admitted)) where
  spec := ctx.spartanOuterBlockSpec inputOf bitsOf bytecode routes
  script := ctx.spartanOuterBlock inputOf bitsOf bytecode routes
  Pre x d := SparseBefore (ctx.sparseSteps inputOf) x d ∧
    AuxClaimsHold ctx.front.levels (ctx.frontAuxClaims x) d.2 ∧
    OuterResidualVanishes (bitsOf d) bytecode.pub (rv64imRouteTensors routes)
  Post y d := HostedOuterPost (ctx.sparseSteps inputOf) ctx.front.levels Prod.snd bitsOf
      bytecode.pub (rv64imRouteTensors routes) y.hosted d ∧
    SparseUnhosted (ctx.sparseSteps inputOf) y.prologue.claims y.prologue.value d
  err := (ctx.sparsePrologue inputOf).errThen <| (ctx.outerAuxDraw inputOf).errThen
    (ctx.outerHostedStage inputOf bitsOf bytecode routes).errThenOutput
  errBound := (ctx.sparsePrologue inputOf).errBound + ((ctx.outerAuxDraw inputOf).errBound +
    (ctx.outerHostedStage inputOf bitsOf bytecode routes).errBound)

/-- **`spartan.outer` of RV64IM is certified**, one line at a time. Every run keeps the data. From
true input claims the prologue ends in the claims after its draws; these with the auxiliary claims
are the input claims of the draw of `γ`, which ends in the true combined claim; with the vanishing
residual these are the hosted stage's input claims, and the sign-extension claims pass to the
`output` line. From false input claims a false part stays false, through the line that reads it,
except at a bad challenge of that line: the auxiliary claims and the residual pass beside the
prologue, the residual beside the draw of `γ`, the sign-extension claims beside the hosted
stage. -/
theorem spartanOuterBlockStage_cert :
    (ctx.spartanOuterBlockStage inputOf bitsOf bytecode routes).Cert := by
  have sparse := sparsePrologueStage_cert (ctx.sparseSteps inputOf)
  have aux : (ctx.outerAuxDraw inputOf).Cert := auxDrawStage_cert _ _ _ _
  have hosted := ctx.outerHostedStage_cert inputOf bitsOf bytecode routes
  have keepsX := sparsePrologueStage_keeps (ctx.sparseSteps inputOf) id
  have keepsC : (ctx.outerAuxDraw inputOf).Keeps id fun y => y.claims :=
    auxDrawStage_keeps _ _ _ _ id
  refine Stage.Cert.of_inputs (fun x d tr => ?_) (fun x d pre => ?_) (fun x d => ?_)
    fun path => sparse.sum_errThen_le (aux.sum_errThen_le hosted.sum_errThenOutput_le) path
  · exact sparse.keeps_bind (fun _ => aux.keeps_bind fun _ => hosted.keeps_bind fun _ _ => rfl) tr
  · obtain ⟨before, auxHold, residual⟩ := pre
    refine sparse.bindCompleteKeeps keepsX before fun y after same => ?_
    obtain ⟨x, c⟩ := y
    obtain rfl : x = _ := same
    refine aux.bindCompleteKeeps keepsC ((auxDrawStage_pre _ _ _ _ _ _).mpr ⟨auxHold, after⟩)
      fun z post same => ?_
    obtain ⟨y, γ⟩ := z
    obtain rfl : y = _ := same
    obtain ⟨combined, after⟩ := (auxDrawStage_post _ _ _ _ _ _).mp post
    obtain ⟨hostedPre, unhosted⟩ := (sparseAfter_iff _ _ _ _).mp after
    exact hosted.bindComplete ⟨residual, hostedPre, combined⟩ fun u out =>
      completeAt_output ⟨rfl, out, unhosted⟩
  · refine sparse.bindScopeKeeps keepsX (frame := AuxClaimsHold ctx.front.levels
      (ctx.frontAuxClaims x) d.2 ∧
        OuterResidualVanishes (bitsOf d) bytecode.pub (rv64imRouteTensors routes))
      id fun y same => ?_
    obtain ⟨x, c⟩ := y
    obtain rfl : x = _ := same
    refine aux.bindScopeKeeps keepsC
      (frame := OuterResidualVanishes (bitsOf d) bytecode.pub (rv64imRouteTensors routes))
      (fun ⟨pre, residual⟩ =>
        let ⟨auxHold, after⟩ := (auxDrawStage_pre _ _ _ _ _ _).mp pre
        ⟨after, auxHold, residual⟩) fun z same => ?_
    obtain ⟨y, γ⟩ := z
    obtain rfl : y = _ := same
    refine hosted.bindScope (frame := SparseUnhosted (ctx.sparseSteps inputOf) x c d)
      (fun ⟨⟨residual, hostedPre, combined⟩, unhosted⟩ =>
        ⟨(auxDrawStage_post _ _ _ _ _ _).mpr
          ⟨combined, (sparseAfter_iff _ _ _ _).mpr ⟨hostedPre, unhosted⟩⟩, residual⟩)
      fun u => soundAt_output id

/-- **The error of `spartan.outer` of RV64IM** is the sum of its parts' errors: the sparse
draws' (`(m + 7) / |F|` per comparison, `1 / |F|` per decoder, `(m + 6) / |F|` per sign
extension, `sparsePrologueStage_errBound`), the draw of `γ`'s (`1 / |F|` with two levels or more,
`auxDrawStage_errBound`), and the hosted stage's (`(6 + t) / |F|` for `τ` plus the batch's,
`spartanOuterHostedStage_errBound`). -/
theorem spartanOuterBlockStage_errBound :
    (ctx.spartanOuterBlockStage inputOf bitsOf bytecode routes).errBound =
      ((ctx.sparseSteps inputOf).map (·.loss)).sum +
        ((if ctx.front.levels.nonterminalCount = 0 then 0 else (Fintype.card F128 : ℝ≥0∞)⁻¹) +
          (ctx.outerHostedStage inputOf bitsOf bytecode routes).errBound) := by
  change (ctx.sparsePrologue inputOf).errBound + ((ctx.outerAuxDraw inputOf).errBound + _) = _
  rw [sparsePrologueStage_errBound, auxDrawStage_errBound]

end Rv64imContext

end BinaryJoltQed.Piop.Stages
