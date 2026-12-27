import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlagsDraw

/-!
# The group-flags check across Rust's two draws, with the stages between them

Rust draws the record point $r_{\rm link}$ in the router's link phase. It draws the prefix
coefficient much later, as the third entry of the Keccak link's parameter block. This file
composes the two soundness steps of `GroupFlagsDraw` into one certificate of price
$(m + 1)/|F|$.

## The stages between the draws

In Rust's order these are:
* the rest of the router's link phase: the other flag links and the class links, then the
  straddle draws (`stages/router/cycles/verify.rs::draw_links`, `:214-220`);
* the router's cycle batch (`stages/router/cycles/verify.rs::draw_links`, `:223`;
  `verifier.rs::verify_stages`, `:137-138`);
* `memory.read`, then `memory.image` when the geometry is static and the role has no input
  (`verifier/memory/stream.rs::verify`, `:45`, `:55-57`);
* the advice reduction when advice is bound, and the continuation requests (`:63-69`, `:70-71`);
* `memory.value`, then the bytecode host's challenges (`:87`, `:116-118`).

Then `draw_records` draws the Keccak link's block (`verifier/memory/stream.rs::verify`, `:130`).

## Why the stages keep the state

The state after the record point is `KeccakFlagsVanishAt records m r`. It names a fixed table
and the drawn point, and nothing that a later stage sends or draws. So every stage keeps it at
no cost (`Checked.keeps`). No stage between the draws fails to keep it.

## Main statements

* `Checked.keeps`: any script keeps a state that does not depend on its run.
* `groupFlagsDraws_checked`: the record point, the stages between, and the block, as one
  certificate.
* `pointPrice_add_blockPrice`: the two prices add up to $(m + 1)/|F|$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Router.Slots

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **Any script keeps a state that does not depend on its run.** The state `keep` mentions
no message, draw or output of `s`. If it is false, no run ends with it true. If it is true, the
certificate is free (`Checked.of_holds`). So the error can be anything, zero included. -/
theorem Checked.keeps (s : Choreo .oracle (.base O) M Unit Unit A p) (d : O.Data) (keep : Prop)
    (err : Errors p) : Checked s d keep (fun _ _ => keep) err := by
  by_cases h : keep
  · exact Checked.of_holds h
  · exact Checked.impossible fun _ held => h held

end BinaryJoltQed.Piop.Router.Slots

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM
open BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)

variable {O M N : OracleBundle} {A B : Type} {p q : OracleProtocolSpec}
  [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]

/-- **The group-flags check at Rust's two draws, with the stages between.**

How to read it. The verifier draws the record point `r`. It runs `stages r`, which returns
`a`. It then draws the block `values` and runs `k r a values`. The certificate is sound from
clear flags. The errors are `err` at the point, `errStages r` in the stages and `errBlock r`
at the block.

Why each premise is there:
* `split`: the error below the point is the stages' error followed by the block's.
* `pointPrice`: the point covers the roots of a nonzero extension, $m/|F|$.
* `blockPrice`: the block covers a zero prefix coefficient, $1/|F|$.
* `rest`: after the stages accept, the run from the block tests a zero group-flags sum with
  the prefix coefficient at entry `i`. In Rust `i` is `2`.

The stages need nothing. They keep the state of the point (`Checked.keeps`).

`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::draw_flag`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::draw_link` -/
theorem groupFlagsDraws_checked (records : List KeccakPortRecord) (m : ℕ) {n : ℕ} (i : Fin n)
    {stages : (Fin m → F128) → Choreo .oracle (.base O) M Unit Unit A p}
    {k : (Fin m → F128) → A → (Fin n → F128) → Choreo .oracle (.base M) N Unit Unit B q}
    {d : O.Data} {post : B → N.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin m → F128)
      (FreeM.append p fun _ => OracleProtocolSpec.challenge (Fin n → F128) q))}
    {errStages : (Fin m → F128) → Errors p}
    {errBlock : (Fin m → F128) → Errors (OracleProtocolSpec.challenge (Fin n → F128) q)}
    (split : ∀ r, errChild oracleRoles err r =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p
        (fun _ => OracleProtocolSpec.challenge (Fin n → F128) q) (errStages r)
        fun _ => errBlock r)
    (pointPrice : (m : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (blockPrice : ∀ r, (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ errBlock r ⟨.inl ⟨⟩, rfl⟩)
    (rest : ∀ r tr, (∀ chk ∈ ((stages r).eval d tr).1, chk.holds = true) → ∀ values,
      Checked (k r ((stages r).eval d tr).2.1 values) ((stages r).eval d tr).2.2
        (keccakGroupFlagsSum records m (values i) r = 0) post
        (errChild oracleRoles (errBlock r) values)) :
    Checked (.challenge _ fun r => (stages r).bind fun a => .challenge _ (k r a)) d
      (KeccakFlagsClear records m) post err := by
  refine groupFlagsPoint_checked records m pointPrice fun r => ?_
  rw [split r]
  refine Checked.bind_of_accepts
    (Checked.keeps (stages r) d (KeccakFlagsVanishAt records m r) (errStages r))
    fun tr accepted => ?_
  exact groupFlagsBlock_checked records m r i (blockPrice r) (rest r tr accepted)

/-- **The two prices add up to the price of the pair**: $m/|F| + 1/|F| = (m + 1)/|F|$. -/
theorem pointPrice_add_blockPrice (m : ℕ) :
    (m : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) + (Fintype.card F128 : ℝ≥0∞)⁻¹ =
      groupFlagsPrice m := by
  unfold groupFlagsPrice
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, Nat.cast_add, Nat.cast_one, mul_add,
    mul_one]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
