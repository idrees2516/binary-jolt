import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.DeferredValues

/-!
# The sum that Rust's evaluation of the deferred families must give

At the end of the cycle reduction the family member's terminal is
$\sum_i \gamma_i \sum_y \hat\omega_i(r_6, y)\, C_y$ over the trace columns (`Cycles.familyTerm`).
Production splits it: the regular claims' part, then one part per deferred family, which
`evaluate_deferred_ports` computes from the family's coefficients and the opened columns. This
file states the sum that one part must equal, and proves that sum is the model's terminal over
the family's claims.

## What Rust does

* `evaluate_deferred_ports` walks the deferred families in order. It hands each family the next
  `claim_count` deferred coefficients, and adds up the families' results. An error rejects
  (`batch/deferred.rs::evaluate_deferred_ports`).
* `evaluate_with_scratch` rejects when the coefficients are not one per value. It reads the values
  only for that count
  (`batch/deferred.rs::DeferredPortFamily::evaluate_with_scratch`).
* The member's terminal adds this sum to the regular claims' part
  (`stages/reduce/cycles/family/terminal/evaluate.rs::TerminalPlan::evaluate`, `:63-64`).

## The difference left

`evaluate_with_scratch` computes the sum in one fused pass over record pieces, segments and
cached rows. `DeferredFamily.terminal` states the sum the pass must give, one read at a time. The
model does not describe the fused pass, so their agreement is not proved here. The pass's other
rejections (a rectangle past the committed rows, a read with a missing part) are not modeled.

## Main definitions

* `claimTerm`, `listTerm`: one claim's terminal read, and the coefficient sum over a list.
* `DeferredFamily.terminalSum`: the sum that Rust's evaluation of one family must give.
* `DeferredFamily.terminal`: that sum, or a rejection when the coefficient count is wrong.

## Main statements

* `familyTerm_eq_listTerm`: the member's terminal is `listTerm` over its claims in order.
* `DeferredFamily.terminal_eq`: `terminal` is the model's terminal over the family's claims, or a
  rejection at the same coefficient count.
* `listTerm_registeredGroup`: one group's part is its claims' part plus its families' parts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open BinaryJoltQed.Protocol (EvalContext)

variable {logT : ℕ} {O : OracleBundle} {view : Cycles.SizedTable logT O}

/-- **One claim's terminal read**: $\sum_y \hat\omega(r_6, y)\, C_y$ over the trace columns, with
the weight's multilinear extension in the cycle variables at $r_6$. -/
def claimTerm (claim : Cycles.TensorClaim view) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) : F128 :=
  ∑ y : Fin view.traceColumns,
    EvalContext.mleAt r (fun j => claim.weight j (view.traceColumn y)) * C y

/-- **The coefficient sum over a list of claims**: $\sum_i \gamma_i$ times claim $i$'s terminal
read. Entries past the shorter list are dropped. -/
def listTerm (claims : List (Cycles.TensorClaim view)) (γ : List F128)
    (r : Fin logT → F128) (C : Fin view.traceColumns → F128) : F128 :=
  (List.zipWith (fun claim coefficient => coefficient * claimTerm claim r C) claims γ).sum

/-- **The member's terminal is the coefficient sum over its claims in order.** -/
theorem familyTerm_eq_listTerm {count : ℕ} (claims : Fin count → Cycles.TensorClaim view)
    (γ : Fin count → F128) (r : Fin logT → F128) (C : Fin view.traceColumns → F128) :
    Cycles.familyTerm view claims γ r C = listTerm (List.ofFn claims) (List.ofFn γ) r C := by
  have zipped : List.zipWith (fun claim coefficient => coefficient * claimTerm claim r C)
      (List.ofFn claims) (List.ofFn γ) = List.ofFn fun i => γ i * claimTerm (claims i) r C :=
    List.ext_getElem (by simp) fun index _ _ => by simp
  rw [listTerm, zipped, List.sum_ofFn]
  rfl

/-- **The coefficient sum splits over appended lists** whose first parts have equal lengths. -/
theorem listTerm_append {first second : List (Cycles.TensorClaim view)} {γ δ : List F128}
    (length_eq : first.length = γ.length) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) :
    listTerm (first ++ second) (γ ++ δ) r C = listTerm first γ r C + listTerm second δ r C := by
  rw [listTerm, List.zipWith_append length_eq, List.sum_append]
  rfl

namespace DeferredFamily

variable (family : DeferredFamily view)

/-- **The sum that Rust's evaluation of one deferred family must give**: $\sum_i \gamma_i$ times
the terminal read of the read behind value $i$.

How to read it. `γ` is the family's slice of the deferred coefficients. The values enter only
through their number. -/
def terminalSum (γ : List F128) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) : F128 :=
  (List.zipWith (fun index coefficient => coefficient * ∑ y : Fin view.traceColumns,
      EvalContext.mleAt r (fun j => family.weight index j (view.traceColumn y)) * C y)
    (List.range family.values.length) γ).sum

/-- **The result that Rust's evaluation of one deferred family must give**: `terminalSum`, or
`none` (a rejection) when the coefficients are not one per value. Rust's fused pass is not
modelled, so its agreement with this result is not proved here.

`batch/deferred.rs::evaluate_with_scratch` -/
def terminal (γ : List F128) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) : Option F128 :=
  if γ.length = family.values.length then some (family.terminalSum γ r C) else none

/-- **The sum is the model's terminal over the family's claims.** -/
theorem terminalSum_eq (γ : List F128) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) :
    family.terminalSum γ r C = listTerm family.claims γ r C := by
  refine congrArg List.sum (List.ext_getElem (by simp) fun index _ _ => ?_)
  simp [claims, claimTerm]

/-- **`terminal` is the model's terminal over the family's claims**, and it rejects exactly when
the coefficient count is not the number of values. This is `terminalSum_eq` under the count
test. -/
theorem terminal_eq (γ : List F128) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) :
    family.terminal γ r C =
      if γ.length = family.values.length then some (listTerm family.claims γ r C) else none := by
  rw [terminal, terminalSum_eq]

end DeferredFamily

/-- **The families' parts add up to the model's terminal over their claims.**

Why the premise is there. `lengths` says each family gets one coefficient per value. Otherwise
production rejects. -/
theorem listTerm_families (families : List (DeferredFamily view)) (γs : List (List F128))
    (lengths : List.Forall₂ (fun family γ => γ.length = family.values.length) families γs)
    (r : Fin logT → F128) (C : Fin view.traceColumns → F128) :
    listTerm (families.flatMap DeferredFamily.claims) γs.flatten r C =
      (List.zipWith (fun family γ => family.terminalSum γ r C) families γs).sum := by
  induction lengths with
  | nil => rfl
  | @cons family γ families γs length _ step =>
    rw [List.flatMap_cons, List.flatten_cons, listTerm_append (by simpa using length.symm),
      step, ← family.terminalSum_eq]
    rfl

/-- **One group's part is its claims' part plus its families' parts.**

How to read it. `γ` is the group's regular coefficients and `γs` the slices of its deferred
coefficients, as `bind` draws them. Production adds the claims' part in the regular terminal and
each family's part in `evaluate_deferred_ports`.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::bind` -/
theorem listTerm_registeredGroup (group : RegisteredGroup view) (γ : List F128)
    (γs : List (List F128)) (length_eq : group.claims.length = γ.length)
    (lengths : List.Forall₂ (fun family γ => γ.length = family.values.length) group.families γs)
    (r : Fin logT → F128) (C : Fin view.traceColumns → F128) :
    listTerm (group.toFamilyGroup.claims ++ group.toFamilyGroup.deferred) (γ ++ γs.flatten) r C =
      listTerm group.claims γ r C +
        (List.zipWith (fun family γ => family.terminalSum γ r C) group.families γs).sum := by
  rw [listTerm_append (first := group.toFamilyGroup.claims) length_eq]
  exact congrArg _ (listTerm_families group.families γs lengths r C)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
