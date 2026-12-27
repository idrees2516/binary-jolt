import BinaryJoltQed.Piop.Composition.Full.Interface.Host.ReductionPricing
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.PathBound

/-!
# The cycle reduction priced at a span map

The cycle reduction draws its member coefficients as one challenge that takes the native row
and one row per family group with a claim, $1 + f$ ledger rows in all, and Rust sends no prover
message between those draws
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`). `JointlyPricedBy`
states this pricing for one stage. Here it becomes span-exact pricing at the joint span map,
which gives the first challenge all the rows of `lead` and every later challenge one row
(`JointlyPricedBy.spanExactlyPricedBy`), and its span error is `jointError`
(`JointlyPricedBy.spanLedgerError_eq`). So the stage composes with the others through
`SpanExactlyPricedBy.append`.

## Main definitions

* `jointSpan`: `k` rows for the first challenge, one row for each later priced draw.

## Main results

* `JointlyPricedBy.spanExactlyPricedBy`, `JointlyPricedBy.spanLedgerError_eq`: a joint draw is
  span-exact pricing at the joint span, with the joint error.
* `reductionEvents_spanExactlyPricedBy`: the rows of the cycle reduction price the stage exactly
  at the joint span of $1 + f$ rows.
* `reduceCyclesRoundError_root_le_spanLedgerError`: the stage's error of the joint challenge is
  at most its span error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Ledger.Full (FullShape)
open Reduce.Cycles (TableView BatchShape MemberCoefficients reduceCyclesRoundError nativeShape
  familyShapes)
open scoped ENNReal

/-- **The joint span map**: the first challenge takes `k` rows, and every node of the rest takes
its unit span. -/
def jointSpan (k : ℕ) (A : Type) (q : OracleProtocolSpec) :
    SpanMap (OracleProtocolSpec.challenge A q) := fun
  | .inl _ => k
  | .inr ⟨_, m⟩ => unitSpan oracleRoles q m

section Joint

variable {lead rest : List Ledger.Full.Event} {A : Type} {q : OracleProtocolSpec}

/-- **A joint draw is span-exact pricing at the joint span.** The first challenge takes the rows
of `lead`, and the rows `rest` price the rest of the protocol exactly. -/
theorem JointlyPricedBy.spanExactlyPricedBy (h : JointlyPricedBy lead rest A q) :
    SpanExactlyPricedBy (lead ++ rest) (OracleProtocolSpec.challenge A q)
      (jointSpan (ledgerNodes lead).length A q) where
  priced := {
    valid := fun
      | .inl _ => by
        change _ ↔ drawWidth oracleRoles (OraclePos.challenge A) = 0
        rw [drawWidth_challenge, ite_eq_right h.priced]
        exact ⟨fun zero => absurd (List.eq_nil_of_length_eq_zero zero) h.nonempty,
          fun one => absurd one one_ne_zero⟩
      | .inr _ => Iff.rfl
    fits := fun
      | ⟨.inl _, _⟩, _ => by
        change 0 + (ledgerNodes lead).length ≤ _
        rw [ledgerNodes_append, List.length_append]
        omega
      | ⟨.inr ⟨_, m⟩, own⟩, priced => by
        have bound := h.rest.priced ⟨m, own⟩ priced
        change (ledgerNodes lead).length + spanOffset q (unitSpan oracleRoles q) m +
          unitSpan oracleRoles q m ≤ _
        rw [spanOffset_unitSpan, unitSpan_of_priced ⟨m, own⟩ priced, ledgerNodes_append,
          List.length_append]
        dsimp only at bound
        omega }
  exact := fun ⟨_, path⟩ => by
    change (ledgerNodes lead).length + spansOn q (unitSpan oracleRoles q) path = _
    rw [spansOn_unitSpan, h.rest.exact, ledgerNodes_append, List.length_append]

/-- **The joint challenge's span error is the sum of the errors of the `lead` rows.** -/
theorem spanLedgerError_jointSpan_root (priced : ¬ Subsingleton A) :
    spanLedgerError (lead ++ rest) (OracleProtocolSpec.challenge A q)
        (jointSpan (ledgerNodes lead).length A q) ⟨.inl ⟨⟩, rfl⟩ =
      ((ledgerNodes lead).map (·.charge.error)).sum := by
  unfold spanLedgerError spanPrice
  split_ifs with single
  · exact absurd single priced
  · change spanCost _ 0 (ledgerNodes lead).length = _
    rw [spanCost, ite_eq_left (by rw [ledgerNodes_append, List.length_append]; omega),
      List.drop_zero, ledgerNodes_append, List.take_left' rfl]

/-- **At the joint span the span error is `jointError`.** The joint challenge takes the errors of
all the `lead` rows, and each later challenge the error of its row of `rest`. -/
theorem JointlyPricedBy.spanLedgerError_eq (h : JointlyPricedBy lead rest A q) :
    spanLedgerError (lead ++ rest) (OracleProtocolSpec.challenge A q)
      (jointSpan (ledgerNodes lead).length A q) = jointError lead rest A q := by
  funext n
  rcases n with ⟨_ | ⟨b, m⟩, own⟩
  · exact spanLedgerError_jointSpan_root h.priced
  · have fits : ¬ Subsingleton ((challengeSpec oracleRoles q).Range ⟨m, own⟩) →
        (ledgerNodes lead).length + spanOffset q (unitSpan oracleRoles q) m +
          unitSpan oracleRoles q m ≤ (ledgerNodes (lead ++ rest)).length := fun priced => by
      have bound := h.rest.priced ⟨m, own⟩ priced
      rw [spanOffset_unitSpan, unitSpan_of_priced ⟨m, own⟩ priced, ledgerNodes_append,
        List.length_append]
      dsimp only at bound
      omega
    change spanPrice _ (OracleProtocolSpec.challenge A q) _ ⟨.inr ⟨b, m⟩, own⟩ =
      ledgerError rest q ⟨m, own⟩
    refine (spanPrice_child (ns := ledgerNodes (lead ++ rest)) (next := fun _ => q)
      (w := jointSpan (ledgerNodes lead).length A q) b ⟨m, own⟩ fits).trans ?_
    show spanPrice ((ledgerNodes (lead ++ rest)).drop (ledgerNodes lead).length) q
      (unitSpan oracleRoles q) ⟨m, own⟩ = _
    rw [ledgerNodes_append, List.drop_left]
    exact congrFun spanLedgerError_unitSpan ⟨m, own⟩

end Joint

section Reduction

variable {admitted : Verifier.Admitted} {O : OracleBundle} (view : TableView admitted O)
  (shape : BatchShape admitted) (full : FullShape)

/-- **The rows of the cycle reduction price the stage exactly at the joint span.** The member
coefficients take $1 + f$ rows: the native row and one row per family group with a claim. Each
challenge of the host batch takes one row. So the next stage's draws start right after
`full.reductionEvents`. `logT` says that the ledger shape has the admitted trace length.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
theorem reductionEvents_spanExactlyPricedBy (logT : admitted.logT = full.base.logT) :
    SpanExactlyPricedBy full.reductionEvents
      (OracleProtocolSpec.challenge (MemberCoefficients shape)
        ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
          fun _ => OracleProtocolSpec.done))
      (jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _) := by
  rw [← length_ledgerNodes_reductionLeadEvents]
  exact (reductionEvents_jointlyPricedBy view shape full logT).spanExactlyPricedBy

/-- **The span error of the cycle reduction is the joint error** of its rows. -/
theorem reductionEvents_spanLedgerError (logT : admitted.logT = full.base.logT) :
    spanLedgerError full.reductionEvents
        (OracleProtocolSpec.challenge (MemberCoefficients shape)
          ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
            fun _ => OracleProtocolSpec.done))
        (jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _) =
      jointError (reductionLeadEvents full) (reductionHostEvents full) _ _ := by
  rw [← length_ledgerNodes_reductionLeadEvents]
  exact (reductionEvents_jointlyPricedBy view shape full logT).spanLedgerError_eq

/-- **The stage's error of the joint challenge is at most its span error.** The round error of
the member coefficients is $1/|\mathbb{F}|$ (`reduceCyclesRoundError`), the error of the native
row; the family rows only add to the sum. -/
theorem reduceCyclesRoundError_root_le_spanLedgerError :
    reduceCyclesRoundError view shape ⟨.inl ⟨⟩, rfl⟩ ≤
      spanLedgerError full.reductionEvents
        (OracleProtocolSpec.challenge (MemberCoefficients shape)
          ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
            fun _ => OracleProtocolSpec.done))
        (jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _) ⟨.inl ⟨⟩, rfl⟩ := by
  rw [← length_ledgerNodes_reductionLeadEvents]
  change _ ≤ spanLedgerError (reductionLeadEvents full ++ reductionHostEvents full) _ _ _
  rw [spanLedgerError_jointSpan_root (not_subsingleton_memberCoefficients shape)]
  exact reduceCyclesRoundError_root_le view shape full

end Reduction

end BinaryJoltQed.Piop.Composition.Full
