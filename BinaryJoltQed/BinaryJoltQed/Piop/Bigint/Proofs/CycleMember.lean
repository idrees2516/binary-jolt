import BinaryJoltQed.Piop.Bigint.Defs.CycleMember
import BinaryJoltQed.Piop.Bigint.Proofs.GatherWeight

/-!
# The cycle member and the record member read the same registered weight

The cycle member of the join takes one pushed weight per class for each membership gather. The
record member of the class takes the same two pushed weights in its input claim. This file shows
that, on honest pushes, the record member's input is the registered weight of
`RecordReduction.registeredWeight`, pushed to the cycles and read at the common point
(`MemberClass.inputClaim_honest`). The draws are the same: the cycle side scales by $\gamma$, the
record side by $\mu$, and the record terminal reads $\mu \gamma \omega$.

So the term that the record member's terminal proves is the term that the cycle member
consumes. The pushed values are prover messages, and they cancel between the two members.

## Main statements

* `atBit_push`: a pushed weight at the word-bit point, record by record.
* `MemberClass.pushedAt_eq`: the honest pushed weight as a sum over live records.
* `MemberClass.membershipAt_eq_pushed`: the record side's registered part is the mix of the two
  honest pushed weights.
* `MemberClass.inputClaim_honest`: the record member's input claim on honest pushes.
* `traceProducts_adviceGather`, `traceProducts_immGather`: every product joins the cycles.
* `honestPushed_advice`, `honestPushed_imm`, `inputClaim_honestPushed`: Rust's slot layout of
  the pushed list feeds each class the weights that the cycle member sums.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)
open VirtualOperands (Weight Route RecordTable)
open Router.Slots.Virtual (Product RoutedGather)
open Router.Cycles.Join (atBit traceProducts)

/-- **A pushed weight at the word-bit point**: cycle $c$ gets the word-bit reads of the live
records that point at $c$. -/
theorem atBit_push (logT : ℕ) (bitPoint : Fin wordBits → F128) (T : RecordTable)
    (weight : Weight F128) (cycle : Fin (2 ^ logT)) :
    atBit logT bitPoint (T.push weight) cycle =
      ∑ record ∈ Finset.range T.live, if T.pointer record = cycle.val then
        Binary.RecordReduction.bitWeight weight bitPoint record else 0 := by
  simp only [atBit, RecordTable.push, Binary.RecordReduction.bitWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun record _ => ?_
  by_cases hit : T.pointer record = cycle.val
  · simp [hit]
  · simp [hit]

/-- **A record weight scaled by a coefficient** reads as the coefficient times its read. -/
theorem bitWeight_scale (coefficient : F128) (weight : Weight F128)
    (bitPoint : Fin wordBits → F128) (record : ℕ) :
    Binary.RecordReduction.bitWeight (fun i b => coefficient * weight i b) bitPoint record =
      coefficient * Binary.RecordReduction.bitWeight weight bitPoint record := by
  unfold Binary.RecordReduction.bitWeight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace MemberClass

variable {O : OracleBundle} (k : MemberClass O)

/-- **The honest pushed weight, record by record**: each live record's word-bit read, times the
equality weight of its cycle at the cycle point.

Why the premise: `hValid` says every live record points inside the trace. Rust enforces it: the
record shape requires the pointer digits to cover exactly the $\log T$ cycle coordinates.
`crates/binary-jolt-verifier/src/bitz/bridge/records.rs::RecordShape::new` -/
theorem pushedAt_eq {logT : ℕ} (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128)
    (weight : Weight F128) (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ logT) :
    k.pushedAt logT bitPoint cyclePoint weight =
      ∑ record ∈ Finset.range k.reduction.live, cubeWeight cyclePoint (k.pointer record) *
        Binary.RecordReduction.bitWeight weight bitPoint record := by
  simp only [pushedAt, multilinearAt, atBit_push, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun record hRecord => ?_
  have hLt := hValid record (Finset.mem_range.mp hRecord)
  rw [Finset.sum_eq_single ⟨k.pointer record, hLt⟩]
  · simp [table, ClassRecords.table]
  · intro cycle _ hCycle
    have hNe : k.pointer record ≠ cycle.val := fun h => hCycle (Fin.ext h.symm)
    simp [table, ClassRecords.table, hNe]
  · simp

/-- The class's `Advice` weight reads as $\gamma_A$ times the registered `Advice` weight. -/
theorem bitWeight_adviceWeight (bitPoint : Fin wordBits → F128) (record : ℕ) :
    Binary.RecordReduction.bitWeight k.adviceWeight bitPoint record = k.gather.advice *
      Binary.RecordReduction.bitWeight (k.reduction.adviceGatherWeight k.gather.tau) bitPoint
        record :=
  bitWeight_scale _ _ _ _

/-- The class's `Imm` weight reads as $\gamma_I$ times the registered `Imm` weight. -/
theorem bitWeight_immWeight (bitPoint : Fin wordBits → F128) (record : ℕ) :
    Binary.RecordReduction.bitWeight k.immWeight bitPoint record = k.gather.imm *
      Binary.RecordReduction.bitWeight (k.reduction.immGatherWeight k.gather.tau) bitPoint
        record :=
  bitWeight_scale _ _ _ _

/-- **The record side's registered part is the mix of the honest pushed weights**:
$\mu_A P_A + \mu_I P_I$, with $P_A$, $P_I$ the honest pushes of $\gamma_A \omega_A$ and
$\gamma_I \omega_I$, is the registered weight $\mu_A \gamma_A \omega_A + \mu_I \gamma_I \omega_I$
summed against the record cycles.

Why the premise: `hValid` is the trace bound of `pushedAt_eq`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem membershipAt_eq_pushed {logT : ℕ} (draws : ClassDraws k.reduction)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128)
    (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ logT) :
    draws.advice * k.pushedAt logT bitPoint cyclePoint k.adviceWeight +
        draws.imm * k.pushedAt logT bitPoint cyclePoint k.immWeight =
      k.membershipAt draws bitPoint cyclePoint := by
  rw [k.pushedAt_eq _ _ _ hValid, k.pushedAt_eq _ _ _ hValid, membershipAt, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun record _ => ?_
  rw [RecordReduction.bitWeight_registeredWeight, bitWeight_adviceWeight, bitWeight_immWeight]
  ring

/-- **The record member's input claim on honest pushes**: $\mu_A P_A + \mu_I P_I + \beta\,
\mathrm{count}$ is the registered part of the record sum plus $\beta\, \mathrm{count}$.

How to read it: the pushed weights are the ones the cycle member sums for this class. So the
input of the record member reads the registered weight at the draws of `k.gather`.

Why the premise: `hValid` is the trace bound of `pushedAt_eq`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem inputClaim_honest {logT : ℕ} (draws : ClassDraws k.reduction)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) (count : F128)
    (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ logT) :
    k.reduction.inputClaim draws (k.pushedAt logT bitPoint cyclePoint k.adviceWeight)
        (k.pushedAt logT bitPoint cyclePoint k.immWeight) count =
      k.membershipAt draws bitPoint cyclePoint + draws.coverage * count := by
  rw [RecordReduction.inputClaim, k.membershipAt_eq_pushed draws bitPoint cyclePoint hValid]

end MemberClass

variable {O : OracleBundle}

/-- **Every product of the `Advice` gather joins the cycles**, so the cycle member pushes one
weight per class for it. -/
theorem traceProducts_adviceGather (classes : List (MemberClass O))
    (advice : O.Data → Weight F128) :
    traceProducts (adviceGather classes advice) = (adviceGather classes advice).products :=
  List.filter_eq_self.mpr fun _ hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    rfl

/-- **Every product of the `Imm` gather joins the cycles**, so the cycle member pushes one
weight per class for it. -/
theorem traceProducts_immGather (classes : List (MemberClass O)) (imm : O.Data → Weight F128) :
    traceProducts (immGather classes imm) = (immGather classes imm).products :=
  List.filter_eq_self.mpr fun _ hp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    rfl

/-- **The honest pushed list in Rust's layout**: the `Advice` group, one weight per class, then
the `Imm` group.

How to read it: `cycle_pairs` splits this list by gather, one entry per gather weight. The
`Advice` and `Imm` gathers hold one weight per class.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
def honestPushed (classes : List (MemberClass O)) (logT : ℕ) (bitPoint : Fin wordBits → F128)
    (cyclePoint : Fin logT → F128) : List F128 :=
  classes.map (fun k => k.pushedAt logT bitPoint cyclePoint k.adviceWeight) ++
    classes.map fun k => k.pushedAt logT bitPoint cyclePoint k.immWeight

/-- **Slot $j$ of the honest pushed list** is class $j$'s `Advice` push.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem honestPushed_advice (classes : List (MemberClass O)) (logT : ℕ)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) (j : Fin classes.length) :
    (honestPushed classes logT bitPoint cyclePoint).getD j 0 =
      classes[j].pushedAt logT bitPoint cyclePoint classes[j].adviceWeight := by
  simp [honestPushed, List.getD_eq_getElem?_getD, List.getElem?_append_left]

/-- **Slot $j + n$ of the honest pushed list** is class $j$'s `Imm` push, for $n$ classes.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem honestPushed_imm (classes : List (MemberClass O)) (logT : ℕ)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) (j : Fin classes.length) :
    (honestPushed classes logT bitPoint cyclePoint).getD (j + classes.length) 0 =
      classes[j].pushedAt logT bitPoint cyclePoint classes[j].immWeight := by
  simp [honestPushed, List.getD_eq_getElem?_getD]

/-- **The cycle member's `Advice` group is the record members' `Advice` pushes**: the first
$n$ entries of the honest pushed list.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
theorem honestPushed_take (classes : List (MemberClass O)) (logT : ℕ)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) :
    (honestPushed classes logT bitPoint cyclePoint).take classes.length =
      classes.map fun k => k.pushedAt logT bitPoint cyclePoint k.adviceWeight := by
  simp [honestPushed]

/-- **The cycle member's `Imm` group is the record members' `Imm` pushes**: the entries after
the first $n$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
theorem honestPushed_drop (classes : List (MemberClass O)) (logT : ℕ)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) :
    (honestPushed classes logT bitPoint cyclePoint).drop classes.length =
      classes.map fun k => k.pushedAt logT bitPoint cyclePoint k.immWeight := by
  simp [honestPushed]

/-- **Each record member reads its slots of the honest pushed list as the registered weight.**
The input claim of class $j$, from slots $j$ and $j + n$, is the registered part of its record
sum plus $\beta\, \mathrm{count}$.

How to read it: the cycle member sums the same list by gather (`honestPushed_take`,
`honestPushed_drop`). So both members read the registered weight at the draws of the class.

Why the premise: `hValid` says every live record of every class points inside the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem inputClaim_honestPushed (classes : List (MemberClass O)) (logT : ℕ)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) (j : Fin classes.length)
    (draws : ClassDraws classes[j].reduction) (count : F128)
    (hValid : ∀ record < classes[j].reduction.live, classes[j].pointer record < 2 ^ logT) :
    classes[j].reduction.inputClaim draws
        ((honestPushed classes logT bitPoint cyclePoint).getD j 0)
        ((honestPushed classes logT bitPoint cyclePoint).getD (j + classes.length) 0) count =
      classes[j].membershipAt draws bitPoint cyclePoint + draws.coverage * count := by
  rw [honestPushed_advice, honestPushed_imm]
  exact classes[j].inputClaim_honest draws bitPoint cyclePoint count hValid

end BinaryJoltQed.Piop.Bigint
