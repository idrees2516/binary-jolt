import BinaryJoltQed.Piop.Bigint.Proofs.RecordDraws
import BinaryJoltQed.Piop.Bigint.Proofs.GatherWeight
import BinaryJoltQed.Piop.Memory.Read.Proofs.DrawBounds

/-!
# The input claims of the Xbigint record members

At the record phase, Rust hands each class's record member the input
$\mu_A P_A + \mu_I P_I + \beta\, c$
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`). $P_A$ and
$P_I$ are the class's two pushed weights and $c$ its coverage count, all sent by the prover in
the cycle stage.
$\mu_A$, $\mu_I$ and $\beta$ are the class's coefficients in the `BigintRecord` phase vector
(`recordDraws`).

The true values read the committed pointer at the cycle point $r_3$. Each live record $i$ has
the direct digit product $\prod_u D_u(i)$. The true pushed weight of a gather weight $W$ is
$\sum_i W(i, r_{\mathrm{bit}}) \prod_u D_u(i)$, and the true count is the sum of the digit
products of the live records. When the pointer certificate holds at $r_3$, the input at the
true values is the cube sum of the record member's summand (`inputClaim_eq_cubeSum`), for every
draw.

The input is linear in the three coefficients. If a reported value is false, the reported input
equals the true one only on a hyperplane of the three coefficients: with probability at most
$1/q$ over the phase vector (`prob_inputClaim_le`). So the reported input is the member's cube
sum with probability at most $1/q$ (`prob_recordInput_le`, and `prob_recordInputs_le` for all
classes at once).

## Main definitions

* `RecordReduction.recordSum`, `trueAdvice`, `trueImm`, `trueCount`: the true values.
* `RecordInputsTrue`: every class's pointer certificate holds and its reported values are true.
* `RecordInputsClose`: every class's pointer certificate holds and its input is its member's
  cube sum.

## Main statements

* `RecordReduction.inputClaim_eq_cubeSum`: at the true values the input is the cube sum.
* `prob_coordinates_le`, `prob_coefficient_le`: a nonzero linear form in three coordinates, or
  in one, vanishes with probability at most $1/q$.
* `prob_inputClaim_le`, `prob_recordInput_le`, `prob_recordInputs_le`: the error of the input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open MvPolynomial Interactive OracleComp Verifier.Transcript
open scoped ENNReal
open Integer.Bridge (wordBits tableExtension liveMask bitVertex cubeSum_eq_sum
  eval_tableExtension_vertex liveMask_vertex PointerLayout)
open Hosted (cubeSum)
open VirtualOperands (Weight)

/-- Evaluating a substituted polynomial evaluates each substituted polynomial first. -/
private theorem eval_aeval {m : ℕ} {σ : Type} (p : Fin m → F128)
    (g : σ → MvPolynomial (Fin m) F128) (f : MvPolynomial σ F128) :
    eval p (aeval g f) = eval (fun i => eval p (g i)) f := by
  rw [aeval_eq_bind₁]
  exact eval₂Hom_bind₁ (RingHom.id F128) p g f

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The true pushed value of a gather weight** $W$:
$\sum_i W(i, r_{\mathrm{bit}}) \prod_u D_u(i)$ over the record slots, with the direct digit
reads at the cycle point. On a one-hot pointer $\prod_u D_u(i)$ is the equality weight of record
$i$'s cycle, so this is the cycle side's pushed weight.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def recordSum (data : O.Data) (cycle : Fin R.logT → F128) (bitPoint : Fin wordBits → F128)
    (weight : Weight F128) : F128 :=
  ∑ record : Fin (2 ^ R.logRecords),
    Binary.RecordReduction.bitWeight weight bitPoint record *
      R.pointer.digitProduct data cycle record

/-- **The true `Advice` push**: $\gamma_A$ times the record sum of the registered `Advice`
weight.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def trueAdvice (gather : GatherDraws R) (data : O.Data) (cycle : Fin R.logT → F128)
    (bitPoint : Fin wordBits → F128) : F128 :=
  gather.advice * R.recordSum data cycle bitPoint (R.adviceGatherWeight gather.tau)

/-- **The true `Imm` push**: $\gamma_I$ times the record sum of the registered `Imm` weight.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def trueImm (gather : GatherDraws R) (data : O.Data) (cycle : Fin R.logT → F128)
    (bitPoint : Fin wordBits → F128) : F128 :=
  gather.imm * R.recordSum data cycle bitPoint (R.immGatherWeight gather.tau)

/-- **The true coverage count**: the digit products of the live records at the cycle point. On a
one-hot pointer it counts the live records whose cycle is the point, in the multilinear sense.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def trueCount (data : O.Data) (cycle : Fin R.logT → F128) : F128 :=
  ∑ record : Fin (2 ^ R.logRecords),
    if record.val < R.live then R.pointer.digitProduct data cycle record else 0

/-- A direct digit read does not use the mirror coefficients: only the padding read does. -/
private theorem readTable_digit (data : O.Data) (cycle : Fin R.logT → F128)
    (mirror : Fin R.mirrorCount → F128) (u : Fin R.digitCount) (record : Fin (2 ^ R.logRecords)) :
    R.readTable data cycle mirror (R.digit u) record =
      R.pointer.readTable data cycle 0 (R.pointer.digit u) record := by
  have hne : R.pointer.digit u ≠ Fin.last R.pointer.mirrorCount := Fin.castSucc_ne_last _
  simp only [readTable, PointerLayout.readTable, PointerLayout.readConstant,
    PointerLayout.readWeight, PointerLayout.valueWeight, digit, hne, ↓reduceIte]
  rfl

/-- **On a certified pointer the summand at a record slot** is the slot's weight times its digit
product: the residual vanishes on every slot. -/
private theorem eval_summand_vertex (cycle : Fin R.logT → F128) (draws : ClassDraws R)
    (membership : List (MembershipTensor R.logRecords)) (data : O.Data)
    (hCert : R.PointerCertified data cycle) (record : Fin (2 ^ R.logRecords)) :
    eval (bitVertex record) (R.summand cycle draws membership data) =
      R.weightTable draws membership record * R.pointer.digitProduct data cycle record := by
  have hLive : R.live ≤ 2 ^ R.logRecords := R.live_le.trans (Full.le_two_pow_clog2 _)
  have hFun : (fun read : Option (Fin R.certificateReadCount) => eval (bitVertex record)
      (read.elim (liveMask R.logRecords R.live)
        fun k => tableExtension (R.readTable data cycle draws.mirror k))) =
      fun read => read.elim (if record.val < R.live then 1 else 0)
        fun k => R.readTable data cycle draws.mirror k record := by
    funext read
    cases read with
    | none => exact liveMask_vertex record hLive
    | some k => exact eval_tableExtension_vertex _ record
  rw [summand]
  simp only [map_add, map_mul, eval_aeval]
  rw [hFun, hCert draws.mirror record, mul_zero, add_zero, eval_tableExtension_vertex, map_prod]
  simp only [eval_tableExtension_vertex, R.readTable_digit, PointerLayout.digitProduct]

/-- **At the true values the record input is the member's cube sum.** For every draw of the
class, $\mu_A P_A + \mu_I P_I + \beta\, c$ at the true pushes and the true count is the sum over
the record cube of the record member's summand, with the membership tensors that Rust hands the
member.

Why the premise: `hCert` says the pointer certificate holds at the cycle point. Then the
residual vanishes on every record slot and only the weighted digit products remain.
`RecordReduction.certificateSound` bounds the cycle points where it fails for a pointer that is
not one-hot.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
theorem inputClaim_eq_cubeSum (gather : GatherDraws R) (draws : ClassDraws R)
    (bitPoint : Fin wordBits → F128) (data : O.Data) (cycle : Fin R.logT → F128)
    (hCert : R.PointerCertified data cycle) :
    R.inputClaim draws (R.trueAdvice gather data cycle bitPoint)
        (R.trueImm gather data cycle bitPoint) (R.trueCount data cycle) =
      cubeSum ((R.member cycle draws (R.registeredMembership gather draws bitPoint)).summand
        data) := by
  refine Eq.trans ?_ (cubeSum_eq_sum (n := R.logRecords) _).symm
  rw [R.member_summand]
  simp only [inputClaim, trueAdvice, trueImm, trueCount, recordSum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun record _ => ?_
  rw [R.eval_summand_vertex cycle draws _ data hCert, R.weightTable_registeredMembership,
    registeredRecordWeight, R.bitWeight_registeredWeight]
  split_ifs <;> ring

end RecordReduction

/-- **A nonzero linear form in three coordinates vanishes rarely**: for three different
coordinates $a, b, c$ and slopes $x, y, z$ not all zero, $v_a x + v_b y + v_c z = 0$ with
probability at most $1/q$ over a uniform vector $v$. -/
theorem prob_coordinates_le {D : ℕ} {a b c : Fin D} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : F128) (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    Pr{let v ← $ᵗ (Fin D → F128)}[v a * x + v b * y + v c * z = 0] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let f : (Fin D → F128) → F128 := fun v => v a * x + v b * y + v c * z
  refine Memory.Read.prob_affine_zero f (fun v w t => ?_) fun hAll => hne ?_
  · simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · have ha := hAll (Pi.single a 1)
    have hb := hAll (Pi.single b 1)
    have hc := hAll (Pi.single c 1)
    simp only [f, Pi.single_apply, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc,
      ↓reduceIte, one_mul, zero_mul, add_zero, zero_add] at ha hb hc
    exact ⟨ha, hb, hc⟩

/-- **A nonzero difference survives a scaling coefficient rarely**: $\gamma d = 0$ with
probability at most $1/q$ over a uniform one-coordinate vector, for $d \ne 0$. -/
theorem prob_coefficient_le {d : F128} (hd : d ≠ 0) :
    Pr{let w ← $ᵗ (Fin 1 → F128)}[w 0 * d = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let f : (Fin 1 → F128) → F128 := fun w => w 0 * d
  refine Memory.Read.prob_affine_zero f (fun v w t => ?_) fun hAll => hd ?_
  · simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · simpa [f] using hAll 1

variable {O : OracleBundle} {n : ℕ}

/-- **A false reported value leaves the input equal to the true one rarely.** If one of class
$j$'s reported pushes or its count differs from the given value, the two inputs agree with
probability at most $1/q$ over the record phase vector.

How to read it: the difference of the inputs is $\mu_A \Delta_A + \mu_I \Delta_I + \beta
\Delta_c$, and the three coefficients are different coordinates of the vector
(`adviceIndex_ne_immIndex`, `adviceIndex_ne_coverageIndex`, `immIndex_ne_coverageIndex`).
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem prob_inputClaim_le (classes : Fin n → RecordReduction O) (j : Fin n)
    (pushedAdvice pushedImm count trueAdvice trueImm trueCount : F128)
    (hFalse : ¬ (pushedAdvice = trueAdvice ∧ pushedImm = trueImm ∧ count = trueCount)) :
    Pr{let v ← $ᵗ (Fin (recordCoordinates classes) → F128)}[
      (classes j).inputClaim (recordDraws classes v j) pushedAdvice pushedImm count =
        (classes j).inputClaim (recordDraws classes v j) trueAdvice trueImm trueCount] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono_of_support _ _ _ fun v _ h => ?_)
    (prob_coordinates_le (adviceIndex_ne_immIndex classes j)
      (adviceIndex_ne_coverageIndex classes j) (immIndex_ne_coverageIndex classes j)
      (pushedAdvice - trueAdvice) (pushedImm - trueImm) (count - trueCount)
      fun ⟨ha, hb, hc⟩ => hFalse ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩)
  simp only [RecordReduction.inputClaim, recordDraws_advice, recordDraws_imm,
    recordDraws_coverage] at h
  linear_combination h

/-- **A false reported value makes the record input the member's cube sum rarely**, at most
$1/q$ over the record phase vector, when the pointer certificate holds at the cycle point.

How to read it: `gather` holds class $j$'s registration draws, `cycle` is $r_3$ and `bitPoint`
is $r_{\mathrm{bit}}$. The event is the record member's input claim: its input equals the sum
of its summand over the record cube.

Why the premise: `hCert` makes the true input the cube sum (`inputClaim_eq_cubeSum`).
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem prob_recordInput_le (classes : Fin n → RecordReduction O) (j : Fin n)
    (gather : GatherDraws (classes j)) (bitPoint : Fin wordBits → F128) (data : O.Data)
    (cycle : Fin (classes j).logT → F128) (hCert : (classes j).PointerCertified data cycle)
    (pushedAdvice pushedImm count : F128)
    (hFalse : ¬ (pushedAdvice = (classes j).trueAdvice gather data cycle bitPoint ∧
      pushedImm = (classes j).trueImm gather data cycle bitPoint ∧
      count = (classes j).trueCount data cycle)) :
    Pr{let v ← $ᵗ (Fin (recordCoordinates classes) → F128)}[
      (classes j).inputClaim (recordDraws classes v j) pushedAdvice pushedImm count =
        cubeSum (((classes j).member cycle (recordDraws classes v j)
          ((classes j).registeredMembership gather (recordDraws classes v j) bitPoint)).summand
            data)] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono_of_support _ _ _ fun v _ h => ?_)
    (prob_inputClaim_le classes j _ _ _ _ _ _ hFalse)
  rw [h, (classes j).inputClaim_eq_cubeSum gather _ bitPoint data cycle hCert]

/-- **The start claim of the record phase**: for every class, the pointer certificate holds at
its cycle point, and its reported pushes and count are the true values.

How to read it: `pushed s j` is class $j$'s `Advice` push for $s = 0$ and its `Imm` push for
$s = 1$, slots $j$ and $n + j$ of Rust's pushed list. `counts j` is its coverage count.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def RecordInputsTrue (classes : Fin n → RecordReduction O) (gathers : ∀ j, GatherDraws (classes j))
    (bitPoint : Fin wordBits → F128) (cycles : ∀ j, Fin (classes j).logT → F128) (data : O.Data)
    (pushed : Fin 2 → Fin n → F128) (counts : Fin n → F128) : Prop :=
  ∀ j, (classes j).PointerCertified data (cycles j) ∧
    pushed 0 j = (classes j).trueAdvice (gathers j) data (cycles j) bitPoint ∧
    pushed 1 j = (classes j).trueImm (gathers j) data (cycles j) bitPoint ∧
    counts j = (classes j).trueCount data (cycles j)

/-- **The end claim of the record phase** at the phase vector `v`: for every class, the pointer
certificate holds at its cycle point, and its record member's input is the cube sum of the
member's summand at the class's draws. This is what the bytecode batch takes for each record
member.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def RecordInputsClose (classes : Fin n → RecordReduction O)
    (gathers : ∀ j, GatherDraws (classes j)) (bitPoint : Fin wordBits → F128)
    (cycles : ∀ j, Fin (classes j).logT → F128) (data : O.Data) (pushed : Fin 2 → Fin n → F128)
    (counts : Fin n → F128) (v : Fin (recordCoordinates classes) → F128) : Prop :=
  ∀ j, (classes j).PointerCertified data (cycles j) ∧
    (classes j).inputClaim (recordDraws classes v j) (pushed 0 j) (pushed 1 j) (counts j) =
      cubeSum (((classes j).member (cycles j) (recordDraws classes v j)
        ((classes j).registeredMembership (gathers j) (recordDraws classes v j)
          bitPoint)).summand data)

/-- **A false start claim survives the record phase with probability at most $1/q$.** If some
class's certificate fails, the end claim fails at every vector. Otherwise some class reports a
false value, and `prob_recordInput_le` bounds that class alone. -/
theorem prob_recordInputs_le (classes : Fin n → RecordReduction O)
    (gathers : ∀ j, GatherDraws (classes j)) (bitPoint : Fin wordBits → F128)
    (cycles : ∀ j, Fin (classes j).logT → F128) (data : O.Data) (pushed : Fin 2 → Fin n → F128)
    (counts : Fin n → F128)
    (hFalse : ¬ RecordInputsTrue classes gathers bitPoint cycles data pushed counts) :
    Pr{let v ← $ᵗ (Fin (recordCoordinates classes) → F128)}[
      RecordInputsClose classes gathers bitPoint cycles data pushed counts v] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  by_cases hCert : ∀ j, (classes j).PointerCertified data (cycles j)
  · obtain ⟨j, hj⟩ := not_forall.mp hFalse
    refine le_trans (prEvent_mono_of_support _ _ _ fun _ _ h => (h j).2)
      (prob_recordInput_le classes j (gathers j) bitPoint data (cycles j) (hCert j) _ _ _
        fun hTrue => hj ⟨hCert j, hTrue⟩)
  · obtain ⟨j, hj⟩ := not_forall.mp hCert
    exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => hj (h j).1).trans_le bot_le

end BinaryJoltQed.Piop.Bigint
