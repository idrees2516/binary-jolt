import BinaryJoltQed.Piop.Bigint.Defs.Masses
import BinaryJoltQed.Piop.Bigint.Defs.Terminal
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# Rust's loops compute the two live masses

Rust computes the live mass and the weighted live mass of an Xbigint class by a loop over the
bits of the live count. This file proves that each loop gives its sum over the live records,
whenever the live count fits in the record space.

The proof is an induction on the number of coordinates. The loop reads the lowest coordinate
last. The records below an even prefix pair up by their low bit, and in characteristic two each
pair's low factors add up to the coordinate's full sum.

## Main statements

* `prefixMassLoop_eq`: Rust's live-mass loop is the live mass.
* `weightedPrefixMassLoop_eq`: Rust's weighted-mass loop is the weighted live mass.
* `RecordReduction.weightedPrefixMass_eq_loop`: a reduction's weighted live mass is Rust's loop.
* `RecordReduction.membershipWeight_eq_loops`: the membership weight is Rust's formula with loops.
* `RegisteredClass.recordReduction_registrationMass_eq_loop`: a registered class's registration
  mass is Rust's loop.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Bridge (liveMass)

private theorem one_add_one : (1 : F128) + 1 = 0 := CharTwo.add_self_eq_zero 1

private theorem one_add_eq_one_sub (x : F128) : 1 + x = 1 - x := by
  linear_combination x * one_add_one

/-! ## Records split by their low bit -/

/-- The equality weight of a record splits into its low coordinate and the rest. -/
private theorem cubeWeight_succ {d : ℕ} (point : Fin (d + 1) → F128) (k : ℕ) :
    cubeWeight point k =
      (if k % 2 = 1 then point 0 else 1 - point 0) * cubeWeight (Fin.tail point) (k / 2) := by
  unfold cubeWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.tail, Fin.val_succ, Nat.testBit_div_two]

/-- The equality weight reads only the low bits of the record. -/
private theorem cubeWeight_mod {d : ℕ} (point : Fin d → F128) (k : ℕ) :
    cubeWeight point (k % 2 ^ d) = cubeWeight point k := by
  unfold cubeWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Nat.testBit_mod_two_pow, i.isLt]

private theorem sum_range_double (f : ℕ → F128) (Q : ℕ) :
    ∑ k ∈ Finset.range (2 * Q), f k =
      ∑ k ∈ Finset.range Q, (f (2 * k) + f (2 * k + 1)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show 2 * (Q + 1) = 2 * Q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- The records below an even count $2Q$ pair up: their weights sum to the weights of the
records below $Q$ over the higher coordinates. -/
private theorem sum_cubeWeight_double {d : ℕ} (point : Fin (d + 1) → F128) (Q : ℕ) :
    ∑ k ∈ Finset.range (2 * Q), cubeWeight point k =
      ∑ k ∈ Finset.range Q, cubeWeight (Fin.tail point) k := by
  rw [sum_range_double]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cubeWeight_succ, cubeWeight_succ, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, ite_eq_right (by norm_num), ite_eq_left rfl]
  ring

/-- The weights of all records sum to one. -/
private theorem sum_range_cubeWeight : ∀ (d : ℕ) (point : Fin d → F128),
    ∑ k ∈ Finset.range (2 ^ d), cubeWeight point k = 1
  | 0, _ => by simp [cubeWeight]
  | d + 1, point => by
    rw [pow_succ', sum_cubeWeight_double, sum_range_cubeWeight d]

/-! ## The live-mass loop -/

/-- **The invariant of the live-mass loop.** After all $d$ bits, the mass is the weight of the
records below $L \bmod 2^d$ and the scale is the weight of $L$ itself. -/
private theorem foldr_prefixMassStep : ∀ (d : ℕ) (point : Fin d → F128) (L : ℕ),
    (List.finRange d).foldr
        (fun (bit : Fin d) state => prefixMassStep (L.testBit bit.val) (point bit) state) (0, 1) =
      (∑ k ∈ Finset.range (L % 2 ^ d), cubeWeight point k, cubeWeight point L)
  | 0, _, L => by simp [cubeWeight, Nat.mod_one]
  | d + 1, point, L => by
    simp only [List.finRange_succ, List.foldr_cons, List.foldr_map]
    have hShift : (fun (bit : Fin d) (state : F128 × F128) =>
        prefixMassStep (L.testBit (bit.succ : ℕ)) (point bit.succ) state) =
        fun (bit : Fin d) state =>
          prefixMassStep ((L / 2).testBit bit.val) (Fin.tail point bit) state := by
      funext bit state
      simp only [Fin.tail, Fin.val_succ, Nat.testBit_div_two]
    rw [hShift, foldr_prefixMassStep d, cubeWeight_succ point L]
    have hMod : L % 2 ^ (d + 1) = 2 * (L / 2 % 2 ^ d) + L % 2 := by
      rw [pow_succ', Nat.mod_mul]
      ring
    rw [hMod, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one L with hL | hL
    · rw [hL, add_zero, sum_cubeWeight_double]
      simp only [prefixMassStep, zero_ne_one, decide_false, ite_false, Bool.false_eq_true]
      exact Prod.ext rfl (mul_comm _ _)
    · rw [hL, Finset.sum_range_succ, sum_cubeWeight_double, cubeWeight_succ point,
        show 2 * (L / 2 % 2 ^ d) % 2 = 0 by omega,
        show 2 * (L / 2 % 2 ^ d) / 2 = L / 2 % 2 ^ d by omega, cubeWeight_mod]
      simp only [prefixMassStep, decide_true, ite_true, zero_ne_one, ite_false]
      exact Prod.ext (by ring) (mul_comm _ _)

/-- **Rust's live-mass loop is the live mass** $\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)$.

Why the premise: Rust rejects a live count above $2^m$, so the loop runs only on counts that
fit. Above $2^m$ the loop would drop the high bits of the count.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::prefix_mass` -/
theorem prefixMassLoop_eq {count : ℕ} (point : Fin count → F128) {live : ℕ}
    (h : live ≤ 2 ^ count) : prefixMassLoop point live = liveMass point live := by
  unfold prefixMassLoop liveMass
  split_ifs with hFull
  · rw [hFull, sum_range_cubeWeight]
  · rw [List.foldl_reverse, foldr_prefixMassStep, Nat.mod_eq_of_lt (lt_of_le_of_ne h hFull)]

/-! ## The weighted-mass loop -/

/-- The low prefix at bit zero is empty. -/
private theorem lowPrefix_zero {d : ℕ} (tau rho : Fin (d + 1) → F128) :
    lowPrefix tau rho 0 = 1 := by
  simp [lowPrefix]

/-- The low prefix past bit zero takes the low coordinate's factor first. -/
private theorem lowPrefix_succ {d : ℕ} (tau rho : Fin (d + 1) → F128) (bit : Fin d) :
    lowPrefix tau rho bit.succ =
      (1 + tau 0 + rho 0) * lowPrefix (Fin.tail tau) (Fin.tail rho) bit := by
  unfold lowPrefix
  rw [Fin.prod_univ_succ]
  simp [Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.tail]

/-- The product of the two equality weights of a record splits into its low coordinate and the
rest, in Rust's form of the factors. -/
private theorem pairWeight_succ {d : ℕ} (tau rho : Fin (d + 1) → F128) (k : ℕ) :
    cubeWeight tau k * cubeWeight rho k =
      (if k % 2 = 1 then tau 0 * rho 0 else (1 + tau 0) * (1 + rho 0)) *
        (cubeWeight (Fin.tail tau) (k / 2) * cubeWeight (Fin.tail rho) (k / 2)) := by
  rw [cubeWeight_succ tau, cubeWeight_succ rho]
  split_ifs
  · ring
  · rw [one_add_eq_one_sub, one_add_eq_one_sub]
    ring

/-- The records below an even count $2Q$ pair up. Their weights sum to the low coordinate's
full sum $1 + \tau_0 + \rho_0$ times the weights below $Q$ over the higher coordinates. -/
private theorem sum_pairWeight_double {d : ℕ} (tau rho : Fin (d + 1) → F128) (Q : ℕ) :
    ∑ k ∈ Finset.range (2 * Q), cubeWeight tau k * cubeWeight rho k =
      (1 + tau 0 + rho 0) *
        ∑ k ∈ Finset.range Q, cubeWeight (Fin.tail tau) k * cubeWeight (Fin.tail rho) k := by
  rw [sum_range_double, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairWeight_succ, pairWeight_succ, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, ite_eq_right (by norm_num), ite_eq_left rfl]
  linear_combination (tau 0 * rho 0 *
    (cubeWeight (Fin.tail tau) k * cubeWeight (Fin.tail rho) k)) * one_add_one

/-- The paired weights of all records sum to $\mathrm{eq}(\tau, \rho)$. -/
private theorem sum_range_pairWeight : ∀ (d : ℕ) (tau rho : Fin d → F128),
    ∑ k ∈ Finset.range (2 ^ d), cubeWeight tau k * cubeWeight rho k = ∏ j, (1 + tau j + rho j)
  | 0, _, _ => by simp [cubeWeight]
  | d + 1, tau, rho => by
    rw [pow_succ', sum_pairWeight_double, sum_range_pairWeight d, Fin.prod_univ_succ]
    rfl

/-- **The invariant of the weighted-mass loop**, with every low prefix scaled by $c$. After all
$d$ bits, the mass is $c$ times the paired weight of the records below $L \bmod 2^d$. The suffix
is the paired weight of $L$ itself. -/
private theorem foldr_weightedMassStep : ∀ (d : ℕ) (tau rho : Fin d → F128) (L : ℕ) (c : F128),
    (List.finRange d).foldr (fun (bit : Fin d) state =>
        weightedMassStep (L.testBit bit.val) (tau bit) (rho bit) (c * lowPrefix tau rho bit)
          state) (0, 1) =
      (c * ∑ k ∈ Finset.range (L % 2 ^ d), cubeWeight tau k * cubeWeight rho k,
        cubeWeight tau L * cubeWeight rho L)
  | 0, _, _, L, c => by simp [cubeWeight, Nat.mod_one]
  | d + 1, tau, rho, L, c => by
    simp only [List.finRange_succ, List.foldr_cons, List.foldr_map]
    have hShift : (fun (bit : Fin d) (state : F128 × F128) =>
        weightedMassStep (L.testBit (bit.succ : ℕ)) (tau bit.succ) (rho bit.succ)
          (c * lowPrefix tau rho bit.succ) state) =
        fun (bit : Fin d) state => weightedMassStep ((L / 2).testBit bit.val) (Fin.tail tau bit)
          (Fin.tail rho bit) (c * (1 + tau 0 + rho 0) *
            lowPrefix (Fin.tail tau) (Fin.tail rho) bit) state := by
      funext bit state
      simp only [Fin.tail, Fin.val_succ, Nat.testBit_div_two, lowPrefix_succ, mul_assoc]
    rw [hShift, foldr_weightedMassStep d, pairWeight_succ tau rho L, lowPrefix_zero, mul_one]
    have hMod : L % 2 ^ (d + 1) = 2 * (L / 2 % 2 ^ d) + L % 2 := by
      rw [pow_succ', Nat.mod_mul]
      ring
    rw [hMod, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one L with hL | hL
    · rw [hL, add_zero, sum_pairWeight_double]
      simp only [weightedMassStep, zero_ne_one, decide_false, ite_false, Bool.false_eq_true]
      exact Prod.ext (by ring) (mul_comm _ _)
    · rw [hL, Finset.sum_range_succ, sum_pairWeight_double, pairWeight_succ tau rho,
        show 2 * (L / 2 % 2 ^ d) % 2 = 0 by omega,
        show 2 * (L / 2 % 2 ^ d) / 2 = L / 2 % 2 ^ d by omega, cubeWeight_mod, cubeWeight_mod]
      simp only [weightedMassStep, decide_true, ite_true, zero_ne_one, ite_false]
      exact Prod.ext (by ring) (mul_comm _ _)

/-- **Rust's weighted-mass loop is the weighted live mass**
$\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)\, \mathrm{eq}(\rho, i)$.

Why the premise: Rust rejects a live count above $2^m$, so the loop runs only on counts that
fit.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass` -/
theorem weightedPrefixMassLoop_eq {count : ℕ} (tau rho : Fin count → F128) {live : ℕ}
    (h : live ≤ 2 ^ count) :
    weightedPrefixMassLoop tau rho live =
      ∑ k ∈ Finset.range live, cubeWeight tau k * cubeWeight rho k := by
  unfold weightedPrefixMassLoop
  split_ifs with hZero hFull
  · rw [hZero, Finset.sum_range_zero]
  · rw [hFull, sum_range_pairWeight]
  · have hLoop := foldr_weightedMassStep count tau rho live 1
    simp only [one_mul] at hLoop
    rw [List.foldl_reverse, hLoop, Nat.mod_eq_of_lt (lt_of_le_of_ne h hFull)]

/-- **A reduction's weighted live mass is Rust's loop**, at any two record points.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass` -/
theorem RecordReduction.weightedPrefixMass_eq_loop {O : OracleBundle} (R : RecordReduction O)
    (a b : Fin R.logRecords → F128) :
    R.weightedPrefixMass a b = weightedPrefixMassLoop a b R.live :=
  (weightedPrefixMassLoop_eq a b (R.live_le.trans (Full.le_two_pow_clog2 _))).symm

/-- **A reduction's live mass is Rust's loop**, at any record point.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::prefix_mass` -/
theorem RecordReduction.liveMass_eq_loop {O : OracleBundle} (R : RecordReduction O)
    (point : Fin R.logRecords → F128) :
    liveMass point R.live = prefixMassLoop point R.live :=
  (prefixMassLoop_eq point (R.live_le.trans (Full.le_two_pow_clog2 _))).symm

/-- **The membership weight is Rust's formula with both loops**: the coverage coefficient times
the live-mass loop, plus each tensor's scalar times the weighted-mass loop.

How to read it: this is `membershipWeight` with each mass replaced by the loop Rust runs. Rust's
full-domain check on each tensor is the type of `membership`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
theorem RecordReduction.membershipWeight_eq_loops {O : OracleBundle} (R : RecordReduction O)
    (draws : ClassDraws R) (membership : List (MembershipTensor R.logRecords))
    (point : Fin R.logRecords → F128) :
    R.membershipWeight draws membership point =
      draws.coverage * prefixMassLoop point R.live +
        (membership.map fun t => t.scalar * weightedPrefixMassLoop t.point point R.live).sum := by
  simp only [RecordReduction.membershipWeight, R.liveMass_eq_loop, R.weightedPrefixMass_eq_loop]

/-- **A registered class's registration mass is Rust's loop** at the class's own draw $\tau$ and
live count. Rust pushes this value for the `Advice` source, and the class code times it for
the `Imm` source.

Why the premises: they are those of `RegisteredClass.recordReduction`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem RegisteredClass.recordReduction_registrationMass_eq_loop {O : OracleBundle}
    (c : RegisteredClass) (lives : Fin 10 → ℕ) (hPos : 0 < c.capacity)
    (hLive : c.live lives ≤ c.capacity) {logT : ℕ}
    (pointer : Integer.Bridge.PointerLayout O logT c.logRecords)
    (tau : Fin c.logRecords → F128) :
    (c.recordReduction lives hPos hLive pointer).registrationMass tau =
      prefixMassLoop tau (c.live lives) :=
  (c.recordReduction lives hPos hLive pointer).liveMass_eq_loop tau

end BinaryJoltQed.Piop.Bigint
