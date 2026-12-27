import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.PointerProducts

/-!
# The pointer products of a ported family read the honest values

`PointerProducts.lean` states what the head products and the carry products of a ported
family read on an honest base. This file proves both statements.

* The head of a port sums one product per carry path. Only the true carry path of
  $A + \ell$ can give a nonzero product. Its product is $\mathrm{eq}(a_{\rm ram}, A + \ell)$,
  which may itself be zero.
* The bound of a port sums one carry product per generating digit. This is a carry-lookahead
  sum: it is the final carry of $A + (n - 1)$.

Both proofs go by induction over the digit widths, low digit first.

## Main statements

* `PortedLayouts.headProductsHonest`: the head products read the shifted pointer.
* `PortedLayouts.carryProductsHonest`: the carry products read the final carry.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-! ## Digits of a list of widths with one more low digit -/

/-- **A digit weight over `w + W` coordinates splits** into the weight of the low `w` bits and
the weight of the bits above them. -/
theorem digitWeight_add (point : ℕ → F128) (start w W v : ℕ) :
    digitWeight point start (w + W) v =
      digitWeight point start w (v % 2 ^ w) * digitWeight point (start + w) W (v / 2 ^ w) := by
  unfold digitWeight
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd, Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd, Nat.testBit_div_two_pow, Nat.add_assoc, Nat.add_comm i.val w]

private theorem digitStart_cons_zero (w : ℕ) (ws : List ℕ) : digitStart (w :: ws) 0 = 0 := by
  simp [digitStart]

private theorem digitStart_cons_succ (w : ℕ) (ws : List ℕ) (k : ℕ) :
    digitStart (w :: ws) (k + 1) = w + digitStart ws k := by
  simp [digitStart, List.take_succ_cons, List.sum_cons]

private theorem digitWidth_cons_zero (w : ℕ) (ws : List ℕ) : digitWidth (w :: ws) 0 = w := by
  simp [digitWidth]

private theorem digitWidth_cons_succ (w : ℕ) (ws : List ℕ) (k : ℕ) :
    digitWidth (w :: ws) (k + 1) = digitWidth ws k := by
  simp [digitWidth]

private theorem digitOf_cons_zero (w : ℕ) (ws : List ℕ) (v : ℕ) :
    digitOf (w :: ws) v 0 = v % 2 ^ w := by
  simp [digitOf, digitStart_cons_zero, digitWidth_cons_zero]

private theorem digitOf_cons_succ (w : ℕ) (ws : List ℕ) (v k : ℕ) :
    digitOf (w :: ws) v (k + 1) = digitOf ws (v / 2 ^ w) k := by
  simp only [digitOf, digitStart_cons_succ, digitWidth_cons_succ, pow_add, Nat.div_div_eq_div_mul]

/-! ## Adding two numbers one digit at a time -/

/-- The low digit and the rest of `a + l + c`, from the low digits of `a` and `l`. -/
private theorem add_split (w a l c : ℕ) :
    (a + l + c) % 2 ^ w = (a % 2 ^ w + l % 2 ^ w + c) % 2 ^ w ∧
      (a + l + c) / 2 ^ w = a / 2 ^ w + l / 2 ^ w + (a % 2 ^ w + l % 2 ^ w + c) / 2 ^ w := by
  have ha := Nat.div_add_mod a (2 ^ w)
  have hl := Nat.div_add_mod l (2 ^ w)
  have hsum : a + l + c = (a % 2 ^ w + l % 2 ^ w + c) + 2 ^ w * (a / 2 ^ w + l / 2 ^ w) := by
    rw [Nat.mul_add]; omega
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [hsum, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos]
  exact ⟨rfl, by omega⟩

/-- The carry out of one digit is one bit. -/
private theorem carry_bit (w a l : ℕ) (c : Bool) :
    (a % 2 ^ w + l % 2 ^ w + c.toNat) / 2 ^ w =
      (decide (2 ^ w ≤ a % 2 ^ w + l % 2 ^ w + c.toNat)).toNat := by
  have ha := Nat.mod_lt a (Nat.two_pow_pos w)
  have hl := Nat.mod_lt l (Nat.two_pow_pos w)
  have hc := Bool.toNat_le c
  by_cases h : 2 ^ w ≤ a % 2 ^ w + l % 2 ^ w + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · simp only [h, decide_false, Bool.toNat_false]
    exact Nat.div_eq_of_lt (by omega)

/-! ## The head over a suffix of the digits -/

/-- The head factor of digit `k` of `widths`, on values `a` and `l` with the digits placed from
coordinate `start` of the RAM point. With `start = 0` and `l` the lane, it is `headEntry`. -/
private def suffixEntry (address : ℕ → F128) (widths : List ℕ) (start a l k : ℕ)
    (carryIn carryOut : Bool) : F128 :=
  let sum := digitOf widths a k + digitOf widths l k + carryIn.toNat
  if sum / 2 ^ digitWidth widths k = carryOut.toNat then
    digitWeight address (start + digitStart widths k) (digitWidth widths k)
      (sum % 2 ^ digitWidth widths k)
  else 0

/-- The carry entering digit `k` of a path that starts with carry `carry`. -/
private def carryInto (carry : Bool) (path : List Bool) : ℕ → Bool
  | 0 => carry
  | k + 1 => path.getD k false

private theorem getD_cons_eq_carryInto (out : Bool) (path : List Bool) (k : ℕ) :
    (out :: path).getD k false = carryInto out path k := by
  cases k <;> simp [carryInto]

private theorem suffixEntry_cons_succ (address : ℕ → F128) (w : ℕ) (ws : List ℕ)
    (start a l k : ℕ) (carryIn carryOut : Bool) :
    suffixEntry address (w :: ws) start a l (k + 1) carryIn carryOut =
      suffixEntry address ws (start + w) (a / 2 ^ w) (l / 2 ^ w) k carryIn carryOut := by
  simp only [suffixEntry, digitOf_cons_succ, digitWidth_cons_succ, digitStart_cons_succ,
    Nat.add_assoc]

/-- The carry invariants pass to the next digit. -/
private theorem lane_next {lanes start w l : ℕ} (hl : l < 2 ^ (lanes - start)) :
    l / 2 ^ w < 2 ^ (lanes - (start + w)) := by
  rcases Nat.lt_or_ge (lanes - start) w with h | h
  · have : l < 2 ^ w := lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) h.le)
    rw [Nat.div_eq_of_lt this]
    exact Nat.two_pow_pos _
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
    calc l < 2 ^ (lanes - start) := hl
      _ = 2 ^ (lanes - (start + w) + w) := by congr 1; omega

private theorem carry_reaches {lanes start w a l : ℕ} {reaches carry : Bool}
    (hcarry : carry = true → reaches = true) (hl : l < 2 ^ (lanes - start))
    (hout : 2 ^ w ≤ a % 2 ^ w + l % 2 ^ w + carry.toNat) :
    carry = true ∨ start < lanes := by
  have ha := Nat.mod_lt a (Nat.two_pow_pos w)
  cases carry
  · right
    by_contra hs
    have : lanes - start = 0 := by omega
    rw [this] at hl
    have : l = 0 := by omega
    subst this
    simp at hout
    omega
  · left; rfl

/-- Summing over the outgoing carries of one digit keeps only the true carry `b`. -/
private theorem sum_outs (cond b : Bool) (hb : b = true → cond = false) (x : F128)
    (T : Bool → F128) (G : Bool → List (List Bool)) (F : List Bool → F128)
    (hF : ∀ out, ((G out).map fun p => F (out :: p)).sum =
      (if b.toNat = out.toNat then x else 0) * T out) :
    (((if cond then [false] else [false, true]).flatMap fun out =>
        (G out).map (out :: ·)).map F).sum = x * T b := by
  cases cond
  · simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.sum_append, List.map_map, Function.comp_def, hF]
    cases b <;> simp
  · obtain rfl : b = false := by cases b <;> simp_all
    simp only [ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      Function.comp_def, hF]

/-- **The head over the digits `widths`** with carry `carry` into the first digit reads the
digits of `a + l + carry`. -/
private theorem suffix_sum (address : ℕ → F128) (lanes : ℕ) :
    ∀ (widths : List ℕ) (start a l : ℕ) (reaches carry : Bool),
      (carry = true → reaches = true) → l < 2 ^ (lanes - start) →
      a + l + carry.toNat < 2 ^ widths.sum →
      ((carryPaths lanes widths start reaches carry).map fun path =>
          ∏ k : Fin widths.length,
            suffixEntry address widths start a l k (carryInto carry path k)
              (path.getD k false)).sum =
        digitWeight address start widths.sum (a + l + carry.toNat)
  | [], start, a, l, reaches, carry, _, _, _ => by
    show _ = digitWeight address start 0 _
    simp [carryPaths, digitWeight]
  | w :: rest, start, a, l, reaches, carry, hcarry, hl, hbound => by
    have hgate : (carry && !reaches) = false := by
      cases carry <;> cases reaches <;> simp_all
    obtain ⟨b, hb⟩ : ∃ b, b = decide (2 ^ w ≤ a % 2 ^ w + l % 2 ^ w + carry.toNat) := ⟨_, rfl⟩
    have hsplit := add_split w a l carry.toNat
    have hbit : (a % 2 ^ w + l % 2 ^ w + carry.toNat) / 2 ^ w = b.toNat := by
      rw [hb]; exact carry_bit w a l carry
    rw [List.sum_cons, pow_add] at hbound
    have hnext : a / 2 ^ w + l / 2 ^ w + b.toNat < 2 ^ rest.sum := by
      rw [← hbit, ← hsplit.2, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_comm]
      exact hbound
    have hreach : b = true → carry = true ∨ start < lanes := fun h =>
      carry_reaches hcarry hl (by simpa [hb] using h)
    have hcond : b = true → (rest.isEmpty || (!carry && !decide (start < lanes))) = false := by
      intro h
      have hrest : rest ≠ [] := by
        rintro rfl
        have hle : 2 ^ w ≤ a % 2 ^ w + l % 2 ^ w + carry.toNat := by simpa [hb] using h
        have := Nat.mod_le a (2 ^ w); have := Nat.mod_le l (2 ^ w)
        simp at hbound; omega
      rcases hreach h with hc | hc <;> simp [hrest, hc]
    have hterm : ∀ out p, (∏ k : Fin (rest.length + 1), suffixEntry address (w :: rest) start
        a l k (carryInto carry (out :: p) k) ((out :: p).getD k false)) =
        (if b.toNat = out.toNat then
          digitWeight address start w ((a % 2 ^ w + l % 2 ^ w + carry.toNat) % 2 ^ w) else 0) *
        ∏ k : Fin rest.length, suffixEntry address rest (start + w) (a / 2 ^ w) (l / 2 ^ w) k
          (carryInto out p k) (p.getD k false) := by
      intro out p
      rw [Fin.prod_univ_succ]
      congr 1
      · simp only [suffixEntry, Fin.val_zero, carryInto, digitOf_cons_zero, digitWidth_cons_zero,
          digitStart_cons_zero, Nat.add_zero, hbit, List.getD_cons_zero]
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp only [Fin.val_succ, carryInto, List.getD_cons_succ, suffixEntry_cons_succ,
          getD_cons_eq_carryInto]
    simp only [carryPaths, hgate, Bool.false_eq_true, ite_false]
    refine (sum_outs _ b hcond
      (digitWeight address start w ((a % 2 ^ w + l % 2 ^ w + carry.toNat) % 2 ^ w))
      (fun out => ((carryPaths lanes rest (start + w) (reaches || decide (start < lanes)) out).map
        fun p => ∏ k : Fin rest.length, suffixEntry address rest (start + w) (a / 2 ^ w)
          (l / 2 ^ w) k (carryInto out p k) (p.getD k false)).sum)
      (fun out => carryPaths lanes rest (start + w) (reaches || decide (start < lanes)) out)
      (fun path => ∏ k : Fin (w :: rest).length, suffixEntry address (w :: rest) start a l k
        (carryInto carry path k) (path.getD k false)) fun out => ?_).trans ?_
    · rw [← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun p _ => hterm out p
    · have hreach' : b = true → (reaches || decide (start < lanes)) = true := by
        intro h; rcases hreach h with hc | hc <;> simp_all
      rw [suffix_sum address lanes rest (start + w) (a / 2 ^ w) (l / 2 ^ w) _ b hreach'
        (lane_next hl) hnext, List.sum_cons, digitWeight_add, hsplit.1, hsplit.2, hbit]

/-! ## The carry products over a suffix of the digits -/

/-- The product of the propagate reads of every digit of `widths`, on base `a` and addend `b`. -/
private def propagateAll (widths : List ℕ) (a b : ℕ) : F128 :=
  ∏ k ∈ Finset.range widths.length, carryRead widths a k (digitOf widths b k) false

/-- The sum over every digit `j` of its generate read times the propagate reads above it. -/
private def carrySum (widths : List ℕ) (a b : ℕ) : F128 :=
  ((List.range widths.length).map fun j =>
    ∏ k ∈ Finset.range (widths.length - j),
      carryRead widths a (j + k) (digitOf widths b (j + k)) (k == 0)).sum

private theorem carryRead_cons_succ (w : ℕ) (ws : List ℕ) (a b u : ℕ) (g : Bool) :
    carryRead (w :: ws) a (u + 1) (digitOf (w :: ws) b (u + 1)) g =
      carryRead ws (a / 2 ^ w) u (digitOf ws (b / 2 ^ w) u) g := by
  simp only [carryRead, digitOf_cons_succ, digitWidth_cons_succ]

private theorem propagateAll_cons (w : ℕ) (ws : List ℕ) (a b : ℕ) :
    propagateAll (w :: ws) a b = propagateAll ws (a / 2 ^ w) (b / 2 ^ w) *
      (if a % 2 ^ w + b % 2 ^ w + 1 = 2 ^ w then 1 else 0) := by
  simp only [propagateAll, List.length_cons, Finset.prod_range_succ', carryRead_cons_succ]
  simp [carryRead, digitOf_cons_zero, digitWidth_cons_zero]

private theorem carrySum_cons (w : ℕ) (ws : List ℕ) (a b : ℕ) :
    carrySum (w :: ws) a b = propagateAll ws (a / 2 ^ w) (b / 2 ^ w) *
      (if 2 ^ w ≤ a % 2 ^ w + b % 2 ^ w then 1 else 0) + carrySum ws (a / 2 ^ w) (b / 2 ^ w) := by
  simp only [carrySum, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map]
  congr 1
  · simp only [Nat.sub_zero, Nat.zero_add, Finset.prod_range_succ', carryRead_cons_succ]
    simp [propagateAll, carryRead, digitOf_cons_zero, digitWidth_cons_zero]
  · congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.add_right_comm j 1,
      carryRead_cons_succ]

/-- With `r < m`, the number `r + m Z` reaches `m Y` exactly when `Z` reaches `Y`. -/
private theorem le_add_mul_iff {m r Y Z : ℕ} (hr : r < m) : m * Y ≤ r + m * Z ↔ Y ≤ Z := by
  constructor
  · intro h
    by_contra hlt
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (not_le.mp hlt))
    rw [Nat.mul_succ] at this
    omega
  · intro h
    have := Nat.mul_le_mul_left m h
    omega

/-- The final carry over `w :: rest` is the final carry over `rest` after the low digit. -/
private theorem carry_cons_iff (w S a b : ℕ) (c : Bool) :
    2 ^ (w + S) ≤ a % 2 ^ (w + S) + b % 2 ^ (w + S) + c.toNat ↔
      2 ^ S ≤ a / 2 ^ w % 2 ^ S + b / 2 ^ w % 2 ^ S +
        (decide (2 ^ w ≤ a % 2 ^ w + b % 2 ^ w + c.toNat)).toNat := by
  rw [← carry_bit w a b c, pow_add, Nat.mod_mul, Nat.mod_mul]
  have ht := Nat.div_add_mod (a % 2 ^ w + b % 2 ^ w + c.toNat) (2 ^ w)
  have hr := Nat.mod_lt (a % 2 ^ w + b % 2 ^ w + c.toNat) (Nat.two_pow_pos w)
  have heq : a % 2 ^ w + 2 ^ w * (a / 2 ^ w % 2 ^ S) + (b % 2 ^ w + 2 ^ w * (b / 2 ^ w % 2 ^ S)) +
      c.toNat = (a % 2 ^ w + b % 2 ^ w + c.toNat) % 2 ^ w + 2 ^ w * (a / 2 ^ w % 2 ^ S +
        b / 2 ^ w % 2 ^ S + (a % 2 ^ w + b % 2 ^ w + c.toNat) / 2 ^ w) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [heq]
  exact le_add_mul_iff hr

/-- The carry out of the low digit: a generate, or an incoming carry that propagates. -/
private theorem carry_out_split (w a0 b0 : ℕ) (c : Bool) (P : F128) :
    (if 2 ^ w ≤ a0 + b0 + c.toNat then P else 0) =
      P * (if 2 ^ w ≤ a0 + b0 then 1 else 0) +
        (if c = true then P * (if a0 + b0 + 1 = 2 ^ w then 1 else 0) else 0) := by
  have hc := Bool.toNat_le c
  by_cases hg : 2 ^ w ≤ a0 + b0
  · have hp : ¬ a0 + b0 + 1 = 2 ^ w := by omega
    have h1 : 2 ^ w ≤ a0 + b0 + c.toNat := by omega
    rw [ite_eq_left h1, ite_eq_left hg, ite_eq_right hp]
    cases c <;> simp
  · rw [ite_eq_right hg]
    by_cases hp : a0 + b0 + 1 = 2 ^ w
    · rw [ite_eq_left hp]
      cases c
      · rw [ite_eq_right (by simp only [Bool.toNat_false]; omega)]
        simp
      · rw [ite_eq_left (by simp only [Bool.toNat_true]; omega)]
        simp
    · rw [ite_eq_right (by omega : ¬ 2 ^ w ≤ a0 + b0 + c.toNat), ite_eq_right hp]
      cases c <;> simp

/-- **The carry products over `widths` read the final carry** of `a + b + c`, beyond the sum
of the generate products. -/
private theorem carry_sum : ∀ (ws : List ℕ) (a b : ℕ) (c : Bool),
    (if 2 ^ ws.sum ≤ a % 2 ^ ws.sum + b % 2 ^ ws.sum + c.toNat then (1 : F128) else 0) =
      carrySum ws a b + (if c = true then propagateAll ws a b else 0)
  | [], a, b, c => by
    cases c <;> simp [carrySum, propagateAll, Nat.mod_one]
  | w :: rest, a, b, c => by
    rw [List.sum_cons, if_congr (carry_cons_iff w rest.sum a b c) rfl rfl,
      carry_sum rest (a / 2 ^ w) (b / 2 ^ w), carrySum_cons, propagateAll_cons]
    have hsplit := carry_out_split w (a % 2 ^ w) (b % 2 ^ w) c
      (propagateAll rest (a / 2 ^ w) (b / 2 ^ w))
    simp only [decide_eq_true_eq]
    rw [hsplit]
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- A sum over a filtered list is the full sum when the filtered-out terms are zero. -/
private theorem sum_filter_of_zero (q : ℕ → Bool) (f : ℕ → F128) :
    ∀ l : List ℕ, (∀ x ∈ l, q x = false → f x = 0) → ((l.filter q).map f).sum = (l.map f).sum
  | [], _ => rfl
  | x :: xs, h => by
    have ih := sum_filter_of_zero q f xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hx : q x = true
    · simp [hx, ih]
    · simp [hx, ih, h x (by simp) (by simpa using hx)]

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- **The head products of every port read $\mathrm{eq}(a_{\rm ram}, A + \ell)$.**

Take an honest base $A$ and a lane $\ell$. The head's sum of carry-path products is then the
equality weight of $A + \ell$ at the RAM point. Only the true carry path of $A + \ell$ can give
a nonzero product. Its product is that equality weight, which may itself be zero.

The lane premise matches the lane bits that the head reads. The width premise rules out a final
carry, since no carry path carries out of the last digit.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
theorem headProductsHonest (address : ℕ → F128) : layouts.HeadProductsHonest address := by
  intro π base lane hlane hwidth
  have hentry : ∀ (path : List Bool), layouts.headProduct address π base lane path =
      ∏ k : Fin (layouts.baseWidths π).length,
        suffixEntry address (layouts.baseWidths π) 0 base (lane % 2 ^ layouts.portLaneBits π) k
          (carryInto false path k) (path.getD k false) := by
    intro path
    refine Finset.prod_congr rfl fun k _ => ?_
    have hin : pathCarryIn path k = carryInto false path k := by
      rcases k with ⟨_ | k, _⟩ <;> rfl
    rw [hin]
    simp only [headEntry, suffixEntry, laneDigit, digitOf, Nat.zero_add]
    rfl
  rw [paths, headPaths, List.map_congr_left fun p _ => hentry p, Nat.mod_eq_of_lt hlane]
  simpa using suffix_sum address (layouts.portLaneBits π) (layouts.baseWidths π) 0 base lane
    false false (by simp) (by simpa using hlane) (by simpa using hwidth)

/-- **The carry products of every port read the final carry of $A + (n - 1)$.**

Take an honest base $A$ and a word count $n$ with $1 \le n \le 2^{w}$. The bound's sum of carry
products is one when $A + (n - 1)$ leaves the width $w$, and zero otherwise. At most one product
is one: the highest generating digit whose later digits all propagate.

The premises make the addend digits those of $n - 1$, and the base digits those of $A$.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bounds`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::carry_factors` -/
theorem carryProductsHonest : layouts.CarryProductsHonest := by
  intro π words base _ hwords hbase
  have hzero : ∀ u ∈ List.range (layouts.baseWidths π).length,
      (boundAddend (layouts.baseWidths π) words u != 0) = false →
        layouts.carryProduct π words base u = 0 := by
    intro u hu hq
    have hlt : u < (layouts.baseWidths π).length := List.mem_range.mp hu
    obtain ⟨m, hm⟩ : ∃ m, (layouts.baseWidths π).length - u = m + 1 := ⟨(layouts.baseWidths π).length - u - 1, by omega⟩
    have hdigit := Nat.mod_lt (base / 2 ^ digitStart (layouts.baseWidths π) u)
      (Nat.two_pow_pos (digitWidth (layouts.baseWidths π) u))
    simp only [bne_eq_false_iff_eq] at hq
    rw [carryProduct, hm, Finset.prod_range_succ']
    simp [carryRead, hq, digitOf, hdigit]
  rw [generators, boundGenerators, sum_filter_of_zero _ _ _ hzero]
  have hsum := carry_sum (layouts.baseWidths π) base (words - 1) false
  rw [Nat.mod_eq_of_lt hbase,
    Nat.mod_eq_of_lt (show words - 1 < 2 ^ (layouts.baseWidths π).sum by omega)] at hsum
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false, add_zero] at hsum
  rw [hsum]
  rfl

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
