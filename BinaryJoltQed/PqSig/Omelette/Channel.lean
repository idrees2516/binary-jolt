/-
The channel theorem's first half, the Omelette paper's exact pairing-loss law (IACR
ePrint 2026/1102, the law under Figure 3, Section 4.4), in core Lean.

THE LAW. A column of `2m` positions halves by uniform random pairing into `m` pairs,
`r` of the positions marked before the pairing. `J`, the number of pairs whose two
positions are both marked — the pairs the channel loses — obeys exactly

  Pr[J = u] = C(m, u) * C(m-u, r-2u) * 2^(r-2u) / C(2m, r),

an out-of-range binomial meaning zero. The paper sets the stage's new radius
`r_j = r_{j-1} - loss_j`, `loss_j` the least integer with `Pr[J > loss_j] <= 2^-kappa`.

THE MODEL, made exact for the proof. The pairing is uniform and the marking is
fixed; by the two-sided symmetry of the uniform measure (any permutation of the
`2m` positions maps pairings to pairings and markings to markings), the same `J`-law
arises when the pairs are fixed — pair `i` owns rows `(i, false)` and `(i, true)` —
and the marking is drawn uniformly. A marking of `r` rows across `m` pairs is a
selection, a list of per-pair picks (`none`, `one false`, `one true`, `both`); the
rows of a selection sum, and the lost pairs are the `both` picks. `channelCount m r u`
is then literally the number of `r`-row selections losing exactly `u` pairs, and
`channelTotal m r` the number of `r`-row selections, `C(2m, r)` by `channel_total`.
The theorem `channel_count` is the law's numerator: among the `C(2m, r)` equally
likely markings, exactly `pairLaw m r u` lose `u` pairs — the uniform probability
is that count over the total, the paper's fraction, stated in the integer-exact
odds form.

The lane's Rust (round 1, `docs/reports/omelette-lane.md`) verified the same law
against brute-force enumeration over all markings and all perfect matchings; the two
`native_decide` checks at the end of this file replay that differential inside Lean:
the closed form against the brute count on the full grid `m <= 6`, and the
fixed-pair/random-marking model against the random-pairing model (fixed marking, all
perfect matchings) up to `m <= 4` — the double-counting identity that separates the
two models.

Core Lean only: hand-rolled binomials by Pascal's recursion, the counting on lists
over the picks. No `sorry`, no axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false

namespace BinaryJoltQed.PqSig.Omelette.Channel

/-! ### Binomial coefficients -/

/-- The binomial coefficient, Pascal's recursion; core Lean carries none. An
out-of-range coefficient is zero — the paper's convention. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

/-- An out-of-range coefficient is zero. -/
theorem choose_lt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [choose_succ_succ]
      have h1 : choose n k' = 0 := ih k' (by omega)
      have h2 : choose n (k' + 1) = 0 := ih (k' + 1) (by omega)
      rw [h1, h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ_succ, ih, choose_lt n (n + 1) (by omega)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [choose_succ_succ, choose_zero_right, choose_one]
    omega

/-! ### Counting over lists -/

theorem countP_flatMap_sum {α β : Type} (p : β → Bool) (f : α → List β) (l : List α) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

theorem countP_false {α : Type} (p : α → Bool) (l : List α) (h : ∀ a, p a = false) :
    l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, h a, ih]
    rfl

/-- The map transport: counting a predicate after a map counts the pulled-back
predicate. Every bridge below rides this one lemma. -/
theorem countP_map_congr {α β : Type} (q : β → Bool) (f : α → β) (p : α → Bool) (l : List α)
    (h : ∀ a, q (f a) = p a) : (l.map f).countP q = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons, h a, ih]

theorem add_sub_add_right (n m k : Nat) : n + k - (m + k) = n - m := by omega

theorem sub_add_one (m k : Nat) : m - (k + 1) = m - k - 1 := by omega

theorem sub_two_add (n m : Nat) : n + 1 - (2 * m + 2) = n - 2 * m - 1 := by omega

theorem add_one_sub_sub_one (n k : Nat) : n + 1 - k - 1 = n - k := by omega

/-! ### `Nat.beq` transports -/

theorem beq_shift (x y : Nat) : (x + 1 == y + 1) = (x == y) := by
  cases x <;> cases y <;> rfl

theorem beq_add_two (x y : Nat) : (x + 2 == y + 2) = (x == y) := by
  cases x <;> cases y <;> rfl

theorem beq_succ_zero (x : Nat) : (x + 1 == 0) = false := by cases x <;> rfl

theorem beq_two_zero (x : Nat) : (x + 2 == 0) = false := by cases x <;> rfl

theorem beq_two_one (x : Nat) : (x + 2 == 1) = false := by
  cases x with
  | zero => rfl
  | succ x' => exact beq_two_zero x'

/-! ### The channel: selections over pairs of rows -/

/-- One pair's contribution to the marking: no row, one of the two rows (which
side), or both rows. -/
inductive PairPick where
  | none : PairPick
  | one : Bool → PairPick
  | both : PairPick

def PairPick.rows : PairPick → Nat
  | none => 0
  | one _ => 1
  | both => 2

def PairPick.isBoth : PairPick → Bool
  | both => true
  | _ => false

/-- Every way one pair can contribute. -/
def PairPick.all : List PairPick :=
  [PairPick.none, PairPick.one false, PairPick.one true, PairPick.both]

/-- The marked rows of a selection over `m` pairs: the picks' contributions sum. -/
def rowsOf (s : List PairPick) : Nat := (s.map PairPick.rows).sum

/-- The pairs a selection loses: the picks that carry both rows. -/
def lost (s : List PairPick) : Nat := s.countP PairPick.isBoth

/-- All selections over `m` pairs, the markings of `2m` rows. -/
def allSelections : Nat → List (List PairPick)
  | 0 => [[]]
  | m + 1 => PairPick.all.flatMap fun p => (allSelections m).map fun s => p :: s

theorem rowsOf_cons (p : PairPick) (s : List PairPick) :
    rowsOf (p :: s) = PairPick.rows p + rowsOf s := by
  simp [rowsOf, List.map_cons, List.sum_cons]

theorem lost_none_cons (s : List PairPick) : lost (PairPick.none :: s) = lost s := by
  simp [lost, List.countP_cons, PairPick.isBoth]

theorem lost_one_cons (b : Bool) (s : List PairPick) : lost (PairPick.one b :: s) = lost s := by
  simp [lost, List.countP_cons, PairPick.isBoth]

theorem lost_both_cons (s : List PairPick) : lost (PairPick.both :: s) = lost s + 1 := by
  simp [lost, List.countP_cons, PairPick.isBoth]

theorem rows_none_succ (r : Nat) (s : List PairPick) :
    (rowsOf (PairPick.none :: s) == r) = (rowsOf s == r) := by
  have e : PairPick.rows PairPick.none = 0 := rfl
  rw [rowsOf_cons, e, Nat.zero_add]

theorem rows_one_succ (b : Bool) (r : Nat) (s : List PairPick) :
    (rowsOf (PairPick.one b :: s) == r + 1) = (rowsOf s == r) := by
  have e : PairPick.rows (PairPick.one b) = 1 := rfl
  rw [rowsOf_cons, e, Nat.add_comm]
  exact beq_shift (rowsOf s) r

theorem rows_both_succ (r : Nat) (s : List PairPick) :
    (rowsOf (PairPick.both :: s) == r + 2) = (rowsOf s == r) := by
  have e : PairPick.rows PairPick.both = 2 := rfl
  rw [rowsOf_cons, e, Nat.add_comm]
  exact beq_add_two (rowsOf s) r

theorem rows_one_zero (b : Bool) (s : List PairPick) :
    (rowsOf (PairPick.one b :: s) == 0) = false := by
  have e : PairPick.rows (PairPick.one b) = 1 := rfl
  rw [rowsOf_cons, e, Nat.add_comm]
  exact beq_succ_zero (rowsOf s)

theorem rows_both_zero (s : List PairPick) :
    (rowsOf (PairPick.both :: s) == 0) = false := by
  have e : PairPick.rows PairPick.both = 2 := rfl
  rw [rowsOf_cons, e, Nat.add_comm]
  exact beq_two_zero (rowsOf s)

theorem rows_both_one (s : List PairPick) :
    (rowsOf (PairPick.both :: s) == 1) = false := by
  have e : PairPick.rows PairPick.both = 2 := rfl
  rw [rowsOf_cons, e, Nat.add_comm]
  exact beq_two_one (rowsOf s)

/-- The selections over `m` pairs that mark exactly `r` rows and lose exactly `u`
pairs — the channel's event, as a raw count. -/
def channelCount (m r u : Nat) : Nat :=
  (allSelections m).countP fun s => (rowsOf s == r) && (lost s == u)

/-- The selections over `m` pairs that mark exactly `r` rows — the sample space. -/
def channelTotal (m r : Nat) : Nat :=
  (allSelections m).countP fun s => rowsOf s == r

/-! ### The contraction recursion -/

/-- Splitting one pair off the channel: the last pair contributes no row, one of
its two rows, or both. Each bridge below is one line of the paper's pairing law —
`none` leaves `(r, u)` alone, a one-row pick moves `r` down one, a `both` pick moves
`r` down two and `u` down one. Six constructor shapes, no truncated subtraction. -/

theorem channelCount_succ_zero_zero (m : Nat) :
    channelCount (m + 1) 0 0 = channelCount m 0 0 := by
  rw [channelCount, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == 0)) = channelCount m 0 0 :=
    countP_map_congr _ _ _ _ (fun s => by
      rw [rows_none_succ, lost_none_cons])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == 0)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by
      rw [rows_one_zero, lost_one_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == 0)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by
      rw [rows_one_zero, lost_one_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == 0)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by
      rw [rows_both_zero, lost_both_cons]; simp [beq_succ_zero])]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelCount_succ_zero_succ (m u : Nat) :
    channelCount (m + 1) 0 (u + 1) = channelCount m 0 (u + 1) := by
  rw [channelCount, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == u + 1)) = channelCount m 0 (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ, lost_none_cons])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == u + 1)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_one_zero, lost_one_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == u + 1)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_one_zero, lost_one_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => (rowsOf s == 0) && (lost s == u + 1)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_both_zero, lost_both_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelCount_succ_one_zero (m : Nat) :
    channelCount (m + 1) 1 0 = channelCount m 1 0 + 2 * channelCount m 0 0 := by
  rw [channelCount, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == 0)) = channelCount m 1 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ, lost_none_cons])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == 0)) = channelCount m 0 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == 0)) = channelCount m 0 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == 0)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_both_one, lost_both_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelCount_succ_one_succ (m u : Nat) :
    channelCount (m + 1) 1 (u + 1) = channelCount m 1 (u + 1) + 2 * channelCount m 0 (u + 1) := by
  rw [channelCount, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == u + 1)) = channelCount m 1 (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ, lost_none_cons])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == u + 1)) = channelCount m 0 (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == u + 1)) = channelCount m 0 (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => (rowsOf s == 1) && (lost s == u + 1)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_both_one, lost_both_cons]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelCount_succ_two_zero (m r : Nat) :
    channelCount (m + 1) (r + 2) 0
      = channelCount m (r + 2) 0 + 2 * channelCount m (r + 1) 0 := by
  rw [channelCount, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == 0)) = channelCount m (r + 2) 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ, lost_none_cons])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == 0)) = channelCount m (r + 1) 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == 0)) = channelCount m (r + 1) 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == 0)) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _
      (fun s => by rw [rows_both_succ, lost_both_cons, beq_succ_zero]; simp)]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelCount_succ_two_succ (m r u : Nat) :
    channelCount (m + 1) (r + 2) (u + 1)
      = channelCount m (r + 2) (u + 1) + 2 * channelCount m (r + 1) (u + 1)
        + channelCount m r u := by
  rw [channelCount, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == u + 1)) = channelCount m (r + 2) (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ, lost_none_cons])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == u + 1)) = channelCount m (r + 1) (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == u + 1)) = channelCount m (r + 1) (u + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ, lost_one_cons])
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => (rowsOf s == r + 2) && (lost s == u + 1)) = channelCount m r u :=
    countP_map_congr _ _ _ _ (fun s => by
      rw [rows_both_succ, lost_both_cons, beq_shift])
  rw [k1, k2, k3, k4]
  omega

/-! ### The pairing-loss law -/

/-- The paper's closed form for the count of `r`-row markings losing exactly `u`
pairs; the numerator of `Pr[J = u]`. An out-of-range binomial means zero, the
guard `2 * u <= r` the degenerate boundary. -/
def pairLaw (m r u : Nat) : Nat :=
  if 2 * u ≤ r then choose m u * choose (m - u) (r - 2 * u) * 2 ^ (r - 2 * u) else 0

theorem pairLaw_pos {m r u : Nat} (h : 2 * u ≤ r) :
    pairLaw m r u = choose m u * choose (m - u) (r - 2 * u) * 2 ^ (r - 2 * u) := ite_eq_left h

theorem pairLaw_neg {m r u : Nat} (h : ¬ 2 * u ≤ r) : pairLaw m r u = 0 := ite_eq_right h

/-- THE CHANNEL THEOREM, pairing-loss law: among the equally many `r`-row markings
of the `2m` rows — the `C(2m, r)` of `channel_total` — the number losing exactly
`u` pairs is `C(m, u) * C(m-u, r-2u) * 2^(r-2u)`, an out-of-range binomial zero.
The uniform probability `Pr[J = u]` is this count over `C(2m, r)`, the paper's
exact law; the stage's `loss_j` reads off the tail `Pr[J > loss_j]`. -/
theorem channel_count (m r u : Nat) : channelCount m r u = pairLaw m r u := by
  induction m generalizing r u with
  | zero =>
    simp only [channelCount, allSelections]
    cases r with
    | zero =>
      cases u with
      | zero => rfl
      | succ u' =>
        have hg : ¬ (2 * (u' + 1) ≤ 0) := by omega
        rw [pairLaw_neg hg]
        rfl
    | succ r' =>
      cases u with
      | zero =>
        have hg : 2 * 0 ≤ r' + 1 := by omega
        rw [pairLaw_pos hg]
        simp only [Nat.mul_succ, Nat.zero_add, Nat.sub_zero, choose_zero_right,
          choose_zero_succ, Nat.one_mul, Nat.mul_zero, Nat.zero_mul]
        rfl
      | succ u' =>
        by_cases hg : 2 * (u' + 1) ≤ r' + 1
        · rw [pairLaw_pos hg, choose_zero_succ, Nat.zero_mul, Nat.zero_mul]
          rfl
        · rw [pairLaw_neg hg]
          rfl
  | succ m ih =>
    cases r with
    | zero =>
      cases u with
      | zero =>
        rw [channelCount_succ_zero_zero, ih 0 0]
        have hg : 2 * 0 ≤ 0 := by omega
        rw [pairLaw_pos hg, pairLaw_pos hg]
        try simp [choose_zero_right, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      | succ u' =>
        rw [channelCount_succ_zero_succ, ih 0 (u' + 1)]
        have hg : ¬ (2 * (u' + 1) ≤ 0) := by omega
        rw [pairLaw_neg hg, pairLaw_neg hg]
    | succ r' =>
      cases r' with
      | zero =>
        cases u with
        | zero =>
          rw [channelCount_succ_one_zero, ih 1 0, ih 0 0]
          have hg : 2 * 0 ≤ 1 := by omega
          have hg0 : 2 * 0 ≤ 0 := by omega
          rw [pairLaw_pos hg, pairLaw_pos hg0, pairLaw_pos hg]
          simp only [Nat.mul_succ, Nat.zero_add, Nat.sub_zero, choose_zero_right,
            Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.zero_mul]
          rw [choose_one, choose_one]
          omega
        | succ u' =>
          rw [channelCount_succ_one_succ, ih 1 (u' + 1), ih 0 (u' + 1)]
          have hg1 : ¬ (2 * (u' + 1) ≤ 1) := by omega
          have hg0 : ¬ (2 * (u' + 1) ≤ 0) := by omega
          rw [pairLaw_neg hg1, pairLaw_neg hg0, pairLaw_neg hg1]
      | succ r'' =>
        have hrr : r'' + 1 + 1 = r'' + 2 := by omega
        rw [hrr]
        cases u with
        | zero =>
          rw [channelCount_succ_two_zero, ih (r'' + 2) 0, ih (r'' + 1) 0]
          have hg : 2 * 0 ≤ r'' + 2 := by omega
          have hg1 : 2 * 0 ≤ r'' + 1 := by omega
          rw [pairLaw_pos hg, pairLaw_pos hg1, pairLaw_pos hg]
          simp only [Nat.mul_zero, Nat.sub_zero, choose_zero_right, Nat.one_mul,
            Nat.mul_one]
          have e : r'' + 2 = r'' + 1 + 1 := by omega
          rw [e, choose_succ_succ]
          simp only [Nat.mul_add, Nat.add_mul, Nat.pow_succ, Nat.mul_assoc,
            Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one]
          omega
        | succ u' =>
          rw [channelCount_succ_two_succ, ih (r'' + 2) (u' + 1), ih (r'' + 1) (u' + 1),
            ih r'' u']
          by_cases hlt : 2 * u' < r''
          · -- 2u' < r'': the interior; Pascal twice
            have hg1 : 2 * (u' + 1) ≤ r'' + 2 := by omega
            have hg2 : 2 * (u' + 1) ≤ r'' + 1 := by omega
            have hg3 : 2 * u' ≤ r'' := by omega
            rw [pairLaw_pos hg1, pairLaw_pos hg2, pairLaw_pos hg3, pairLaw_pos hg1]
            have n1 : r'' + 2 - 2 * (u' + 1) = r'' - 2 * u' := by omega
            have n2 : r'' + 1 - 2 * (u' + 1) = r'' - 2 * u' - 1 := by omega
            have n3 : m - (u' + 1) = m - u' - 1 := by omega
            have n4 : (m + 1) - (u' + 1) = m - u' := by omega
            rw [n1, n2, n3, n4]
            by_cases hu : u' < m
            · -- the head has room: Pascal on both factors
              have hm : m - u' = (m - u' - 1) + 1 := by omega
              have hk : r'' - 2 * u' = (r'' - 2 * u' - 1) + 1 := by omega
              have hc1 : choose (m + 1) (u' + 1) = choose m u' + choose m (u' + 1) :=
                choose_succ_succ m u'
              have hc2 : choose (m - u') (r'' - 2 * u')
                  = choose (m - u' - 1) (r'' - 2 * u' - 1) + choose (m - u' - 1) (r'' - 2 * u') := by
                have eA : m - u' = (m - u' - 1) + 1 := by omega
                have eB : r'' - 2 * u' = (r'' - 2 * u' - 1) + 1 := by omega
                have e2 : choose (m - u' - 1) ((r'' - 2 * u' - 1) + 1)
                    = choose (m - u' - 1) (r'' - 2 * u') := by rw [← eB]
                have h0 : choose ((m - u' - 1) + 1) ((r'' - 2 * u' - 1) + 1)
                    = choose (m - u') (r'' - 2 * u') := by rw [← eA, ← eB]
                rw [← h0, choose_succ_succ, e2]
              have hp1 : 2 ^ (r'' - 2 * u') = 2 ^ (r'' - 2 * u' - 1) * 2 := by
                have e1 : r'' - 2 * u' = (r'' - 2 * u' - 1) + 1 := by omega
                exact (congrArg (fun x => 2 ^ x) e1).trans (Nat.pow_succ 2 (r'' - 2 * u' - 1))
              rw [hc1, hc2, hp1]
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
                Nat.mul_left_comm, Nat.mul_one]
              omega
            · -- u' >= m: the out-of-range half
              by_cases he : u' = m
              · -- u' = m: the second factors die (choose 0 k = 0 on k >= 1)
                have z1 : choose m (u' + 1) = 0 := choose_lt m (u' + 1) (by omega)
                have t3z : choose (m - u') (r'' - 2 * u') = 0 := by
                  have e0 : m - u' = 0 := by omega
                  have e1 : 0 < r'' - 2 * u' := by omega
                  rw [e0]
                  exact choose_lt 0 (r'' - 2 * u') e1
                rw [z1, t3z]
                simp
              · -- u' > m: every first factor dies
                have z1 : choose m u' = 0 := choose_lt m u' (by omega)
                have z2 : choose m (u' + 1) = 0 := choose_lt m (u' + 1) (by omega)
                have z3 : choose (m + 1) (u' + 1) = 0 := choose_lt (m + 1) (u' + 1) (by omega)
                rw [z1, z2, z3]
                simp
          · -- 2u' >= r'': the boundary or beyond
            by_cases hbe : r'' = 2 * u'
            · -- r'' = 2u': the boundary; the one-row pick is gone, Pascal once
              have hg1 : 2 * (u' + 1) ≤ r'' + 2 := by omega
              have hg3 : 2 * u' ≤ r'' := by omega
              have hg2 : ¬ (2 * (u' + 1) ≤ r'' + 1) := by omega
              have z1 : r'' + 2 - 2 * (u' + 1) = 0 := by omega
              have z2 : r'' - 2 * u' = 0 := by omega
              rw [pairLaw_pos hg1, pairLaw_neg hg2, pairLaw_pos hg3, pairLaw_pos hg1,
                z1, z2]
              simp only [choose_zero_right, Nat.pow_zero, Nat.mul_one,
                Nat.one_mul, Nat.mul_zero, Nat.zero_add]
              have hc1 : choose (m + 1) (u' + 1) = choose m u' + choose m (u' + 1) :=
                choose_succ_succ m u'
              rw [hc1]
              omega
            · -- r'' < 2u': every guard fails, both sides zero
              have hg1 : ¬ (2 * (u' + 1) ≤ r'' + 2) := by omega
              have hg2 : ¬ (2 * (u' + 1) ≤ r'' + 1) := by omega
              have hg3 : ¬ (2 * u' ≤ r'') := by omega
              rw [pairLaw_neg hg1, pairLaw_neg hg2, pairLaw_neg hg3, pairLaw_neg hg1]

/-! ### The sample space -/

theorem channelTotal_succ_zero (m : Nat) :
    channelTotal (m + 1) 0 = channelTotal m 0 := by
  rw [channelTotal, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => rowsOf s == 0) = channelTotal m 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => rowsOf s == 0) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_one_zero])]
    exact countP_false _ _ (fun _ => rfl)
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => rowsOf s == 0) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_one_zero])]
    exact countP_false _ _ (fun _ => rfl)
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => rowsOf s == 0) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_both_zero])]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelTotal_succ_one (m : Nat) :
    channelTotal (m + 1) 1 = channelTotal m 1 + 2 * channelTotal m 0 := by
  rw [channelTotal, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => rowsOf s == 1) = channelTotal m 1 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => rowsOf s == 1) = channelTotal m 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ])
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => rowsOf s == 1) = channelTotal m 0 :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ])
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => rowsOf s == 1) = 0 := by
    rw [countP_map_congr _ _ (fun _ => false) _ (fun s => by rw [rows_both_one])]
    exact countP_false _ _ (fun _ => rfl)
  rw [k1, k2, k3, k4]
  omega

theorem channelTotal_succ_two (m r : Nat) :
    channelTotal (m + 1) (r + 2)
      = channelTotal m (r + 2) + 2 * channelTotal m (r + 1) + channelTotal m r := by
  rw [channelTotal, allSelections, countP_flatMap_sum]
  simp only [PairPick.all, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have k1 : ((allSelections m).map fun s => PairPick.none :: s).countP
      (fun s => rowsOf s == r + 2) = channelTotal m (r + 2) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_none_succ])
  have k2 : ((allSelections m).map fun s => PairPick.one false :: s).countP
      (fun s => rowsOf s == r + 2) = channelTotal m (r + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ])
  have k3 : ((allSelections m).map fun s => PairPick.one true :: s).countP
      (fun s => rowsOf s == r + 2) = channelTotal m (r + 1) :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_one_succ])
  have k4 : ((allSelections m).map fun s => PairPick.both :: s).countP
      (fun s => rowsOf s == r + 2) = channelTotal m r :=
    countP_map_congr _ _ _ _ (fun s => by rw [rows_both_succ])
  rw [k1, k2, k3, k4]
  omega

/-- The channel's sample space: the `r`-row markings of the `2m` rows number
exactly `C(2m, r)` — the law's denominator. With `channel_count`, the uniform
probability `Pr[J = u] = pairLaw / channelTotal` is the paper's fraction, and the
law normalizes: summing `pairLaw` over `u` returns `C(2m, r)`. -/
theorem channel_total (m r : Nat) : channelTotal m r = choose (2 * m) r := by
  induction m generalizing r with
  | zero =>
    simp only [channelTotal, allSelections]
    cases r with
    | zero => rfl
    | succ r' =>
      rw [choose_zero_succ]
      rfl
  | succ m ih =>
    cases r with
    | zero =>
      rw [channelTotal_succ_zero, ih 0, choose_zero_right, choose_zero_right]
    | succ r' =>
      cases r' with
      | zero =>
        rw [channelTotal_succ_one, ih 1, ih 0, choose_zero_right, choose_one, choose_one]
        omega
      | succ r'' =>
        have hrr : r'' + 1 + 1 = r'' + 2 := by omega
        rw [hrr, channelTotal_succ_two, ih (r'' + 2), ih (r'' + 1), ih r'']
        have hC : choose (2 * (m + 1)) (r'' + 2)
            = choose (2 * m) (r'' + 2) + 2 * choose (2 * m) (r'' + 1) + choose (2 * m) r'' := by
          have e : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          have e2 : r'' + 2 = (r'' + 1) + 1 := by omega
          rw [e, e2, choose_succ_succ, choose_succ_succ, choose_succ_succ]
          omega
        rw [hC]

/-! ### The normalizing corollary -/

theorem lost_nil : lost [] = 0 := rfl

theorem rowsOf_nil : rowsOf [] = 0 := rfl

/-- Every `both` pick carries two rows, so twice the lost pairs never exceeds the
marked rows — the support bound the partition below reads. -/
theorem two_mul_lost_le (s : List PairPick) : 2 * lost s ≤ rowsOf s := by
  induction s with
  | nil => rw [lost_nil, rowsOf_nil]; omega
  | cons p s ih =>
    cases p with
    | none => rw [lost_none_cons, rowsOf_cons]; omega
    | one b => rw [lost_one_cons, rowsOf_cons]; omega
    | both =>
      rw [lost_both_cons, rowsOf_cons]
      have e : PairPick.rows PairPick.both = 2 := rfl
      rw [e]
      omega

/-- The beq tools the partition needs: only the diagonal is true. -/
theorem beq_self (x : Nat) : (x == x) = true := by
  induction x with
  | zero => rfl
  | succ x ih => rw [beq_shift, ih]

theorem beq_zero_succ (y : Nat) : (0 == y + 1) = false := by cases y <;> rfl

theorem eq_of_beq_true {x y : Nat} (h : (x == y) = true) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' => rw [beq_zero_succ] at h; exact Bool.noConfusion h
  | succ x ih =>
    cases y with
    | zero => rw [beq_succ_zero] at h; exact Bool.noConfusion h
    | succ y' => rw [beq_shift] at h; rw [ih h]

theorem beq_of_ne {x y : Nat} (h : x ≠ y) : (x == y) = false := by
  cases hb : (x == y) with
  | true => exact absurd (eq_of_beq_true hb) h
  | false => rfl

theorem ne_of_beq_false {x y : Nat} (h : (x == y) = false) : x ≠ y := by
  intro he
  rw [he, beq_self] at h
  exact Bool.noConfusion h

/-! ### Range sums -/

theorem sum_range_succ_last (n : Nat) (f : Nat → Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sum_range_add (n : Nat) (f g : Nat → Nat) :
    ((List.range n).map (fun i => f i + g i)).sum
      = ((List.range n).map f).sum + ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ_last, sum_range_succ_last, sum_range_succ_last, ih]
    omega

theorem sum_map_zero (n : Nat) : ((List.range n).map (fun _ => (0 : Nat))).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ_last, ih]

/-- The countP recursion in the clean shape the partition reads: one head
indicator plus the tail count. -/
theorem countP_cons_split {α : Type} (p : α → Bool) (a : α) (l : List α) :
    (a :: l).countP p = l.countP p + (if p a then 1 else 0) := by
  rw [List.countP_cons]

theorem sum_map_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i ∈ List.range n → f i = g i) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ_last, sum_range_succ_last]
    have hn : f n = g n := h n (List.mem_range.mpr (by omega))
    have him : ∀ i, i ∈ List.range n → f i = g i := by
      intro i hi
      have hi' := List.mem_range.mp hi
      exact h i (List.mem_range.mpr (by omega))
    have hsum := ih f g him
    omega

/-- The indicator sum: over `u ≤ n`, exactly one term of `[x == u]` fires, and it
fires only when `x ≤ n` — the partition's per-element reading. -/
theorem sum_indicator (x n : Nat) :
    ((List.range (n + 1)).map (fun u => if x == u then 1 else 0)).sum
      = if x ≤ n then 1 else 0 := by
  induction n with
  | zero => cases x <;> rfl
  | succ n ih =>
    rw [sum_range_succ_last, ih]
    cases hb : (x == n + 1) with
    | true =>
      have hx : x = n + 1 := Nat.eq_of_beq_eq_true hb
      have h1 : ¬ (x ≤ n) := by omega
      have h2 : x ≤ n + 1 := by omega
      rw [if_neg h1, if_pos h2]
      rfl
    | false =>
      have hne : x ≠ n + 1 := ne_of_beq_false hb
      by_cases hx : x ≤ n
      · rw [if_pos hx, if_pos (by omega : x ≤ n + 1)]
        rfl
      · rw [if_neg hx, if_neg (by omega : ¬ (x ≤ n + 1))]
        rfl

/-! ### The partition sum -/

/-- The partition: summing the count of `r`-row selections losing exactly `u`
pairs over every `u ≤ r` returns the whole `r`-row sample space — every
selection has exactly one lost-pair count, and that count is at most `r`. -/
theorem sum_countP_partition (l : List (List PairPick)) (r : Nat) :
    ((List.range (r + 1)).map
      (fun u => l.countP (fun s => (rowsOf s == r) && (lost s == u)))).sum
      = l.countP (fun s => rowsOf s == r) := by
  induction l with
  | nil =>
    simp only [List.countP_nil]
    exact sum_map_zero (r + 1)
  | cons s l ih =>
    have hR : (s :: l).countP (fun s' => rowsOf s' == r)
        = l.countP (fun s' => rowsOf s' == r) + (if rowsOf s == r then 1 else 0) :=
      countP_cons_split _ s l
    rw [hR]
    have hL : ((List.range (r + 1)).map
        (fun u => (s :: l).countP (fun s' => (rowsOf s' == r) && (lost s' == u)))).sum
        = ((List.range (r + 1)).map
            (fun u => l.countP (fun s' => (rowsOf s' == r) && (lost s' == u)))).sum
          + ((List.range (r + 1)).map
              (fun u => if (rowsOf s == r) && (lost s == u) then 1 else 0)).sum := by
      rw [sum_map_congr (r + 1)
        (fun u => (s :: l).countP (fun s' => (rowsOf s' == r) && (lost s' == u)))
        (fun u => l.countP (fun s' => (rowsOf s' == r) && (lost s' == u))
          + (if (rowsOf s == r) && (lost s == u) then 1 else 0))
        (fun u _ => countP_cons_split _ s l)]
      exact sum_range_add (r + 1) _ _
    rw [hL, ih]
    cases hb : (rowsOf s == r) with
    | false =>
      have hz : ((List.range (r + 1)).map
          (fun u => if false && (lost s == u) then 1 else 0)).sum
          = ((List.range (r + 1)).map (fun _ => (0 : Nat))).sum := by
        apply sum_map_congr (r + 1)
        intro u _
        rw [Bool.false_and]
        rfl
      rw [hz, sum_map_zero (r + 1)]
      have hf : (if false then 1 else 0) = 0 := rfl
      rw [hf]
    | true =>
      have hz : ((List.range (r + 1)).map
          (fun u => if true && (lost s == u) then 1 else 0)).sum
          = ((List.range (r + 1)).map (fun u => if lost s == u then 1 else 0)).sum := by
        apply sum_map_congr (r + 1)
        intro u _
        rw [Bool.true_and]
      rw [hz, sum_indicator (lost s) r]
      have hr : rowsOf s = r := Nat.eq_of_beq_eq_true hb
      have h2 := two_mul_lost_le s
      rw [if_pos (by omega : lost s ≤ r)]
      have hf : (if true then 1 else 0) = 1 := rfl
      rw [hf]

/-- THE NORMALIZING COROLLARY: the pairing-loss law is a complete distribution.
Summing the closed form over every `u ≤ r` returns exactly `C(2m, r)` — the law's
own denominator — so `Pr[J = u] = pairLaw m r u / C(2m, r)` really is a
distribution on `J`: the events `J = u` partition the whole `C(2m, r)`-sized
sample space, the counts their sum. Composed of the two proved halves: the law
(`channel_count`, each `u`-slice's count is the closed form) and the total
(`channel_total`, the denominator), stitched by the partition above. -/
theorem pairLaw_sum (m r : Nat) :
    ((List.range (r + 1)).map (fun u => pairLaw m r u)).sum = choose (2 * m) r := by
  rw [sum_map_congr (r + 1) (fun u => pairLaw m r u) (fun u => channelCount m r u)
      (fun u _ => (channel_count m r u).symm)]
  show ((List.range (r + 1)).map
    (fun u => (allSelections m).countP
      (fun s => (rowsOf s == r) && (lost s == u)))).sum = choose (2 * m) r
  rw [sum_countP_partition (allSelections m) r]
  exact channel_total m r

/-! ### The brute-force differentials -/

/-- The grid check: for every `m <= 6`, `r <= 2m`, `u <= r`, the proved law equals the
raw count. The kernel's `decide` over the whole grid is too slow per build, so the
check runs native, the Ternary lane's discipline. -/
def gridCheck : Bool :=
  (List.range 7).all fun m =>
    (List.range (2 * m + 1)).all fun r =>
      (List.range (r + 1)).all fun u =>
        channelCount m r u == pairLaw m r u

theorem grid_check : gridCheck = true := by native_decide

/-- All perfect matchings of the remaining positions — the pairing side of the
channel, `105` matchings at `m = 4`. The recursion pairs off the first position
with every other and recurses on the rest minus that partner, the remainder
shrinking by one each level. -/
def matchings : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | x :: rest => rest.flatMap fun y =>
      (matchings (rest.filter fun z => z != y)).map fun ms => (x, y) :: ms
termination_by l => l.length
decreasing_by
  simp_wf
  have h1 : (List.filter (fun x => x != y) rest).length ≤ rest.length :=
    List.length_filter_le _ rest
  omega

def allMatchings (m : Nat) : List (List (Nat × Nat)) := matchings (List.range (2 * m))

/-- The pairs a matching loses under the fixed marking `0..r-1`. -/
def pairingLoss (r : Nat) (ms : List (Nat × Nat)) : Nat :=
  ms.countP fun xy => (decide (xy.1 < r)) && (decide (xy.2 < r))

/-- The pairing-side count: matchings of the fixed marking losing exactly `u` pairs. -/
def pairingCount (m r u : Nat) : Nat :=
  (allMatchings m).countP fun ms => pairingLoss r ms == u

/-- The model differential, the paper's pairing as the lane's Rust tested it: the
fixed-pair/random-marking count against the fixed-marking/random-pairing count over
all perfect matchings, `m <= 4`. The identity is the double count —
`#matchings * #{markings : J = u} = C(2m, r) * #{matchings : J = u}` — so the two
uniform models give the same law. -/
def matchingsCheck : Bool :=
  ((allMatchings 4).length == 105) &&
    (List.range 5).all fun m =>
      (List.range (2 * m + 1)).all fun r =>
        (List.range (r + 1)).all fun u =>
          channelCount m r u * (allMatchings m).length
            == choose (2 * m) r * pairingCount m r u

theorem matchings_check : matchingsCheck = true := by native_decide

/-- The normalizing grid: the law sums to `C(2m, r)` over the full `m <= 6`
grid, every `r <= 2m` — the corollary's own differential, native as the others. -/
def normCheck : Bool :=
  (List.range 7).all fun m =>
    (List.range (2 * m + 1)).all fun r =>
      ((List.range (r + 1)).map (fun u => pairLaw m r u)).sum == choose (2 * m) r

theorem norm_check : normCheck = true := by native_decide

#eval (allMatchings 4).length
#eval channelCount 6 7 3
#eval pairLaw 6 7 3
#eval gridCheck
#eval matchingsCheck
#eval normCheck
#eval ((List.range 8).map (fun u => pairLaw 6 7 u)).sum
#eval choose 12 7

#print axioms BinaryJoltQed.PqSig.Omelette.Channel.channel_count
#print axioms BinaryJoltQed.PqSig.Omelette.Channel.channel_total
#print axioms BinaryJoltQed.PqSig.Omelette.Channel.pairLaw_sum
#print axioms BinaryJoltQed.PqSig.Omelette.Channel.grid_check
#print axioms BinaryJoltQed.PqSig.Omelette.Channel.matchings_check
#print axioms BinaryJoltQed.PqSig.Omelette.Channel.norm_check

end BinaryJoltQed.PqSig.Omelette.Channel
