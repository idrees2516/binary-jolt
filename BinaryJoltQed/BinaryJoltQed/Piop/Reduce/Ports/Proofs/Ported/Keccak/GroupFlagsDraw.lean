import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlags
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The draw of the Keccak link's group-flags check, as a soundness step

The `GroupFlags` member of the Keccak link claims that
$\sum_x \rho \cdot \mathrm{eq}(r, x) \cdot Fl_1(x) \cdot Fl_0(x)$ is zero. Here $\rho$ is the
link's prefix coefficient and $r$ the record point. A table with a row that sets both flags
passes only on a bad draw (`KeccakGroupFlagsMiss`). This file turns the count of bad draws
into a round-by-round soundness step.

The step draws the pair $(\rho, r)$ at once. Its state before the draw says that no row of the
cube sets both flags. After the draw the state is that statement or a bad draw. The price of
the draw is $(m + 1)/|F|$, with $m$ the number of record bits.

## Where Rust draws the pair

Rust does not draw the pair alone. The record point is `r_link`, drawn by the router's flag
link before the Keccak link starts. The Keccak link's parameter block is $\rho_0$, $\rho_1$, the
prefix coefficient, then for each cycle chunk its mirror coefficient, when the chunk needs one,
and its padding coefficient. So the prefix coefficient is its third entry.
`groupFlags_checked` models the two draws as one. The split form, which charges $m/|F|$ at the
record point and $1/|F|$ at the block, is `groupFlagsPoint_checked` with
`groupFlagsBlock_checked`.

## Main statements

* `prob_pair_eq_card`: a uniform pair hits a set with its share of the $|F|^{m+1}$ pairs.
* `prob_keccakGroupFlagsMiss_le`: a uniform pair is bad with probability at most
  $(m + 1)/|F|$.
* `groupFlags_checked`: the draw of the pair as a step of a soundness certificate.
* `groupFlagsPoint_checked`, `groupFlagsBlock_checked`: the same check charged at Rust's two
  draws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM
open BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)
open BinaryJoltQed.Records.PublicTiles (prefixSum)

/-- **A uniform pair lands in a set with that set's share of all pairs.** The pair is a field
element and a point of `m` coordinates, so there are $|F|^{m+1}$ pairs.

Read `Pr{let d ← $ᵗ α}[P d]` as the probability that a uniform `d` satisfies `P`. -/
theorem prob_pair_eq_card (m : ℕ) (P : F128 × (Fin m → F128) → Prop) [DecidablePred P] :
    Pr{let d ← $ᵗ (F128 × (Fin m → F128))}[P d] =
      ((Finset.univ.filter P).card : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ^ (m + 1) := by
  rw [SampleableType.prEvent_uniformSample]
  congr 1
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

/-- The field has at least one element, so its size is a nonzero extended real. -/
theorem fieldCard_ne_zero : (Fintype.card F128 : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **The count of bad pairs is at most $(m + 1) |F|^m$.** This turns the two counts of
`card_keccakGroupFlagsMiss_le` into one multiple of $|F|^m$. -/
theorem pairCount_le (m : ℕ) :
    Fintype.card F128 ^ m + Fintype.card F128 * (m * Fintype.card F128 ^ (m - 1)) ≤
      (m + 1) * Fintype.card F128 ^ m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact le_of_eq (by ring)

/-- **The share of roots of a nonzero extension is at most $m/|F|$**: at most
$m |F|^{m-1}$ of the $|F|^m$ points. -/
theorem pointPrice_le (m : ℕ) :
    ((m : ℝ≥0∞) * (Fintype.card F128 : ℝ≥0∞) ^ (m - 1)) / (Fintype.card F128 : ℝ≥0∞) ^ m ≤
      (m : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ', ENNReal.mul_div_mul_right _ _
      (pow_ne_zero _ fieldCard_ne_zero) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]

/-- **One entry of a uniform vector is zero with probability $1/|F|$.** The vector has `n`
entries and `i` is one of them. -/
theorem prob_coordinate_zero {n : ℕ} (i : Fin n) :
    Pr{let values ← $ᵗ (Fin n → F128)}[values i = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hset : (Finset.univ.filter fun v : Fin (n + 1) → F128 => v i = 0) =
      Fintype.piFinset fun j => if j = i then {0} else Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h j => ?_, fun h => by simpa using h i⟩
    split_ifs with hj
    · simp [hj, h]
    · exact Finset.mem_univ _
  have hcard : (Finset.univ.filter fun v : Fin (n + 1) → F128 => v i = 0).card =
      Fintype.card F128 ^ n := by
    rw [hset, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  rw [SampleableType.prEvent_uniformSample, hcard, Fintype.card_fun, Fintype.card_fin]
  push_cast
  refine le_of_eq ?_
  rw [pow_succ', ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl fieldCard_ne_zero)
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, ENNReal.inv_mul_cancel
    (pow_ne_zero _ fieldCard_ne_zero) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), mul_one]

/-- **The price of the group-flags draw**: $(m + 1)/|F|$ for a record cube of `m` bits. -/
def groupFlagsPrice (m : ℕ) : ℝ≥0∞ :=
  ((m + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)

/-- **A uniform pair is a bad draw of the group-flags check with probability at most
$(m + 1)/|F|$.** The count is `card_keccakGroupFlagsMiss_le`. -/
theorem prob_keccakGroupFlagsMiss_le (records : List KeccakPortRecord) (m : ℕ) :
    Pr{let d ← $ᵗ (F128 × (Fin m → F128))}[KeccakGroupFlagsMiss records m d.1 d.2] ≤
      groupFlagsPrice m := by
  classical
  rw [prob_pair_eq_card]
  have hcount : (Finset.univ.filter fun d : F128 × (Fin m → F128) =>
      KeccakGroupFlagsMiss records m d.1 d.2).card ≤ (m + 1) * Fintype.card F128 ^ m := by
    refine le_trans (by convert card_keccakGroupFlagsMiss_le records m) ?_
    exact pairCount_le m
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hcount) _).trans (le_of_eq ?_)
  unfold groupFlagsPrice
  push_cast
  rw [pow_succ', ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ fieldCard_ne_zero)
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]

/-- **The flags are clear on the cube**: no row below `2 ^ m` sets both flags. This is the state
that the group-flags check tests. -/
def KeccakFlagsClear (records : List KeccakPortRecord) (m : ℕ) : Prop :=
  ∀ k < 2 ^ m, keccakFlagProduct records k = 0

/-- **A zero sum means clear flags or a bad draw.** If some row sets both flags and the sum is
still zero, the draw is bad by definition. -/
theorem flagsClear_or_miss_of_sum {records : List KeccakPortRecord} {m : ℕ} {rho : F128}
    {r : Fin m → F128} (sum : keccakGroupFlagsSum records m rho r = 0) :
    KeccakFlagsClear records m ∨ KeccakGroupFlagsMiss records m rho r := by
  by_cases h : KeccakFlagsClear records m
  · exact .inl h
  · unfold KeccakFlagsClear at h
    push Not at h
    exact .inr ⟨h, sum⟩

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **The group-flags draw as a soundness step.** The verifier draws the pair $(\rho, r)$ and
continues with `k`. Suppose that each continuation is sound from a zero group-flags sum. Then
the whole script is sound from clear flags, at a price of $(m + 1)/|F|$ for the draw.

How to read it. `Checked s d state post err` says: if `state` is false, an accepting run whose
output satisfies `post` needs a bad draw, of total probability `err`. The draw's next state is
`KeccakFlagsClear` or a bad draw (`KeccakGroupFlagsMiss`).

Why each premise is there:
* `price`: the error at the draw covers the share of bad pairs.
* `branches`: the continuation tests the claim that the sum is zero. In Rust that is the
  sumcheck of the link's batch, followed by the check of the member's terminal.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
theorem groupFlags_checked (records : List KeccakPortRecord) (m : ℕ)
    {k : F128 × (Fin m → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (F128 × (Fin m → F128)) p)}
    (price : groupFlagsPrice m ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ c, Checked (k c) d (keccakGroupFlagsSum records m c.1 c.2 = 0) post
      (errChild oracleRoles err c)) :
    Checked (.challenge _ k) d (KeccakFlagsClear records m) post err := by
  refine Checked.draw
    (fun c => KeccakFlagsClear records m ∨ KeccakGroupFlagsMiss records m c.1 c.2)
    (fun bad => ?_) fun c => (branches c).weaken flagsClear_or_miss_of_sum fun _ _ h => h
  simp only [bad, false_or]
  exact (prob_keccakGroupFlagsMiss_le records m).trans price

/-! ## The same check at Rust's two draws -/

/-- **The flag product vanishes at the record point**: the extension of $Fl_1 \cdot Fl_0$ at
`r` is zero. Clear flags give this at every point. -/
def KeccakFlagsVanishAt (records : List KeccakPortRecord) (m : ℕ) (r : Fin m → F128) : Prop :=
  prefixSum r (keccakFlagProduct records) (2 ^ m) = 0

/-- **The record point as a soundness step.** The verifier draws the record point `r` and
continues with `k`. Suppose that each continuation is sound from a flag product that vanishes at
`r`. Then the whole script is sound from clear flags, at a price of $m/|F|$ for the draw.

Why each premise is there:
* `price`: the error at the draw covers the points where a nonzero extension vanishes
  (Schwartz–Zippel, `card_prefixSum_zero_le`).
* `branches`: the rest of the run, which must test the vanishing at `r`.

In Rust this draw is `r_link` of the router's flag link, before the Keccak link starts.

`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::draw_flag` -/
theorem groupFlagsPoint_checked (records : List KeccakPortRecord) (m : ℕ)
    {k : (Fin m → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin m → F128) p)}
    (price : (m : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ r, Checked (k r) d (KeccakFlagsVanishAt records m r) post
      (errChild oracleRoles err r)) :
    Checked (.challenge _ k) d (KeccakFlagsClear records m) post err := by
  classical
  refine Checked.draw (KeccakFlagsVanishAt records m) (fun bad => ?_) branches
  unfold KeccakFlagsClear at bad
  push Not at bad
  refine le_trans ?_ price
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fun, Fintype.card_fin]
  have hcount : (Finset.univ.filter fun x : Fin m → F128 =>
      KeccakFlagsVanishAt records m x).card ≤ m * Fintype.card F128 ^ (m - 1) := by
    convert BinaryJoltQed.Piop.Straddle.card_prefixSum_zero_le (keccakFlagProduct records) bad
    exact Iff.rfl
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hcount) _).trans ?_
  push_cast
  exact pointPrice_le m

/-- **The Keccak link's parameter block as a soundness step for the group-flags check.** The
record point `r` is already fixed. The verifier draws the block `values` of `n` field elements
and continues with `k`. The prefix coefficient is entry `i` of the block. Suppose that each
continuation is sound from a zero group-flags sum. Then the whole script is sound from a flag
product that vanishes at `r`, at a price of $1/|F|$ for the block.

Why each premise is there:
* `price`: the error at the draw covers a zero prefix coefficient.
* `branches`: the continuation tests the claim that the sum is zero, as in `groupFlags_checked`.

In Rust the block is $\rho_0$, $\rho_1$, the prefix, then each cycle chunk's mirror coefficient,
when the chunk needs one, and its padding coefficient. So `i` is `2`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
theorem groupFlagsBlock_checked (records : List KeccakPortRecord) (m : ℕ) (r : Fin m → F128)
    {n : ℕ} (i : Fin n)
    {k : (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)}
    (price : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ values, Checked (k values) d
      (keccakGroupFlagsSum records m (values i) r = 0) post (errChild oracleRoles err values)) :
    Checked (.challenge _ k) d (KeccakFlagsVanishAt records m r) post err := by
  classical
  refine Checked.draw (fun values => KeccakFlagsVanishAt records m r ∨ values i = 0)
    (fun bad => ?_) fun values => (branches values).weaken (fun sum => ?_) fun _ _ h => h
  · simp only [bad, false_or]
    exact (prob_coordinate_zero i).trans price
  · rcases mul_eq_zero.mp sum with h | h
    · exact .inr h
    · exact .inl h

end BinaryJoltQed.Piop.Reduce.Ports.Ported
