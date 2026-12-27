import BinaryJoltQed.Piop.Binary.Defs.SpanScales
import BinaryJoltQed.Piop.Binary.Proofs.CommittedPointer
import BinaryJoltQed.Spec.Full.Proofs.Registration
import BinaryJoltQed.Piop.Binary.Proofs.CapacityRanges

/-!
# The span scales and the suffix correction agree with the mass past the capacity

The verifier computes one scale per capacity span by walking the high coordinates of the record
point once. This file proves that the scales sum to $\sum_{i < B} \mathrm{eq}(\rho, i)$, so the
verifier's suffix mass $1 + \sum_k \sigma_k$ is the mass past the capacity.

The proof follows the walk. A span of $2^\ell$ ranks with prefix $\pi$ splits the remaining
ranks at bit $\ell$. The ranks with bit $\ell$ zero form the span itself, and their weights sum
to $\pi \cdot \prod_{\ell \le i < \mathrm{top}} (1 + \rho_i)$. The ranks with bit $\ell$ one are
the later spans, read with the new prefix.

The same walk gives the factor law of each rank. Rank $o_k + t$ of span $k$ has weight
$\sigma_k \cdot \mathrm{eq}(\rho_{<\ell_k}, t)$, so a read below the capacity is Rust's
span-by-span read.

## Main statements

* `sum_spanScales`: the span scales sum to the mass below the capacity.
* `cubeWeight_spanRank`: the factor law of each rank in a span.
* `sum_range_capacityRanges`, `sum_cubeWeight_mul_eq_spanSum`: a sum below the capacity splits
  by span, and a weighted read below the capacity is Rust's span-by-span read.
* `CommittedPointer.suffixMass_eq_verifierSuffixMass`: the verifier's suffix mass is the mass
  past the capacity.
* `domainHeight_eq_of_one_span`, `CommittedPointer.not_inSuffix_of_one_span`,
  `CommittedPointer.suffixMass_eq_zero_of_one_span`: a capacity of one span has no suffix.
* `CommittedPointer.suffixCorrection_eq`: the verifier skips the correction only where it is
  zero, so its correction is always $S \cdot W$.
-/

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)

/-- The equality weight of rank `r` on the first `top` coordinates, with Rust's factor
$1 + x_i$ for a zero bit. -/
private def lowWeight (x : ℕ → F128) (top r : ℕ) : F128 :=
  ∏ i ∈ Finset.range top, if r.testBit i then x i else 1 + x i

/-- A rank below $2^\ell$ has zero bits from bit $\ell$ up. -/
private theorem lowWeight_of_lt (x : ℕ → F128) {l top r : ℕ} (hl : l < top) (hr : r < 2 ^ l) :
    lowWeight x top r =
      lowWeight x l r * ((1 + x l) * ∏ i ∈ Finset.Ico (l + 1) top, (1 + x i)) := by
  have zero {i : ℕ} (hi : l ≤ i) : r.testBit i = false :=
    Nat.testBit_eq_false_of_lt (hr.trans_le (Nat.pow_le_pow_right two_pos hi))
  unfold lowWeight
  rw [← Finset.prod_range_mul_prod_Ico _ hl.le, Finset.prod_eq_prod_Ico_succ_bot hl]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => ?_))
  · simp [zero le_rfl]
  · simp [zero (Nat.le_of_succ_le (Finset.mem_Ico.mp hi).1)]

/-- The rank $2^\ell + r$, for $r < 2^\ell$, has bit $\ell$ set and zero bits above it. -/
private theorem lowWeight_two_pow_add (x : ℕ → F128) {l top r : ℕ} (hl : l < top)
    (hr : r < 2 ^ l) :
    lowWeight x top (2 ^ l + r) =
      lowWeight x l r * (x l * ∏ i ∈ Finset.Ico (l + 1) top, (1 + x i)) := by
  have zero {i : ℕ} (hi : l + 1 ≤ i) : (2 ^ l + r).testBit i = false := by
    refine Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos hi))
    rw [pow_succ]
    omega
  unfold lowWeight
  rw [← Finset.prod_range_mul_prod_Ico _ hl.le, Finset.prod_eq_prod_Ico_succ_bot hl]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
    (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => ?_))
  · rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hi)]
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]
  · simp [zero (Finset.mem_Ico.mp hi).1]

/-- The weights of the whole cube on the first `l` coordinates sum to one. -/
private theorem sum_lowWeight (x : ℕ → F128) (l : ℕ) :
    ∑ r ∈ Finset.range (2 ^ l), lowWeight x l r = 1 := by
  induction l with
  | zero => simp [lowWeight]
  | succ l ih =>
    have hl : l < l + 1 := Nat.lt_succ_self l
    rw [pow_succ, mul_two, Finset.sum_range_add,
      Finset.sum_congr rfl fun r hr => lowWeight_of_lt x hl (Finset.mem_range.mp hr),
      Finset.sum_congr rfl fun r hr => lowWeight_two_pow_add x hl (Finset.mem_range.mp hr),
      ← Finset.sum_mul, ← Finset.sum_mul, ih, Finset.Ico_self, Finset.prod_empty]
    rw [one_mul, one_mul, mul_one, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Spans with strictly decreasing exponents below `top` hold fewer than $2^{\mathrm{top}}$
ranks. -/
private theorem sum_two_pow_lt {logs : List ℕ} (sorted : logs.Pairwise (· > ·)) {top : ℕ}
    (below : ∀ l ∈ logs, l < top) : (logs.map (2 ^ ·)).sum < 2 ^ top := by
  induction logs generalizing top with
  | nil => exact Nat.two_pow_pos top
  | cons l rest ih =>
    rw [List.pairwise_cons] at sorted
    have hrest := ih sorted.2 fun m hm => sorted.1 m hm
    have hl := Nat.pow_le_pow_right two_pos (below l List.mem_cons_self)
    rw [List.map_cons, List.sum_cons]
    rw [pow_succ] at hl
    omega

/-- **The walk computes span masses.** From prefix $\pi$, with `top` coordinates unconsumed,
the scales of spans `logs` sum to $\pi$ times the weight of the ranks those spans hold. -/
private theorem sum_spanScalesFrom (x : ℕ → F128) :
    ∀ (logs : List ℕ) (top : ℕ) (pre : F128), logs.Pairwise (· > ·) → (∀ l ∈ logs, l < top) →
      (spanScalesFrom x logs top pre).sum =
        pre * ∑ r ∈ Finset.range (logs.map (2 ^ ·)).sum, lowWeight x top r
  | [], _, _, _, _ => by simp [spanScalesFrom]
  | l :: rest, top, pre, sorted, below => by
    rw [List.pairwise_cons] at sorted
    have hl : l < top := below l List.mem_cons_self
    have hrest : ∀ m ∈ rest, m < l := fun m hm => sorted.1 m hm
    have hbound := sum_two_pow_lt sorted.2 hrest
    simp only [spanScalesFrom, List.sum_cons, List.map_cons]
    rw [sum_spanScalesFrom x rest l _ sorted.2 hrest, Finset.sum_range_add,
      Finset.sum_congr rfl fun r hr => lowWeight_of_lt x hl (Finset.mem_range.mp hr),
      Finset.sum_congr rfl fun r hr =>
        lowWeight_two_pow_add x hl ((Finset.mem_range.mp hr).trans hbound),
      ← Finset.sum_mul, ← Finset.sum_mul, sum_lowWeight]
    ring

/-- The cube weight is the low weight of all `n` coordinates, since $1 - x = 1 + x$. -/
private theorem cubeWeight_eq_lowWeight {n : ℕ} (point : Fin n → F128) (r : ℕ) :
    cubeWeight point r = lowWeight (pointCoordinate point) n r := by
  unfold cubeWeight lowWeight
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [pointCoordinate, CharTwo.sub_eq_add]

/-- With two or more spans, every span is narrower than the logical cube: each holds fewer
than $B$ ranks, so its exponent is below $\lceil \log_2 B \rceil$. -/
private theorem capacitySpans_lt_clog2 {capacity : ℕ}
    (spans : (Full.capacitySpans capacity).length ≠ 1) :
    ∀ l ∈ Full.capacitySpans capacity, l < Full.clog2 capacity := by
  intro l hl
  have total := Full.capacitySpans_sum capacity
  rw [((List.perm_cons_erase hl).map (2 ^ ·)).sum_eq, List.map_cons, List.sum_cons] at total
  have hlen := List.length_erase_of_mem hl
  have hpos := List.length_pos_of_mem hl
  obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos (l := (Full.capacitySpans capacity).erase l)
    (by omega)
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := (2 ^ ·)) hm)
  have hm1 := Nat.two_pow_pos m
  rw [Full.clog2, Full.bitWidth_eq_size]
  exact Nat.lt_size.mpr (by omega)

/-- **A capacity of one span fills its logical cube**: $2^{\lceil \log_2 B \rceil} = B$.

How to read it: one span means one set bit, so the capacity is a power of two. -/
theorem domainHeight_eq_of_one_span {capacity : ℕ}
    (one : (Full.capacitySpans capacity).length = 1) : Full.domainHeight capacity = capacity := by
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp one
  have total := Full.capacitySpans_sum capacity
  rw [hk] at total
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at total
  rw [Full.domainHeight, Full.clog2_eq_clog, ← total, Nat.clog_pow 2 k one_lt_two]

/-- A positive capacity has at least one span. -/
private theorem capacitySpans_length_pos {capacity : ℕ} (hcapacity : 0 < capacity) :
    0 < (Full.capacitySpans capacity).length := by
  have total := Full.capacitySpans_sum capacity
  rcases spans : Full.capacitySpans capacity with _ | ⟨l, rest⟩
  · rw [spans] at total
    simp only [List.map_nil, List.sum_nil] at total
    omega
  · simp

/-- **The span scales sum to the mass below the capacity**:
$\sum_k \sigma_k = \sum_{i < B} \mathrm{eq}(\rho, i)$.

How to read it: `point` has $\lceil \log_2 B \rceil$ coordinates, as Rust requires. With one
span the capacity is $2^n$, its one scale is one, and the whole cube has mass one. Otherwise
the walk of `spanScalesFrom` covers the spans in order.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem sum_spanScales (capacity : ℕ) (point : Fin (Full.clog2 capacity) → F128) :
    (spanScales capacity point).sum =
      ∑ r ∈ Finset.range capacity, cubeWeight point r := by
  simp only [cubeWeight_eq_lowWeight]
  unfold spanScales
  split_ifs with one
  · rw [show Finset.range capacity = Finset.range (2 ^ Full.clog2 capacity) from
      congrArg _ (domainHeight_eq_of_one_span one).symm, sum_lowWeight]
    simp
  · rw [sum_spanScalesFrom _ _ _ _ (Full.capacitySpans_sorted capacity)
      (capacitySpans_lt_clog2 one), Full.capacitySpans_sum, one_mul]

/-- The walk gives one scale per span. -/
private theorem length_spanScalesFrom (x : ℕ → F128) :
    ∀ (logs : List ℕ) (top : ℕ) (pre : F128),
      (spanScalesFrom x logs top pre).length = logs.length
  | [], _, _ => rfl
  | l :: rest, top, pre => by
    simp only [spanScalesFrom, List.length_cons, length_spanScalesFrom x rest]

/-- **One scale per span**: the verifier counts the spans as its span scales.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::len` -/
theorem length_spanScales (capacity : ℕ) {n : ℕ} (point : Fin n → F128) :
    (spanScales capacity point).length = (Full.capacitySpans capacity).length := by
  unfold spanScales
  split_ifs with one
  · rw [one, List.length_singleton]
  · exact length_spanScalesFrom _ _ _ _

/-! ## The factor law of each rank -/

/-- Shifting the start of consecutive ranges shifts each range's start. -/
private theorem consecutiveRanges_shift (a : ℕ) :
    ∀ (es : List ℕ) (b : ℕ),
      consecutiveRanges (a + b) es = (consecutiveRanges b es).map fun p => (a + p.1, p.2)
  | [], _ => rfl
  | e :: es, b => by
    show (a + b, e) :: consecutiveRanges (a + b + 2 ^ e) es =
      (a + b, e) :: (consecutiveRanges (b + 2 ^ e) es).map fun p => (a + p.1, p.2)
    rw [Nat.add_assoc, consecutiveRanges_shift a es (b + 2 ^ e)]

/-- Consecutive ranges number as many as their exponents. -/
private theorem length_consecutiveRanges :
    ∀ (s : ℕ) (es : List ℕ), (consecutiveRanges s es).length = es.length
  | _, [] => rfl
  | s, e :: es => congrArg Nat.succ (length_consecutiveRanges (s + 2 ^ e) es)

/-- **The walk's factor law, rank by rank.** Pair each span's range with its scale. A rank
$o + t$ of the span starting at relative offset $o$, with exponent $\ell$, has weight $\pi$ times
its weight on the `top` coordinates equal to the scale times its weight on the first $\ell$. -/
private theorem rank_spanScalesFrom (x : ℕ → F128) :
    ∀ (logs : List ℕ) (top : ℕ) (pre : F128), logs.Pairwise (· > ·) → (∀ l ∈ logs, l < top) →
      ∀ p ∈ (consecutiveRanges 0 logs).zip (spanScalesFrom x logs top pre), ∀ t < 2 ^ p.1.2,
        pre * lowWeight x top (p.1.1 + t) = p.2 * lowWeight x p.1.2 t
  | [], _, _, _, _ => by
    intro p hp
    simp only [show consecutiveRanges 0 [] = [] from rfl, List.zip_nil_left, List.not_mem_nil] at hp
  | l :: rest, top, pre, sorted, below => by
    rw [List.pairwise_cons] at sorted
    have hl : l < top := below l List.mem_cons_self
    have hrest : ∀ m ∈ rest, m < l := fun m hm => sorted.1 m hm
    have hbound := sum_two_pow_lt sorted.2 hrest
    have shift := consecutiveRanges_shift (2 ^ l) rest 0
    rw [Nat.add_zero] at shift
    have ranges : consecutiveRanges 0 (l :: rest) = (0, l) :: consecutiveRanges (2 ^ l) rest := by
      show (0, l) :: consecutiveRanges (0 + 2 ^ l) rest = _
      rw [Nat.zero_add]
    rw [ranges, shift]
    simp only [spanScalesFrom, List.zip_cons_cons, List.zip_map_left, List.mem_cons,
      List.mem_map]
    rintro p (rfl | ⟨⟨q, σ⟩, hq, rfl⟩) t ht
    · simp only [Nat.zero_add] at ht ⊢
      rw [lowWeight_of_lt x hl ht]
      ring
    · dsimp only [Prod.map, id] at ht ⊢
      have cover := (consecutiveRanges_bounds rest 0 q (List.of_mem_zip hq).1).2
      have hr : q.1 + t < 2 ^ l := by omega
      have law : pre * (∏ i ∈ Finset.Ico (l + 1) top, (1 + x i)) * x l *
          lowWeight x l (q.1 + t) = σ * lowWeight x q.2 t :=
        rank_spanScalesFrom x rest l _ sorted.2 hrest (q, σ) hq t ht
      rw [Nat.add_assoc, lowWeight_two_pow_add x hl hr, ← law]
      ring

/-- Only the first `l` coordinates enter a weight on `l` coordinates. -/
private theorem lowWeight_restrict {n : ℕ} (point : Fin n → F128) (l r : ℕ) :
    lowWeight (pointCoordinate fun i : Fin l => pointCoordinate point i.val) l r =
      lowWeight (pointCoordinate point) l r := by
  unfold lowWeight
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [show pointCoordinate (fun j : Fin l => pointCoordinate point j.val) i =
      pointCoordinate point i from dite_eq_left (Finset.mem_range.mp hi)]

/-- The factor law for each paired range and scale of a capacity. -/
private theorem rank_of_mem_zip (capacity : ℕ) (point : Fin (Full.clog2 capacity) → F128) :
    ∀ p ∈ (Full.capacityRanges capacity).zip (spanScales capacity point), ∀ t < 2 ^ p.1.2,
      lowWeight (pointCoordinate point) (Full.clog2 capacity) (p.1.1 + t) =
        p.2 * lowWeight (pointCoordinate point) p.1.2 t := by
  intro p hp t ht
  by_cases one : (Full.capacitySpans capacity).length = 1
  · rw [spanScales, ite_eq_left one] at hp
    obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp one
    have hranges : Full.capacityRanges capacity = [(0, m)] :=
      ((capacityRanges_eq_consecutiveRanges capacity).trans
        (congrArg (consecutiveRanges 0) hm)).trans rfl
    rw [hranges] at hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
    subst hp
    have total := Full.capacitySpans_sum capacity
    rw [hm] at total
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at total
    have height : 2 ^ Full.clog2 capacity = 2 ^ m :=
      (domainHeight_eq_of_one_span one).trans total.symm
    simp only [Nat.zero_add, one_mul]
    exact congrArg (fun top => lowWeight (pointCoordinate point) top t)
      (Nat.pow_right_injective le_rfl height)
  · rw [spanScales, ite_eq_right one, capacityRanges_eq_consecutiveRanges] at hp
    have law := rank_spanScalesFrom (pointCoordinate point) _ _ 1
      (Full.capacitySpans_sorted capacity) (capacitySpans_lt_clog2 one) p hp t ht
    rwa [one_mul] at law

/-- The pair of range `k` and scale `k` is one of the paired ranges and scales. -/
private theorem mem_zip_getD {α β : Type} (as : List α) (bs : List β) (b : β) (k : ℕ)
    (hk : k < as.length) (hlen : as.length = bs.length) :
    (as[k], bs.getD k b) ∈ as.zip bs := by
  have hzip : k < (as.zip bs).length := by
    rw [List.length_zip, ← hlen, Nat.min_self]
    exact hk
  have mem := List.getElem_mem hzip
  rw [List.getElem_zip] at mem
  have hb : k < bs.length := hlen ▸ hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  exact mem

/-- **The factor law of one rank**: $\mathrm{eq}(\rho, o_k + t) = \sigma_k \cdot
\mathrm{eq}(\rho_{<\ell_k}, t)$ for each rank $t < 2^{\ell_k}$ of span $k$. Here $o_k$ is the
span's start, $\ell_k$ its exponent and $\sigma_k$ its scale.

How to read it: `Full.capacityRanges capacity` lists the spans' starts and exponents, widest
first. The right side's point is the first $\ell_k$ coordinates of `point`.

Why the premise: `point` has $\lceil \log_2 B \rceil$ coordinates, the length Rust requires.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem cubeWeight_spanRank (capacity : ℕ) (point : Fin (Full.clog2 capacity) → F128)
    (k : Fin (Full.capacityRanges capacity).length) {t : ℕ}
    (ht : t < 2 ^ (Full.capacityRanges capacity)[k].2) :
    cubeWeight point ((Full.capacityRanges capacity)[k].1 + t) =
      (spanScales capacity point).getD k.val 0 *
        cubeWeight (fun i : Fin (Full.capacityRanges capacity)[k].2 =>
          pointCoordinate point i.val) t := by
  rw [cubeWeight_eq_lowWeight, cubeWeight_eq_lowWeight, lowWeight_restrict]
  have hlen : (Full.capacityRanges capacity).length = (spanScales capacity point).length := by
    rw [length_spanScales, capacityRanges_eq_consecutiveRanges, length_consecutiveRanges]
  exact rank_of_mem_zip capacity point _ (mem_zip_getD _ _ (0 : F128) k.val k.isLt hlen) t ht

/-- Consecutive ranges split a sum over the ranks they hold. -/
private theorem sum_range_consecutiveRanges {M : Type} [AddCommMonoid M] (F : ℕ → M) :
    ∀ (es : List ℕ) (s : ℕ), ∑ r ∈ Finset.range (es.map (2 ^ ·)).sum, F (s + r) =
      ((consecutiveRanges s es).map fun p => ∑ t ∈ Finset.range (2 ^ p.2), F (p.1 + t)).sum
  | [], s => by simp [show consecutiveRanges s [] = [] from rfl]
  | e :: es, s => by
    rw [show consecutiveRanges s (e :: es) = (s, e) :: consecutiveRanges (s + 2 ^ e) es from rfl]
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_range_add, ← sum_range_consecutiveRanges F es (s + 2 ^ e)]
    simp only [Nat.add_assoc]

/-- **The spans split a sum over the ranks below the capacity**: each rank below $B$ lies in
exactly one span, so $\sum_{r < B} F(r) = \sum_k \sum_{t < 2^{\ell_k}} F(o_k + t)$.

How to read it: `Full.capacityRanges capacity` lists the spans' starts $o_k$ and exponents
$\ell_k$, widest first.
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
theorem sum_range_capacityRanges {M : Type} [AddCommMonoid M] (capacity : ℕ) (F : ℕ → M) :
    ∑ r ∈ Finset.range capacity, F r =
      ∑ k : Fin (Full.capacityRanges capacity).length,
        ∑ t ∈ Finset.range (2 ^ (Full.capacityRanges capacity)[k].2),
          F ((Full.capacityRanges capacity)[k].1 + t) := by
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem (Full.capacityRanges capacity)
    fun p => ∑ t ∈ Finset.range (2 ^ p.2), F (p.1 + t)).symm
  have total := sum_range_consecutiveRanges F (Full.capacitySpans capacity) 0
  rw [Full.capacitySpans_sum] at total
  simp only [Nat.zero_add] at total
  rw [capacityRanges_eq_consecutiveRanges]
  exact total

/-- **A weighted read below the capacity, span by span**: $\sum_{r < B} \mathrm{eq}(\rho, r)
f(r) = \sum_k \sigma_k \sum_{t < 2^{\ell_k}} \mathrm{eq}(\rho_{<\ell_k}, t) f(o_k + t)$.

How to read it: the left side is the abstract read of a table `f` below the capacity. The right
side is Rust's read: each span's table read on the low coordinates, scaled by its span scale.
The proof splits the ranks by span and applies `cubeWeight_spanRank` to each.

Why the premise: `point` has $\lceil \log_2 B \rceil$ coordinates, the length Rust requires.
`pieces.rs::RecordPieces::append` -/
theorem sum_cubeWeight_mul_eq_spanSum (capacity : ℕ) (point : Fin (Full.clog2 capacity) → F128)
    (f : ℕ → F128) :
    ∑ r ∈ Finset.range capacity, cubeWeight point r * f r =
      ∑ k : Fin (Full.capacityRanges capacity).length, (spanScales capacity point).getD k.val 0 *
        ∑ t ∈ Finset.range (2 ^ (Full.capacityRanges capacity)[k].2),
          cubeWeight (fun i : Fin (Full.capacityRanges capacity)[k].2 =>
            pointCoordinate point i.val) t * f ((Full.capacityRanges capacity)[k].1 + t) := by
  rw [sum_range_capacityRanges capacity]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [cubeWeight_spanRank capacity point k (Finset.mem_range.mp ht), mul_assoc]

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The verifier's suffix mass is the mass past the capacity**: $1 + \sum_k \sigma_k =
\sum_{B \le i < 2^n} \mathrm{eq}(\rho, i)$.

How to read it: `point` has $\lceil \log_2 B \rceil$ coordinates, as Rust requires. The proof
combines `suffixMass_eq_one_add` with `sum_spanScales`.
`pieces.rs::RecordPieces::suffix_mass` -/
theorem suffixMass_eq_verifierSuffixMass
    (point : Fin (Full.clog2 pointer.family.capacity) → F128) :
    pointer.suffixMass point = verifierSuffixMass pointer.family.capacity point := by
  rw [suffixMass_eq_one_add, verifierSuffixMass, sum_spanScales]

/-- **A capacity of one span has no public suffix**: no rank lies past the capacity inside the
logical cube.

How to read it: one span means the capacity is $2^n$, which fills the cube. -/
theorem not_inSuffix_of_one_span (one : (Full.capacitySpans pointer.family.capacity).length = 1)
    (record : ℕ) : ¬ pointer.InSuffix record := fun suffix => by
  have height := domainHeight_eq_of_one_span one
  unfold InSuffix at suffix
  omega

/-- **A capacity of one span has suffix mass zero**: the sum over ranks past the capacity is
empty. -/
theorem suffixMass_eq_zero_of_one_span
    (one : (Full.capacitySpans pointer.family.capacity).length = 1) {n : ℕ}
    (point : Fin n → F128) : pointer.suffixMass point = 0 := by
  unfold suffixMass
  rw [domainHeight_eq_of_one_span one, Finset.Ico_self, Finset.sum_empty]

/-- **Rust's guarded correction is the correction Lean always applies**: the verifier's
correction equals $S \cdot W$, with $S$ the mass past the capacity.

How to read it: with more than one span, the verifier's suffix mass is $S$
(`suffixMass_eq_verifierSuffixMass`). With one span, Rust skips the correction, and $S$ is zero
there (`suffixMass_eq_zero_of_one_span`). The capacity is positive, as `RecordPieces::new`
requires: it rejects a capacity of zero.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
theorem suffixCorrection_eq (hcapacity : 0 < pointer.family.capacity) (weight : ℕ → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128) :
    pointer.suffixCorrection weight point =
      pointer.suffixMass point * pointer.deadWeight weight := by
  unfold suffixCorrection
  rw [length_spanScales]
  split_ifs with many
  · rw [suffixMass_eq_verifierSuffixMass]
  · have one : (Full.capacitySpans pointer.family.capacity).length = 1 := by
      have := capacitySpans_length_pos hcapacity
      omega
    rw [pointer.suffixMass_eq_zero_of_one_span one, zero_mul]

end CommittedPointer

end BinaryJoltQed.Piop.Binary
