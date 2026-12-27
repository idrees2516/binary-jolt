import BinaryJoltQed.Piop.Binary.Proofs.HighBoolean
import BinaryJoltQed.Piop.Straddle.Proofs.ValueCheck.Zippel

/-!
# The two sides of the high increment's identity

The Xgf128 record stage compares two values at the point $(r_{\mathrm{bit}}, r_5)$.

* The value stage's side is $\mathrm{IncHi}(p, r)$, the extension of the high increment table
  $H$ (`highExtension`, `incHi_of_pairOutputLanguage`).
* The record stage's side is $\sum_i P_i(r)\,W_i(p)$, with $P_i$ the pointer factor of record
  $i$ and $W_i$ its committed high word (`BinaryView.recordSide`).

When the digits name cycles, the record side is also the extension of a table: the committed
words scattered to their cycles (`BinaryView.scatteredHigh`). So both sides are multilinear:
each has degree at most one in each of the $n = 6 + t$ coordinates of the point. If the two
tables differ somewhere on the cube, the sides agree on at most $n |F|^{n-1}$ of the $|F|^n$
points (Schwartz-Zippel).

## Main definitions

* `BinaryView.recordSide`: the record stage's side as a function of the point.
* `BinaryView.scatteredHigh`: the committed high words scattered to the cycles they name.

## Main statements

* `card_mleAt_agree_le`: two extensions of different tables agree at few points.
* `BinaryView.recordSide_eq_highExtension`: the record side is the extension of the scattered
  table.
* `card_highExtension_agree_le`: the count for the joined point $(p, r)$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive (OracleBundle)
open Verifier.Transcript (F128)
open Protocol.EvalContext (mleAt)
open Integer.Bridge (wordBits)
open Records.PublicTiles (prefixSum)

section Extension

variable {n : ℕ}

/-- **The library's two equality weights agree in characteristic two.** At the Boolean vector
of `k`, the weight $\prod_i (1 + u_i + k_i)$ is $\prod_i (u_i \text{ or } 1 - u_i)$. -/
theorem eq_bits_eq_cubeWeight (u : Fin n → F128) (k : Fin (2 ^ n)) :
    Protocol.eq u (Protocol.bits k) = Integer.cubeWeight u k.val := by
  unfold Protocol.eq Protocol.bits Integer.cubeWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : k.val.testBit i.val
  · simp only [h, ↓reduceIte]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero, CharTwo.sub_eq_add]

/-- **A table read on ranks**: entry `k` below $2^n$, and zero past the end. -/
def tableOnRanks (f : Fin (2 ^ n) → F128) (k : ℕ) : F128 :=
  if h : k < 2 ^ n then f ⟨k, h⟩ else 0

/-- **An extension is a weighted sum over ranks.** This is the form the Schwartz-Zippel count
`Straddle.card_prefixSum_zero_le` reads. -/
theorem mleAt_eq_prefixSum (u : Fin n → F128) (f : Fin (2 ^ n) → F128) :
    mleAt u f = prefixSum u (tableOnRanks f) (2 ^ n) := by
  rw [prefixSum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eq_bits_eq_cubeWeight]
  simp only [tableOnRanks, k.isLt, ↓reduceDIte]
  rfl

/-- Extending a difference of tables subtracts their extensions. -/
theorem mleAt_sub (u : Fin n → F128) (f g : Fin (2 ^ n) → F128) :
    mleAt u (fun k => f k - g k) = mleAt u f - mleAt u g := by
  simp only [Protocol.EvalContext.mleAt, mul_sub, Finset.sum_sub_distrib]

/-- **Two extensions of different tables agree at few points.** If the tables `f` and `g`
differ at some vertex, their extensions agree on at most $n |F|^{n-1}$ of the $|F|^n$ points.

How to read it: the difference of the extensions is the extension of `f - g`. That is a nonzero
polynomial of degree at most one in each coordinate, so of total degree at most $n$. -/
theorem card_mleAt_agree_le {f g : Fin (2 ^ n) → F128} (h : ∃ k, f k ≠ g k) :
    (Finset.univ.filter fun x : Fin n → F128 => mleAt x f = mleAt x g).card ≤
      n * Fintype.card F128 ^ (n - 1) := by
  classical
  obtain ⟨k, hk⟩ := h
  have ne : ∃ k < 2 ^ n, tableOnRanks (fun j => f j - g j) k ≠ 0 :=
    ⟨k, k.isLt, by simp only [tableOnRanks, k.isLt, ↓reduceDIte]; exact sub_ne_zero.mpr hk⟩
  refine le_trans (Finset.card_le_card fun x hx => ?_) (Straddle.card_prefixSum_zero_le _ ne)
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← mleAt_eq_prefixSum, mleAt_sub, hx.2, sub_self]

/-- Extension commutes with summing a finite family of tables. -/
private theorem mleAt_sum {ι : Type} [Fintype ι] (u : Fin n → F128) (f : ι → Fin (2 ^ n) → F128) :
    mleAt u (fun k => ∑ i, f i k) = ∑ i, mleAt u (f i) := by
  simp only [Protocol.EvalContext.mleAt, Finset.mul_sum]
  exact Finset.sum_comm

/-- The extension of a table that is one value at one vertex and zero elsewhere. -/
private theorem mleAt_single (u : Fin n → F128) {c : ℕ} (hc : c < 2 ^ n) (v : F128) :
    mleAt u (fun j => if j.val = c then v else 0) = Integer.cubeWeight u c * v := by
  unfold Protocol.EvalContext.mleAt
  rw [Finset.sum_eq_single ⟨c, hc⟩ (fun j _ hj => by
    have hjc : j.val ≠ c := fun h => hj (Fin.ext h)
    simp only [hjc, ↓reduceIte, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    eq_bits_eq_cubeWeight]
  simp only [↓reduceIte]

end Extension

/-- **A high increment table read on joined ranks.** Rank $i + 64 j$ reads bit $i$ of cycle $j$,
and ranks past the table read zero. -/
def jointRanks {logT : ℕ} (high : Fin 64 → Fin (2 ^ logT) → F128) (k : ℕ) : F128 :=
  tableOnRanks (fun j => tableOnRanks (n := wordBits) (fun i => high i j) (k % 2 ^ wordBits))
    (k / 2 ^ wordBits)

/-- **The high extension is one extension at the joined point.** The point is $(p, r)$ with the
6 bit coordinates first, and the table is `jointRanks`. -/
theorem highExtension_eq_prefixSum {logT : ℕ} (high : Fin 64 → Fin (2 ^ logT) → F128)
    (p : Fin wordBits → F128) (r : Fin logT → F128) :
    highExtension high p r =
      prefixSum (Fin.append p r) (jointRanks high) (2 ^ (wordBits + logT)) := by
  rw [prefixSum, pow_add, Nat.mul_comm (2 ^ wordBits)]
  simp only [Finset.sum_range]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [highExtension, Protocol.EvalContext.mleAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < 2 ^ wordBits := i.isLt
  simp only [finProdFinEquiv_apply_val, Straddle.cubeWeight_append p r hi, jointRanks,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hi, Nat.zero_add,
    tableOnRanks, j.isLt, hi, ↓reduceDIte, eq_bits_eq_cubeWeight]
  unfold Integer.cubeWeight Records.PublicTiles.cubeWeight
  ring

/-- Extending a difference of high tables subtracts their extensions. -/
theorem highExtension_sub {logT : ℕ} (high other : Fin 64 → Fin (2 ^ logT) → F128)
    (p : Fin wordBits → F128) (r : Fin logT → F128) :
    highExtension (fun i j => high i j - other i j) p r =
      highExtension high p r - highExtension other p r := by
  simp only [highExtension, Protocol.EvalContext.mleAt, mul_sub, Finset.sum_sub_distrib]

/-- **The two sides agree at few joined points.** If two high tables differ at some bit and
cycle, their extensions agree on at most $n |F|^{n-1}$ of the $|F|^n$ points $(p, r)$, with
$n = 6 + t$.

How to read it: `high` is the value stage's table and `other` the record stage's
(`BinaryView.recordSide_eq_highExtension`). Both extensions are multilinear in all $n$
coordinates, so $n$ bounds the total degree of their difference.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem card_highExtension_agree_le {logT : ℕ} {high other : Fin 64 → Fin (2 ^ logT) → F128}
    (hne : ∃ i j, high i j ≠ other i j) :
    (Finset.univ.filter fun x : (Fin wordBits → F128) × (Fin logT → F128) =>
        highExtension high x.1 x.2 = highExtension other x.1 x.2).card ≤
      (wordBits + logT) * Fintype.card F128 ^ (wordBits + logT - 1) := by
  classical
  obtain ⟨i, j, hij⟩ := hne
  have hi : i.val < 2 ^ wordBits := i.isLt
  have ne : ∃ k < 2 ^ (wordBits + logT),
      jointRanks (fun i j => high i j - other i j) k ≠ 0 := by
    refine ⟨i.val + 2 ^ wordBits * j.val, ?_, ?_⟩
    · rw [pow_add, Nat.mul_comm (2 ^ wordBits) (2 ^ logT)]
      exact (finProdFinEquiv (j, (⟨i.val, hi⟩ : Fin (2 ^ wordBits)))).isLt
    · simp only [jointRanks, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hi, Nat.zero_add,
        tableOnRanks, j.isLt, hi, ↓reduceDIte]
      exact sub_ne_zero.mpr hij
  let join := Fin.appendEquiv (α := F128) wordBits logT
  refine le_trans (Finset.card_le_card_of_injOn join ?_ join.injective.injOn)
    (Straddle.card_prefixSum_zero_le _ ne)
  intro x hx
  have hx := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h := highExtension_eq_prefixSum (fun i j => high i j - other i j) x.1 x.2
  rw [highExtension_sub, hx, sub_self] at h
  exact h.symm

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O) (digits : DigitPointer O view.logT)

/-- **The record stage's side of the identity** at the point $(p, r)$: the committed high words
read at the bit point $p$ through each record's pointer factor at the cycle point $r$,
$\sum_i P_i(r)\,W_i(p)$.

How to read it: `HighCertified` says that the value stage's side `highExtension` equals this.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new` -/
def recordSide (data : O.Data) (p : Fin wordBits → F128) (r : Fin view.logT → F128) : F128 :=
  ∑ record : Fin (2 ^ view.logRecords),
    digits.digitProduct data r record * RecordReduction.bitWeight (view.committed data) p record

/-- **The record stage's claim is the identity of the two sides.** -/
theorem highCertified_iff {data : O.Data} {high : Fin 64 → Fin (2 ^ view.logT) → F128}
    {p : Fin wordBits → F128} {r : Fin view.logT → F128} :
    view.HighCertified digits data high p r ↔ highExtension high p r = view.recordSide digits data p r :=
  Iff.rfl

/-- **The committed high words scattered to their cycles.** Entry $(b, j)$ is the sum of bit $b$
of the committed high word of each record that names cycle $j$.

How to read it: `cycle i` is the cycle that record `i` names. Two records at one cycle add,
since Rust's write term has no live mask and no check of distinct cycles.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new` -/
def scatteredHigh (data : O.Data) (cycle : ℕ → ℕ) : Fin 64 → Fin (2 ^ view.logT) → F128 :=
  fun bit j => ∑ record : Fin (2 ^ view.logRecords),
    if j.val = cycle record then view.committed data record bit else 0

/-- A committed word read at the bit point is the extension of that word. -/
private theorem mleAt_committed (data : O.Data) (p : Fin wordBits → F128) (record : ℕ) :
    mleAt p (fun bit : Fin 64 => view.committed data record bit) =
      RecordReduction.bitWeight (view.committed data) p record := by
  unfold Protocol.EvalContext.mleAt RecordReduction.bitWeight
  exact Finset.sum_congr rfl fun bit _ => by rw [eq_bits_eq_cubeWeight]

/-- **The record side is the extension of the scattered table.** When the digits name the
cycles `cycle`, the record stage's side at $(p, r)$ is the extension of `scatteredHigh`. So it is
multilinear in all coordinates of the point, as the value stage's side is.

Why the premise is there: `hEncodes` makes each pointer factor $\mathrm{eq}(r, c_i)$
(`digitProduct_of_encodes`). Without it the factor need not be an equality weight.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
theorem recordSide_eq_highExtension {data : O.Data} {cycle : ℕ → ℕ}
    (hEncodes : digits.Encodes data view.logRecords cycle) (p : Fin wordBits → F128)
    (r : Fin view.logT → F128) :
    view.recordSide digits data p r = highExtension (view.scatteredHigh data cycle) p r := by
  have hColumn (j : Fin (2 ^ view.logT)) :
      mleAt p (fun bit => view.scatteredHigh data cycle bit j) =
        ∑ record : Fin (2 ^ view.logRecords), if j.val = cycle record then
          RecordReduction.bitWeight (view.committed data) p record else 0 := by
    simp only [scatteredHigh]
    rw [mleAt_sum]
    refine Finset.sum_congr rfl fun record _ => ?_
    split
    · exact view.mleAt_committed data p record
    · simp [Protocol.EvalContext.mleAt]
  simp only [highExtension, hColumn, mleAt_sum]
  refine Finset.sum_congr rfl fun record _ => ?_
  rw [mleAt_single r (hEncodes record record.isLt).1,
    digits.digitProduct_of_encodes data view.logRecords cycle hEncodes r record record.isLt]

end BinaryView

end BinaryJoltQed.Piop.Binary
