import BinaryJoltQed.Piop.Keccak.Link.OutputPoints
import BinaryJoltQed.Spec.Full.Epoch1.ListFacts

/-!
# Rust's output points are the points of `outputPointOf`

Rust derives each corner's bit point and record point from the output opening by a permutation of
coordinates. This module proves three facts about that derivation.

First, the permutation is a bijection on the `records + 11` coordinates. Second, it moves blocks
whole. The equality polynomial at the permuted point and permuted index equals the one at the
original point and index. Both equal the product of the record, lane and bit factors that a word
weight multiplies. Third, on an opening of the right length, Rust's computation succeeds and gives
the points of `outputPointOf`. Its lengths are 6 for the bit point and `records` for the record
point.

## Main statements

* `outputPermutation_length`, `outputPermutation_lt`, `outputPermutation_perm`: the permutation is
  a bijection on the coordinates.
* `eqIndex_append`, `eqIndex_permuted`: the equality polynomial splits by blocks, in either order.
* `permuteOutput_append`, `cornerOutputPoint_eq`: Rust's points on an opening of the right length.
* `cornerLog_le_low`: a partition's record coordinates are among the low coordinates.
* `cornerOutputPoint_outputPointOf`, `lanePoint_outputPointOf`: Rust computes `outputPointOf`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)

/-! ## The permutation is a bijection -/

/-- The permutation lists `records + 11` coordinates. -/
theorem outputPermutation_length (records : ℕ) :
    (outputPermutation records).length = records + 11 := by
  simp only [outputPermutation, List.length_append, List.length_range', List.length_range]
  omega

/-- **Every permutation entry is a coordinate of the local point.** So Rust's read of each entry
never fails after its length check. -/
theorem outputPermutation_lt (records : ℕ) : ∀ i ∈ outputPermutation records, i < records + 11 := by
  intro i hi
  simp only [outputPermutation, List.mem_append, List.mem_range', List.mem_range] at hi
  omega

/-- **The output permutation is a bijection on coordinates**: it lists each of the
`records + 11` coordinates exactly once. -/
theorem outputPermutation_perm (records : ℕ) :
    (outputPermutation records).Perm (List.range (records + 11)) := by
  have nodup : (outputPermutation records).Nodup := by
    refine List.Nodup.append (List.Nodup.append (List.nodup_range' 1) (List.nodup_range' 1) ?_)
      List.nodup_range ?_
    · exact List.disjoint_left.2 fun {_} ha hb => by
        rw [List.mem_range'_1] at ha hb
        omega
    · exact List.disjoint_left.2 fun {_} ha hb => by
        simp only [List.mem_append, List.mem_range'_1, List.mem_range] at ha hb
        omega
  refine (List.perm_ext_iff_of_nodup nodup List.nodup_range).2 fun i => ?_
  simp only [outputPermutation, List.mem_append, List.mem_range'_1, List.mem_range]
  constructor <;> intro h <;> omega

/-! ## The equality polynomial moves with the blocks -/

/-- **The equality polynomial splits over two blocks of coordinates.** At the point `x` followed
by `y`, the index with low part `i` and high part `j` gives the product of the two factors. -/
theorem eqIndex_append {m k : ℕ} (x : Fin m → F128) (y : Fin k → F128) (i j : ℕ)
    (hi : i < 2 ^ m) :
    eqIndex (Fin.append x y) (2 ^ m * j + i) = eqIndex x i * eqIndex y j := by
  unfold eqIndex
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp [Fin.append_left, Nat.testBit_two_pow_mul_add j hi, a.isLt]
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp [Fin.append_right, Nat.testBit_two_pow_mul_add j hi]

/-- **The permutation keeps the equality polynomial.** Rust's local point is (record, lane, bit)
and its permuted point is (bit, lane, record). At an index with record part `i`, lane part `L`
and bit part `b`, both points give the same equality value. It is the product of the record,
lane and bit factors that a word weight multiplies. -/
theorem eqIndex_permuted {r : ℕ} (record : Fin r → F128) (lane : Fin 5 → F128)
    (bit : Fin 6 → F128) (i L b : ℕ) (hi : i < 2 ^ r) (hL : L < 2 ^ 5) (hb : b < 2 ^ 6) :
    eqIndex (Fin.append (Fin.append bit lane) record) (2 ^ (6 + 5) * i + (2 ^ 6 * L + b)) =
      eqIndex (Fin.append (Fin.append record lane) bit) (2 ^ (r + 5) * b + (2 ^ r * L + i)) := by
  have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
  have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have inner : 2 ^ 6 * L + b < 2 ^ (6 + 5) := by
    rw [show (2 : ℕ) ^ (6 + 5) = 2048 by norm_num, h64]
    rw [h32] at hL
    rw [h64] at hb
    omega
  have inner' : 2 ^ r * L + i < 2 ^ (r + 5) := by
    rw [h32] at hL
    have hL' : L ≤ 31 := by omega
    rw [pow_add, h32]
    nlinarith [Nat.zero_le (2 ^ r)]
  rw [eqIndex_append _ _ _ _ inner, eqIndex_append _ _ _ _ hb,
    eqIndex_append _ _ _ _ inner', eqIndex_append _ _ _ _ hi]
  ring

/-! ## Rust's points on an opening of the right length -/

/-- Reading a list along `range' s n` gives its slice from `s` of length `n`. -/
theorem map_getD_range' (point : List F128) (s n : ℕ) (h : s + n ≤ point.length) :
    (List.range' s n).map (fun i => point.getD i 0) = (point.drop s).take n := by
  apply List.ext_getElem
  · simp
    omega
  · intro k h1 _
    have hk : s + k < point.length := by simp at h1; omega
    simp [List.getElem_range', List.getD_eq_getElem?_getD, hk]

/-- **Rust's permutation of a local point** (record, lane, bit) gives (bit, lane, record). -/
theorem permuteOutput_append {records : ℕ} (record lane bit : List F128)
    (hr : record.length = records) (hl : lane.length = 5) (hb : bit.length = 6) :
    permuteOutput records (record ++ lane ++ bit) = some (bit ++ lane ++ record) := by
  have hlen : (record ++ lane ++ bit).length = records + 11 := by
    simp only [List.length_append]
    omega
  rw [permuteOutput, ite_eq_left_of_eq_true _ _ (eq_true hlen), outputPermutation,
    List.range_eq_range', List.map_append,
    List.map_append, map_getD_range' (record ++ lane ++ bit) (records + 5) 6 (by omega),
    map_getD_range' (record ++ lane ++ bit) records 5 (by omega),
    map_getD_range' (record ++ lane ++ bit) 0 records (by omega)]
  have front : (record ++ lane).length = records + 5 := by simp only [List.length_append]; omega
  have e1 : (record ++ lane ++ bit).drop (records + 5) = bit := List.drop_left' front
  have e2 : (record ++ lane ++ bit).drop records = lane ++ bit := by
    rw [List.append_assoc]
    exact List.drop_left' hr
  have e3 : (record ++ lane ++ bit).take records = record := by
    rw [List.append_assoc]
    exact List.take_left' hr
  rw [e1, e2, List.drop_zero, e3, List.take_of_length_le (le_of_eq hb), List.take_left' hl]

/-- **Rust's bit and record points of a corner.** On an output opening with `nLog + 11`
coordinates and at most `nLog` record coordinates, Rust's computation succeeds. The bit point is
the last 6 coordinates and the record point the first `records`. -/
theorem cornerOutputPoint_eq (nLog records : ℕ) (h : records ≤ nLog)
    (opening : Fin (nLog + 11) → F128) :
    cornerOutputPoint nLog records (List.ofFn opening) =
      some (List.ofFn fun b : Fin 6 => opening ⟨nLog + 5 + b.val, by omega⟩,
        List.ofFn fun i : Fin records => opening ⟨i.val, by omega⟩) := by
  set record := List.ofFn fun i : Fin records => opening ⟨i.val, by omega⟩ with hrecord
  set lane := List.ofFn fun l : Fin 5 => opening ⟨nLog + l.val, by omega⟩ with hlane
  set bit := List.ofFn fun b : Fin 6 => opening ⟨nLog + 5 + b.val, by omega⟩ with hbit
  have hr : record.length = records := by rw [hrecord, List.length_ofFn]
  have hl : lane.length = 5 := by rw [hlane, List.length_ofFn]
  have hb : bit.length = 6 := by rw [hbit, List.length_ofFn]
  have take : (List.ofFn opening).take records = record := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_ofFn, hr]
      omega
    · intro k _ _
      simp only [hrecord, List.getElem_take, List.getElem_ofFn]
  have drop : (List.ofFn opening).drop nLog = lane ++ bit := by
    apply List.ext_getElem
    · rw [List.length_drop, List.length_ofFn, List.length_append, hl, hb]
      omega
    · intro k h1 _
      rw [List.length_drop, List.length_ofFn] at h1
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_append, hlane, hbit,
        List.length_ofFn]
      split_ifs <;> first | rfl | (congr 2; omega)
  have cond : records ≤ (List.ofFn opening).length ∧ nLog ≤ (List.ofFn opening).length := by
    rw [List.length_ofFn]
    omega
  have partition :
      partitionPoint nLog records (List.ofFn opening) = some (record ++ lane ++ bit) := by
    rw [partitionPoint, ite_eq_left_of_eq_true _ _ (eq_true cond), take, drop, List.append_assoc]
  have point : (bit ++ lane ++ record).length = records + 11 := by
    rw [List.length_append, List.length_append, hb, hl, hr]
    omega
  have long : 6 ≤ (bit ++ lane ++ record).length ∧ 11 ≤ (bit ++ lane ++ record).length := by
    rw [point]
    omega
  have front : (bit ++ lane).length = 11 := by rw [List.length_append, hb, hl]
  simp only [cornerOutputPoint, partition, Option.bind_some,
    permuteOutput_append record lane bit hr hl hb]
  rw [ite_eq_left_of_eq_true _ _ (eq_true long), List.append_assoc, List.take_left' hb,
    ← List.append_assoc,
    List.drop_left' front]

/-! ## The points of `outputPointOf` -/

/-- **A partition's record coordinates are among the low coordinates.** The joint exponent is
at least the partition coordinate plus the largest local exponent.
`crates/binary-jolt-arith/src/keccak.rs:82`, `KeccakNative::from_local_logs` -/
theorem cornerLog_le_low (keccak : KeccakShape) (c : Fin keccak.partitions.length) :
    cornerLog keccak c ≤ keccak.low := by
  have h : cornerLog keccak c ≤ (keccak.partitions.map (·.2.localLog)).foldr max 0 :=
    ListFacts.le_foldr_max (List.mem_map.2 ⟨keccak.partitions.get c, by simp, rfl⟩)
  unfold KeccakShape.low KeccakShape.instanceLog
  omega

/-- **Rust computes the output points of `outputPointOf`.** For every corner, Rust's bit point and
record point are those of `outputPointOf`, of lengths 6 and `cornerLog`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:478-485`, `Routing::finish` -/
theorem cornerOutputPoint_outputPointOf (keccak : KeccakShape)
    (opening : Fin (keccak.instanceLog + 11) → F128) (c : Fin keccak.partitions.length) :
    cornerOutputPoint keccak.instanceLog (cornerLog keccak c) (List.ofFn opening) =
      some (List.ofFn ((outputPointOf keccak opening).bit c),
        List.ofFn fun i : Fin (cornerLog keccak c) =>
          (outputPointOf keccak opening).record c i) := by
  have h := le_trans (cornerLog_le_low keccak c) (low_le_instanceLog keccak)
  rw [cornerOutputPoint_eq _ _ h, Option.some.injEq, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  congr 1
  funext i
  simp [outputPointOf, show i.val < keccak.instanceLog + 11 by omega]

/-- **Rust's lane point is the lane point of `outputPointOf`.**
`crates/binary-jolt-keccak-gkr/src/claims.rs:42`, `Claims::lane_point` -/
theorem lanePoint_outputPointOf (keccak : KeccakShape)
    (opening : Fin (keccak.instanceLog + 11) → F128) :
    lanePoint (List.ofFn opening) = List.ofFn (outputPointOf keccak opening).lane := by
  apply List.ext_getElem
  · simp only [lanePoint, List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro k _ _
    simp only [lanePoint, outputPointOf, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      List.length_ofFn, Nat.add_sub_cancel]

end BinaryJoltQed.Piop.Keccak.Link
