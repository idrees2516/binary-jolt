import BinaryJoltQed.Exec.SparseIo
import BinaryJoltQed.Piop.KeyLink.Defs
import BinaryJoltQed.Records.PublicTiles.Proofs.Rank

/-!
# Rankwise agreement and coverage parity of the key link

Reading the key link at the Boolean point of a live rank isolates that rank: the trace side is
the key at the rank's cycle and the record side is the rank's key. At the coefficient pairs
$(1, 0)$ and $(0, 1)$ this compares the codes and the addresses separately. For a decoded table
the kind coefficient alone also forces the record's cycle into the trace, because every class
has a nonzero kind code, and the address coefficient compares the lifted addresses at every bit
point, which separates the 64-bit words.

In characteristic two the coverage identity fixes the parity of the number of live records at
each cycle to the straddle bit.

## Main results

* `cubeWeight_rankPoint`: the equality weight at a Boolean point is the indicator of its rank.
* `keyLink_agrees`: the key link at every draw gives rankwise agreement.
* `tableKey_agrees`: the same for a decoded table, in terms of the trace's key words.
* `coverage_parity`, `covered_of_straddling`: what the coverage identity says per cycle.
-/

namespace BinaryJoltQed.Piop.KeyLink

open scoped BigOperators
open BinaryJoltQed.Bytecode
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family Table kindCodeField kindCode boolF)
open BinaryJoltQed.Verifier.Transcript (F128)

section Ring

variable {F : Type} [CommRing F]

/-- The equality weight at the Boolean point of rank `g` is the indicator of `g` on the cube. -/
theorem cubeWeight_rankPoint {m g h : ℕ} (hg : g < 2 ^ m) (hh : h < 2 ^ m) :
    cubeWeight (rankPoint m g : Fin m → F) h = if g = h then 1 else 0 := by
  unfold cubeWeight
  split
  · subst h
    apply Finset.prod_eq_one
    intro k _
    cases bit : g.testBit k <;> simp [rankPoint, bit]
  · rename_i ne
    have different : ∃ k : Fin m, g.testBit k ≠ h.testBit k := by
      by_contra! same
      apply ne
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < m
      · exact same ⟨i, hi⟩
      · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow (hg.trans_le le), Nat.testBit_lt_two_pow (hh.trans_le le)]
    obtain ⟨k, hk⟩ := different
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    cases a : g.testBit k <;> cases b : h.testBit k <;> simp [rankPoint, a, b] at hk ⊢

/-- Reading the live ranks against a Boolean rank point picks out that rank. -/
theorem sum_rankPoint {T : RecordTable} {g : ℕ} (fits : T.live ≤ 2 ^ T.logRecords)
    (hg : g < T.live) (f : ℕ → F) :
    ∑ h ∈ Finset.range T.live, cubeWeight (rankPoint T.logRecords g) h * f h = f g := by
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_range.mpr hg)]
  · rw [cubeWeight_rankPoint (hg.trans_le fits) (hg.trans_le fits), ite_eq_left rfl, one_mul]
  · intro h hh ne
    rw [cubeWeight_rankPoint (hg.trans_le fits) ((Finset.mem_range.mp hh).trans_le fits),
      ite_eq_right (Ne.symm ne), zero_mul]

/-- At a live Boolean rank the trace contributes just the named cycle, or zero if it is outside
the trace. -/
theorem keyLinkAt_rankPoint {logT g : ℕ} {T : RecordTable}
    {traceCode traceAddress recordCode recordAddress : ℕ → F} {α : KeyCoefficients F}
    (fits : T.live ≤ 2 ^ T.logRecords) (hg : g < T.live)
    (link : KeyLinkAt logT T traceCode traceAddress recordCode recordAddress α
      (rankPoint T.logRecords g)) :
    (if T.pointer g < 2 ^ logT then
        α.combine (traceCode (T.pointer g)) (traceAddress (T.pointer g))
      else 0) = α.combine (recordCode g) (recordAddress g) := by
  have pushed (j : ℕ) :
      pushWeight T (cubeWeight (rankPoint T.logRecords g)) j =
        if T.pointer g = j then (1 : F) else 0 := by
    simpa only [pushWeight, RecordTable.push, mul_ite, mul_one, mul_zero] using
      sum_rankPoint fits hg (fun h => if T.pointer h = j then (1 : F) else 0)
  simpa only [KeyLinkAt, keyCycleSum, keyRecordSum, sum_rankPoint fits hg, pushed, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range] using link

/-- **Rankwise agreement.** If the key link holds at every coefficient pair and record point,
then the trace code and address at each live record's cycle are the record's. -/
theorem keyLink_agrees (logT : ℕ) (T : RecordTable)
    {traceCode traceAddress recordCode recordAddress : ℕ → F}
    (inside : ∀ g < T.live, T.pointer g < 2 ^ logT) (fits : T.live ≤ 2 ^ T.logRecords)
    (identity : ∀ α u, KeyLinkAt logT T traceCode traceAddress recordCode recordAddress α u) :
    ∀ g < T.live,
      traceCode (T.pointer g) = recordCode g ∧ traceAddress (T.pointer g) = recordAddress g := by
  intro g hg
  have atRank (αK αA : F) :=
    keyLinkAt_rankPoint fits hg (identity ⟨αK, αA⟩ (rankPoint T.logRecords g))
  constructor
  · simpa [inside g hg, KeyCoefficients.combine] using atRank 1 0
  · simpa [inside g hg, KeyCoefficients.combine] using atRank 0 1

/-- **Coverage parity.** In characteristic two, the coverage identity makes the number of live
records at each cycle odd exactly when the cycle straddles. -/
theorem coverage_parity {F : Type} [Field F] (two : ∀ x : F, x + x = 0) {logT : ℕ}
    {straddling : ℕ → Bool} {tables : List RecordTable}
    (covers : CoverageHolds F logT straddling tables) :
    ∀ j < 2 ^ logT, (tables.map fun T => coverCount T j).sum % 2 = (straddling j).toNat := by
  intro j hj
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, two])
  have counts : (tables.map fun T => countTable T j).sum = (boolF (straddling j) : F) :=
    add_left_cancel ((covers j hj).trans (two _).symm)
  have bit : (boolF (straddling j) : F) = (straddling j).toNat := by
    cases straddling j <;> simp [boolF]
  have cast : ((tables.map fun T => coverCount T j).sum : F) = (straddling j).toNat := by
    simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, coverCount,
      countTable, pushWeight, RecordTable.push, Finset.sum_boole] using counts.trans bit
  exact ((CharP.cast_eq_iff_mod_eq F 2).mp cast).trans
    (Nat.mod_eq_of_lt (by cases straddling j <;> decide))

/-- **Class coverage.** In characteristic two, every straddling cycle is the cycle of some live
record of some family. -/
theorem covered_of_straddling {F : Type} [Field F] (two : ∀ x : F, x + x = 0) {logT : ℕ}
    {straddling : ℕ → Bool} {tables : List RecordTable}
    (covers : CoverageHolds F logT straddling tables) {j : ℕ} (hj : j < 2 ^ logT)
    (straddles : straddling j = true) :
    ∃ T ∈ tables, ∃ g < T.live, T.pointer g = j := by
  have parity := coverage_parity two covers j hj
  by_contra missing
  have zero : (tables.map fun T => coverCount T j).sum = 0 := by
    apply List.sum_eq_zero
    rw [List.forall_mem_map]
    intro T hT
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr fun {g} hg eq =>
      missing ⟨T, hT, g, Finset.mem_range.mp hg, eq⟩
  simp [zero, straddles] at parity

end Ring

/-! ## The key link of a decoded table -/

variable {family : Family}

/-- The catalogue assigns distinct nonzero codes to the kinds of the two families: a code read
from a cycle that matches the code of a family kind names that kind.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::kind_projection` -/
theorem decode_kindCode {kind : AccessKind} (hKind : kind ∈ family.kinds)
    (actual : Option AccessKind)
    (hCode : (match actual with | some k => kindCodeField k | none => 0) = kindCodeField kind) :
    actual = some kind := by
  have hBits := congrArg BF128Ghash.equivBitVec hCode
  let read := fun bits : BitVec 128 =>
    (none :: (Family.load.kinds ++ Family.store.kinds).map some)[bits.toNat]?.join
  have hRead : read (BitVec.ofNat 128 (kindCode kind)) = some kind := by
    unfold read
    cases family <;> cases kind <;> first
    | decide
    | simp [Family.kinds] at hKind
  cases actual with
  | none =>
    change BF128Ghash.equivBitVec 0 =
      BF128Ghash.equivBitVec (BF128Ghash.equivBitVec.symm _) at hBits
    rw [Equiv.apply_symm_apply] at hBits
    exact (congrArg read hBits).trans hRead
  | some k =>
    have hEqual := BF128Ghash.equivBitVec.symm.injective
      (show kindCodeField k = kindCodeField kind from hCode)
    have hActual : read (BitVec.ofNat 128 (kindCode k)) = some k ∨
        read (BitVec.ofNat 128 (kindCode k)) = none := by
      unfold read
      cases k <;> decide
    rw [hEqual, hRead] at hActual
    exact hActual.elim Eq.symm (fun h => nomatch h)

/-- XOR with the three low offset bits adds them to an aligned address. -/
theorem ofNat_xor_offset (word offset : ℕ) (hOffset : offset < 8) :
    BitVec.ofNat 64 (8 * word) ^^^ BitVec.ofNat 64 offset =
      BitVec.ofNat 64 (8 * word + offset) := by
  have hNat : (8 * word) ^^^ offset = 8 * word + offset := by
    have hDiv := Nat.xor_div_two_pow (a := 8 * word) (b := offset) (n := 3)
    have hMod := Nat.xor_mod_two_pow (a := 8 * word) (b := offset) (n := 3)
    rw [Nat.div_eq_of_lt hOffset, Nat.xor_zero] at hDiv
    rw [Nat.mul_mod_right, Nat.zero_xor, Nat.mod_eq_of_lt hOffset] at hMod
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.xor_mod_two_pow, hNat]

/-- Reading all Boolean bit positions separates 64-bit words. -/
theorem lift_injective {a b : BitVec 64}
    (h : ∀ p : Fin 6 → F128, lift a p = lift b p) : a = b := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  specialize h (Protocol.bits (⟨i, hi⟩ : Fin 64))
  rw [Protocol.lift_bits, Protocol.lift_bits] at h
  change (if a.getLsbD i then (1 : F128) else 0) = (if b.getLsbD i then 1 else 0) at h
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-- Word lifting turns the XOR of two 64-bit words into field addition. -/
theorem lift_xor_eq_add (a b : BitVec 64) (p : Fin 6 → F128) :
    lift (a ^^^ b) p = lift a p + lift b p :=
  Exec.lift_xor ⟨a⟩ ⟨b⟩ p

/-- A catalogue pair has a kind from its family and an offset within the first word. -/
theorem pair_kind_offset {pair : StraddlePair} (member : pair ∈ family.pairs) :
    pair.kind ∈ family.kinds ∧ pair.offset < 8 := by
  simp only [Family.pairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range] at member
  obtain ⟨_, hk, _, ⟨ho, _⟩, rfl⟩ := member
  exact ⟨hk, ho⟩

/-- **The pair link.** If a valid table's key link holds at every coefficient pair, bit point
and record point, then every live record points inside the trace, and its cycle carries the
kind code of the record's class and the relative address $8A + o$ of its base word and offset. -/
theorem tableKey_agrees (logT : ℕ) (table : Table family) (valid : table.Valid)
    (cycles : ℕ → KeyCycle) (identity : ∀ α b u, TableKeyLinkAt logT table cycles α b u) :
    ∀ g < table.census.live, (table.row g).cycle < 2 ^ logT ∧
      ∀ pair, table.pairAt g = some pair →
        KeyAgrees (cycles (table.row g).cycle) pair (table.row g).baseWord := by
  intro g hg
  obtain ⟨⟨h, i⟩, unrank⟩ :=
    Option.isSome_iff_exists.mp ((table.census.unrank_isSome_iff g).mpr hg)
  have pair : table.pairAt g = some (family.pair h) := by simp [Table.pairAt, unrank]
  obtain ⟨kind, offset⟩ := pair_kind_offset (family := family)
    (pair := family.pair h) (List.get_mem _ _)
  unfold TableKeyLinkAt at identity
  have atRank (αK αA : F128) (b : Fin 6 → F128) :=
    keyLinkAt_rankPoint (T := table.records) (g := g) (valid.1.trans valid.2) hg
      (identity ⟨αK, αA⟩ b (rankPoint table.logRecords g))
  have hCode := atRank 1 0 0
  simp [Table.records, Table.recordCode, pair, KeyCoefficients.combine] at hCode
  have inside : (table.row g).cycle < 2 ^ logT := by
    by_contra miss
    rw [ite_eq_right miss] at hCode
    exact nomatch decode_kindCode kind none hCode
  refine ⟨inside, fun p hp => ?_⟩
  have same := Option.some.inj (hp.symm.trans pair)
  subst p
  refine ⟨(ite_eq_left inside).symm.trans hCode, ?_⟩
  rw [← ofNat_xor_offset _ _ offset]
  apply lift_injective
  intro b
  rw [lift_xor_eq_add]
  simpa [Table.records, inside, Table.recordAddress, pair, KeyCoefficients.combine] using
    atRank 0 1 b

end BinaryJoltQed.Piop.KeyLink
