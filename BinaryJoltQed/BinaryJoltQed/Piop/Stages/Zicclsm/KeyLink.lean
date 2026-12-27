import BinaryJoltQed.Exec.SparseIo
import BinaryJoltQed.Piop.Field
import BinaryJoltQed.Piop.Straddle.Defs.Columns
import BinaryJoltQed.Piop.Straddle.Projection
import BinaryJoltQed.Piop.VirtualOperands.Weight
import BinaryJoltQed.Records.PublicTiles.Mass
import BinaryJoltQed.Records.PublicTiles.Proofs.Rank

/-!
# The epoch-1 straddle key link

For each declared straddle family $P$ the cycle router draws two coefficients
$\alpha_K, \alpha_A$ and a record point $u_P$ of length $m_P$. Write $s(g) = [g < L]$ for the
live selector, $e(g) = \mathrm{eq}(u_P, g)\,s(g)$ and $W_P(j) = \sum_g e(g)\,[\sigma(g) = j]$.
The router's straddle member sums the trace side and the record members sum the record side of

$$\sum_j W_P(j)\,\big(\alpha_K C(j) + \alpha_A \mathrm{lift}_b(\mathrm{addr}(j))\big)
  = \sum_g e(g)\,\big(\alpha_K c_k + \alpha_A(\mathrm{lift}_b(8A) + \mathrm{lift}_b(o))\big),$$

where $C(j)$ is the kind code of cycle $j$'s access, $(k, o)$ is the public class of rank $g$
and $A$ is its committed base word. The link fixes, for every live record, its cycle's kind code
and relative byte address (`keyLink_agrees`, `tableKey_agrees`). The value of the access is
bound separately, by the value check before slot routing.

Coverage ties the records to the straddling cycles: each family's count table
$\mathrm{Cnt}_P(j) = \sum_{g < L} [\sigma(g) = j]$ enters the Variant router, whose constraints
force $\mathrm{Str}(j) + \sum_P \mathrm{Cnt}_P(j) = 0$ at every cycle. In characteristic two this
fixes the parity of the number of records at each cycle (`coverage_parity`).

A family of capacity one has $m_P = 0$: its record point is empty and the link has no
record-coordinate rounds. When it has one live record, the equality weight of rank $0$ is $1$
and the key link is a single linear equation in $(\alpha_K, \alpha_A)$
(`keyLinkAt_of_logRecords_eq_zero`). A capacity of one also admits zero live records, a case that
lemma does not cover.

## Main definitions

* `KeyCoefficients`: the two link coefficients.
* `keyCycleSum`, `keyRecordSum`, `KeyLinkAt`: the two sides of the key link over a ring.
* `countTable`, `coverCount`, `CoverageHolds`: the live counts and the coverage identity.
* `KeyCycle`, `KeyAgrees`: the trace's key words at a cycle and agreement with a record.
* `tableRecords`, `tablePair`, `tableCode`, `tableAddress`, `TableKeyLinkAt`: the key link of a
  decoded straddle table.

## Main results

* `keyLink_agrees`: the key link at every draw gives rankwise agreement.
* `tableKey_agrees`: the same for a decoded table, in terms of the key words.
* `coverage_parity`, `covered_of_straddling`: what the coverage identity says per cycle.
-/

namespace BinaryJoltQed.Piop.Stages.Zicclsm

open scoped BigOperators
open BinaryJoltQed.Bytecode
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Records.PublicTiles (Census cubeWeight)
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family Table kindCodeField kindCode boolF)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The key link over a ring -/

section Ring

variable {F : Type} [CommRing F]

variable (F) in
/-- The two link coefficients $(\alpha_K, \alpha_A)$ of one straddle family, drawn as one group
of two before the family's record point.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleDraws::draw_groups` -/
structure KeyCoefficients where
  /-- The kind coefficient $\alpha_K$. -/
  kind : F
  /-- The address coefficient $\alpha_A$. -/
  address : F

/-- The coefficients of a drawn group of two, in draw order.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleDraws::draw_groups` -/
def KeyCoefficients.ofVector (v : Fin 2 → F) : KeyCoefficients F :=
  ⟨v 0, v 1⟩

/-- The key value $\alpha_K\,c + \alpha_A\,a$ of a code $c$ and a lifted address $a$. -/
def KeyCoefficients.combine (α : KeyCoefficients F) (code address : F) : F :=
  α.kind * code + α.address * address

/-- The Boolean point of rank `g` with `m` coordinates, low bit first. -/
def rankPoint (m g : ℕ) : Fin m → F :=
  fun k => if g.testBit k then 1 else 0

/-- The push of a record weight to the cycles: cycle `j` receives
$\sum_{g < L} w(g)\,[\sigma(g) = j]$. -/
def pushWeight (T : RecordTable) (w : ℕ → F) (j : ℕ) : F :=
  T.push (fun g _ => w g) j 0

/-- The live count table $\mathrm{Cnt}(j) = \sum_{g < L} [\sigma(g) = j]$ of a family, which the
record member `LinkCount` reduces.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:51-66` -/
def countTable (T : RecordTable) : ℕ → F :=
  pushWeight T fun _ => 1

/-- **The trace side** of the key link:
$\sum_{j < 2^{\log T}} W_P(j)\,(\alpha_K C(j) + \alpha_A a(j))$, where $W_P$ pushes
$\mathrm{eq}(u, g)$ and `code`, `address` are the trace's code and lifted address at each cycle.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
def keyCycleSum (logT : ℕ) (T : RecordTable) (code address : ℕ → F) (α : KeyCoefficients F)
    (u : Fin T.logRecords → F) : F :=
  ∑ j ∈ Finset.range (2 ^ logT), pushWeight T (cubeWeight u) j * α.combine (code j) (address j)

/-- **The record side** of the key link: $\sum_{g < L} \mathrm{eq}(u, g)\,(\alpha_K c(g) +
\alpha_A a(g))$, where `code`, `address` are each live rank's code and lifted address.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:67-76` -/
def keyRecordSum (T : RecordTable) (code address : ℕ → F) (α : KeyCoefficients F)
    (u : Fin T.logRecords → F) : F :=
  ∑ g ∈ Finset.range T.live, cubeWeight u g * α.combine (code g) (address g)

/-- **The key link identity** at coefficients $\alpha$ and record point $u$: the trace side
equals the record side. The trace keys are indexed by cycle and the record keys by rank. -/
def KeyLinkAt (logT : ℕ) (T : RecordTable) (traceCode traceAddress recordCode recordAddress :
    ℕ → F) (α : KeyCoefficients F) (u : Fin T.logRecords → F) : Prop :=
  keyCycleSum logT T traceCode traceAddress α u = keyRecordSum T recordCode recordAddress α u

instance [DecidableEq F] (logT : ℕ) (T : RecordTable) (tc ta rc ra : ℕ → F)
    (α : KeyCoefficients F) (u : Fin T.logRecords → F) :
    Decidable (KeyLinkAt logT T tc ta rc ra α u) :=
  inferInstanceAs (Decidable (_ = _))

/-- The number of live records of a family that point at cycle `j`. -/
def coverCount (T : RecordTable) (j : ℕ) : ℕ :=
  ((Finset.range T.live).filter fun g => T.pointer g = j).card

variable (F) in
/-- **The coverage identity** on the cycle cube: at every cycle the straddle selector plus the
live counts of the families is zero. The Variant router writes this sum into a control bit that
the constraints force to zero. An absent family has no live record and counts zero.
`crates/binary-jolt-verifier/src/public/routes.rs:89-92` (the two straddle counts are Variant
source words 13 and 14) -/
def CoverageHolds (logT : ℕ) (straddling : ℕ → Bool) (tables : List RecordTable) : Prop :=
  ∀ j < 2 ^ logT, boolF (straddling j) + (tables.map fun T => countTable T j).sum = (0 : F)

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
private theorem sum_rankPoint {T : RecordTable} {g : ℕ} (fits : T.live ≤ 2 ^ T.logRecords)
    (hg : g < T.live) (f : ℕ → F) :
    ∑ h ∈ Finset.range T.live, cubeWeight (rankPoint T.logRecords g) h * f h = f g := by
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_range.mpr hg)]
  · rw [cubeWeight_rankPoint (hg.trans_le fits) (hg.trans_le fits), ite_eq_left rfl, one_mul]
  · intro h hh ne
    rw [cubeWeight_rankPoint (hg.trans_le fits) ((Finset.mem_range.mp hh).trans_le fits),
      ite_eq_right (Ne.symm ne), zero_mul]

/-- At a live Boolean rank the trace contributes just the named cycle, or zero if it is outside
the trace. -/
private theorem key_at_rank {logT g : ℕ} {T : RecordTable}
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
  have atRank (α : KeyCoefficients F) :=
    key_at_rank fits hg (identity α (rankPoint T.logRecords g))
  constructor
  · simpa [inside g hg, KeyCoefficients.combine] using atRank ⟨1, 0⟩
  · simpa [inside g hg, KeyCoefficients.combine] using atRank ⟨0, 1⟩

/-- **The key link at capacity one.** A table with record dimension zero and one live record
reads an empty record point. Its key link is the single equation between the trace key at the
record's cycle and the record key, at every draw of the coefficients. -/
theorem keyLinkAt_of_logRecords_eq_zero (logT : ℕ) (T : RecordTable)
    {traceCode traceAddress recordCode recordAddress : ℕ → F}
    (zero : T.logRecords = 0) (one : T.live = 1) (inside : T.pointer 0 < 2 ^ logT)
    (α : KeyCoefficients F) (u : Fin T.logRecords → F) :
    KeyLinkAt logT T traceCode traceAddress recordCode recordAddress α u ↔
      α.combine (traceCode (T.pointer 0)) (traceAddress (T.pointer 0)) =
        α.combine (recordCode 0) (recordAddress 0) := by
  have weight : cubeWeight u 0 = 1 := Finset.prod_eq_one fun k _ => by
    simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false]
    exact absurd k.isLt (by omega)
  simp only [KeyLinkAt, keyCycleSum, keyRecordSum, pushWeight, RecordTable.push, one,
    Finset.sum_range_one, weight, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range, inside, ite_true]

/-! ## Coverage -/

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

/-- The trace words that the key link reads at one cycle: the kind code and the relative RAM
byte address. -/
structure KeyCycle where
  /-- The kind code $C(j)$ as a field element. -/
  code : F128
  /-- The relative RAM byte address. -/
  address : BitVec 64

/-- A record of class `pair` and base word $A$ agrees with the key words of a cycle: the cycle's
kind code is the class's and its relative address is $8A + o$. -/
structure KeyAgrees (cycle : KeyCycle) (pair : StraddlePair) (baseWord : ℕ) : Prop where
  /-- The cycle's kind code is the class's. -/
  code : cycle.code = kindCodeField pair.kind
  /-- The cycle's relative address is $8A + o$. -/
  address : cycle.address = BitVec.ofNat 64 (8 * baseWord + pair.offset)

variable {family : Family}

/-- The record table of a decoded straddle table: its record dimension, live prefix and cycle
pointers. -/
def tableRecords (table : Table family) : RecordTable :=
  ⟨table.logRecords, table.census.live, fun g => (table.row g).cycle⟩

/-- The public class of rank `g`, absent off the live prefix. -/
def tablePair (table : Table family) (g : ℕ) : Option StraddlePair :=
  (table.census.unrank g).map fun p => family.pair p.1

/-- The record-side code of rank `g`: the kind code of its class, zero off the live prefix.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::kind_projection` -/
def tableCode (table : Table family) (g : ℕ) : F128 :=
  ((tablePair table g).map fun pair => kindCodeField pair.kind).getD 0

/-- The record-side lifted address of rank `g` at the bit point `b`:
$\mathrm{lift}_b(8A) + \mathrm{lift}_b(o)$, zero off the live prefix.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:67-76` -/
def tableAddress (table : Table family) (b : Fin 6 → F128) (g : ℕ) : F128 :=
  ((tablePair table g).map fun pair =>
    lift (BitVec.ofNat 64 (8 * (table.row g).baseWord)) b +
      lift (BitVec.ofNat 64 pair.offset) b).getD 0

/-- **The key link of a decoded table** at coefficients $\alpha$, bit point $b$ and record
point $u$, against the key words of the trace's cycles. -/
def TableKeyLinkAt (logT : ℕ) (table : Table family) (cycles : ℕ → KeyCycle)
    (α : KeyCoefficients F128) (b : Fin 6 → F128) (u : Fin table.logRecords → F128) : Prop :=
  KeyLinkAt logT (tableRecords table) (fun j => (cycles j).code)
    (fun j => lift (cycles j).address b) (tableCode table) (tableAddress table b) α u

instance (logT : ℕ) (table : Table family) (cycles : ℕ → KeyCycle) (α : KeyCoefficients F128)
    (b : Fin 6 → F128) (u : Fin table.logRecords → F128) :
    Decidable (TableKeyLinkAt logT table cycles α b u) := by
  unfold TableKeyLinkAt KeyLinkAt
  infer_instance

/-- The catalogue assigns distinct nonzero codes to the kinds of the two families: a code read
from a cycle that matches the code of a family kind names that kind. -/
private theorem decode_kind {kind : AccessKind} (hKind : kind ∈ family.kinds)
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
private theorem address_xor (word offset : ℕ) (hOffset : offset < 8) :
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
private theorem lift_injective {a b : BitVec 64}
    (h : ∀ p : Fin 6 → F128, lift a p = lift b p) : a = b := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  specialize h (Protocol.bits (⟨i, hi⟩ : Fin 64))
  rw [Protocol.lift_bits, Protocol.lift_bits] at h
  change (if a.getLsbD i then (1 : F128) else 0) = (if b.getLsbD i then 1 else 0) at h
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-- A catalogue pair has a kind from its family and an offset within the first word. -/
private theorem pair_fields {pair : StraddlePair} (member : pair ∈ family.pairs) :
    pair.kind ∈ family.kinds ∧ pair.offset < 8 := by
  simp only [Family.pairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range] at member
  obtain ⟨_, hk, _, ⟨ho, _⟩, rfl⟩ := member
  exact ⟨hk, ho⟩

/-- **The pair link.** If a valid table's key link holds at every coefficient pair, bit point
and record point, then every live record points inside the trace and its cycle's key words
agree with its class and base word. -/
theorem tableKey_agrees (logT : ℕ) (table : Table family) (valid : table.Valid)
    (cycles : ℕ → KeyCycle) (identity : ∀ α b u, TableKeyLinkAt logT table cycles α b u) :
    ∀ g < table.census.live, (table.row g).cycle < 2 ^ logT ∧
      ∀ pair, tablePair table g = some pair →
        KeyAgrees (cycles (table.row g).cycle) pair (table.row g).baseWord := by
  intro g hg
  obtain ⟨⟨h, i⟩, unrank⟩ :=
    Option.isSome_iff_exists.mp ((table.census.unrank_isSome_iff g).mpr hg)
  have pair : tablePair table g = some (family.pair h) := by simp [tablePair, unrank]
  obtain ⟨kind, offset⟩ := pair_fields (family := family)
    (pair := family.pair h) (List.get_mem _ _)
  unfold TableKeyLinkAt at identity
  have atRank (α : KeyCoefficients F128) (b : Fin 6 → F128) :=
    key_at_rank (T := tableRecords table) (g := g) (valid.1.trans valid.2) hg
      (identity α b (rankPoint table.logRecords g))
  have code := atRank ⟨1, 0⟩ 0
  simp [tableRecords, KeyCoefficients.combine, tableCode, pair] at code
  have inside : (table.row g).cycle < 2 ^ logT := by
    by_contra miss
    rw [ite_eq_right miss] at code
    exact nomatch decode_kind kind none code
  refine ⟨inside, fun p hp => ?_⟩
  have same := Option.some.inj (hp.symm.trans pair)
  subst p
  refine ⟨(ite_eq_left inside).symm.trans code, ?_⟩
  rw [← address_xor _ _ offset]
  apply lift_injective
  intro b
  rw [show ∀ x y : BitVec 64, lift (x ^^^ y) b = lift x b + lift y b from
    fun x y => Exec.lift_xor ⟨x⟩ ⟨y⟩ b]
  simpa [tableRecords, inside, KeyCoefficients.combine, tableAddress, pair] using
    atRank ⟨0, 1⟩ b

end BinaryJoltQed.Piop.Stages.Zicclsm
