import BinaryJoltQed.Piop.Keccak.Link.Proofs.SegmentZero
import BinaryJoltQed.Piop.Keccak.Link.Proofs.TopDraw
import BinaryJoltQed.Piop.Keccak.Proofs.Claim

/-!
# The multilinear identity of the post-state endpoint

Each occupied partition has one post-state RAM endpoint. Its value is, over the written lanes
$\ell$, the word scale times the lane factor times the claimed output lane plus the padded dead
output, with padding $1 + e (f_0 + f_1)$ for the extension factor $e$ and the claimed output
flags $f_k$. Its weights read the written words of the partition's records at the output record
point (`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117-146`,
`RamGatherPoint::output`).

This module proves what that equation says about the viewed output table. Assume the bit point
is the GKR's word tail, the record point is the first coordinates of the `KeccakLow` draw, the
claimed flags are the committed flags at that point, and the viewed output table holds the words
that the endpoint itself reads (`CornerRecords.outputWord`): below the capacity each record's
written word, plus the dead output when the record's two flags are equal, and the dead output
from the capacity on. Then the endpoint's residual is the inverse word scale times the
difference of two weighted sums: the output table's written lanes at the `KeccakLow` draw and
the claimed lanes, each weighted by the lane factor.

Nothing is asked of the records. In characteristic two a record's flag sum is one when its two
flags differ and zero when they are equal, so Rust's padding factor $1 + e (f_0 + f_1)$ adds the
dead output exactly at the records with equal flags and at the instances past the capacity. A
record with equal flags therefore needs neither zero increments nor the dead record's other
fields: the table it is read against already carries its written word.

Each factor of Rust's value uses one hypothesis:

* `word_scale = eq_index(bits, 0)`: at the word tail the bit factor of bit $z$ is $\xi^z$ over
  the word scale (`wordClaim_value`), so the word scale turns the claimed packed lanes into the
  multilinear extension of the RAM words at the bit point.
* the extension factor: the record point is the prefix of the `KeccakLow` draw, so the equality
  factor of a record below $2^{\text{local}}$ at the low draw is the record factor times the
  extension factor (`eqIndex_prefix`).
* the flags: a record's flag sum is one when its flags differ and zero when they are equal; the
  claimed flags are the committed flag reads.
* the dead output: the output table adds it where the flag sum is zero and past the capacity,
  and Rust's raw reading of a dead word is its packed value (`DeadOutputPacked`).

## Main definitions

* `packedWord`, `DeadOutputPacked`: the GKR's packed value of a word, and the premise that
  Rust's raw reading of the dead output words agrees with it.
* `CornerRecords.outputWord`, `OutputTableWritten`: the words the viewed output table holds.

## Main statements

* `writtenActual_eq`: the output table's written lane at the `KeccakLow` draw.
* `outputEndpoint_residual_written`: the post-state endpoint's residual.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Rv64i (Word)
open Ledger.Full (KeccakShape Partition)
open Ports (KeccakPortRecord Ram)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)
open Piop.Keccak (Params KeccakTables bitValue position eqAt partialAt word wordTail wordScale
  maskLanes wordClaim_value)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {bundle : Interactive.OracleBundle} {keccak : KeccakShape} {entries : RecordEntries}

/-! ## Words and records -/

/-- **The packed value of a word**, $\sum_z \xi^z w_z$: the value the GKR gives a lane word. -/
def packedWord (ξ : F128) (w : Word) : F128 :=
  ∑ z : Fin 64, ξ ^ z.val * bitOf w z.val

/-- **Rust's raw reading of each dead output word is its packed value.** The post-state endpoint
adds each dead output word read as `F128::from_raw`
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:140`), while the GKR packs a lane word
as $\sum_z \xi^z w_z$. The two agree when $\xi$ is the polynomial basis element $X$, as in Rust
(`crates/binary-jolt-keccak-gkr/src/protocol.rs::first_claim`);
`Spine.deadOutputPacked_ghash` proves it for `ghashParams`. -/
def DeadOutputPacked (ξ : F128) : Prop :=
  ∀ ℓ, rawWord (deadOutputWord ℓ) = packedWord ξ (deadOutputWord ℓ)

/-- **The word that the output table holds** at record `j` of corner `c` and lane `ℓ`. Below the
capacity it is the record's written word (old word XOR increment), XOR the dead output when the
record's two flags are equal. From the capacity on it is the dead output.

How to read it: this is the word that Rust's post-state endpoint reads at each instance. Its
weights read every record's written word below the capacity, and its value adds the dead output
with factor $1 + e (f_0 + f_1)$, which in characteristic two is one exactly at the records with
equal flags and past the capacity. For an honest record with one flag it is the written word; for
the dead record it is the dead output.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs::RamGatherPoint::output` -/
def CornerRecords.outputWord (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (c : Fin keccak.partitions.length) (j ℓ : ℕ) : Word :=
  if j < g.capacity c then
    writtenWord (cornerPartition keccak c) (g.records c j) (ramAt (g.records c j).cycle) ℓ ^^^
      (if (g.records c j).flags[0] ≠ (g.records c j).flags[1] then 0 else deadOutputWord ℓ)
  else deadOutputWord ℓ

/-- **The viewed output table holds the words the post-state endpoint reads.** At instance
`j + 2^ℓ c` of an occupied corner `c`, with `ℓ` the number of low instance coordinates, each lane
below the corner's written width holds `CornerRecords.outputWord` bit by bit. Lanes past the
written width are free: no RAM endpoint reads them. The table read from the records meets it by
construction (`CornerRecords.readTables_written`). -/
def OutputTableWritten (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (tables : KeccakTables) : Prop :=
  ∀ c : Fin keccak.partitions.length, ∀ j < 2 ^ keccak.low, ∀ ℓ : Fin 25,
    ℓ.val < cornerWidth keccak c → ∀ z : Fin 64,
      tables.outputs (j + 2 ^ keccak.low * c.val) (position ℓ z) =
        if (g.outputWord ramAt c j ℓ.val).getLsbD z.val then 1 else 0

/-! ## Algebra -/

/-- A written port has at most 25 words. -/
theorem writerWords_le (p : Partition) : writerWords p ≤ 25 := by
  cases p <;> decide

/-- The zero word packs to zero. -/
theorem packedWord_zero (ξ : F128) : packedWord ξ 0 = 0 := by
  simp [packedWord, bitOf]

/-- The packed value of an XOR is the sum of the packed values. -/
theorem packedWord_xor (ξ : F128) (v w : Word) :
    packedWord ξ (v ^^^ w) = packedWord ξ v + packedWord ξ w := by
  simp only [packedWord, bitOf_xor, mul_add, Finset.sum_add_distrib]

/-- **At the word tail a word's bit extension is its packed value over the word scale.** -/
theorem wordValue_wordTail (params : Params F128) (htail : params.WordTailDefined) (w : Word) :
    wordValue (wordTail params.wordBasis) w =
      (wordScale params.wordBasis)⁻¹ * packedWord params.wordBasis w := by
  rw [wordValue, Finset.sum_range, packedWord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← eqAt_eq_eqIndex, wordClaim_value params.wordBasis htail z, mul_assoc]

/-- **The word scale is the bit factor of bit zero at the word tail.** -/
theorem eqIndex_wordTail_zero (params : Params F128) (htail : params.WordTailDefined) :
    eqIndex (wordTail params.wordBasis) 0 = (wordScale params.wordBasis)⁻¹ := by
  rw [← eqAt_eq_eqIndex]
  simpa using wordClaim_value params.wordBasis htail ⟨0, by norm_num⟩

/-- **A table that vanishes from the capacity on, read at the `KeccakLow` draw**, is the
extension factor times its read at the corner's record point. -/
theorem sum_low_capacity (g : CornerRecords keccak entries) (low : Fin keccak.low → F128)
    (c : Fin keccak.partitions.length) (f : ℕ → F128)
    (hf : ∀ i, g.capacity c ≤ i → f i = 0) :
    ∑ i ∈ Finset.range (2 ^ keccak.low), eqIndex low i * f i =
      extensionFactor low (cornerLog keccak c) *
        ∑ i ∈ Finset.range (g.capacity c),
          eqIndex (lowPrefix low (cornerLog keccak c)) i * f i := by
  have hcap := g.capacity_le c
  have hkl : 2 ^ cornerLog keccak c ≤ 2 ^ keccak.low :=
    Nat.pow_le_pow_right (by norm_num) (cornerLog_le_low keccak c)
  rw [← Finset.sum_range_add_sum_Ico _ (hcap.trans hkl),
    Finset.sum_eq_zero (s := Finset.Ico (g.capacity c) (2 ^ keccak.low)) fun i hi => by
      rw [hf i (Finset.mem_Ico.1 hi).1, mul_zero], add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hprefix : (fun j : Fin (cornerLog keccak c) =>
      low ⟨j.val, lt_of_lt_of_le j.isLt (cornerLog_le_low keccak c)⟩) =
      lowPrefix low (cornerLog keccak c) := funext fun j => by
    simp only [lowPrefix, dite_eq_left (lt_of_lt_of_le j.isLt (cornerLog_le_low keccak c))]
  rw [eqIndex_prefix low (cornerLog_le_low keccak c)
    (lt_of_lt_of_le (Finset.mem_range.1 hi) hcap), hprefix]
  ring

/-- The flag sum of a record as a field element: one for a one-flag record, zero for the dead
record. -/
theorem flagBit_sum_of_ne (r : KeccakPortRecord) (h : r.flags[0] ≠ r.flags[1]) :
    flagBit r 0 + flagBit r 1 = 1 := by
  unfold flagBit
  by_cases h0 : r.flags[0] = true <;> by_cases h1 : r.flags[1] = true <;> simp_all

/-- The flag sum of a record with equal flags is zero. -/
theorem flagBit_sum_of_eq (r : KeccakPortRecord) (h : r.flags[0] = r.flags[1]) :
    flagBit r 0 + flagBit r 1 = 0 := by
  unfold flagBit
  by_cases h0 : r.flags[0] = true <;> by_cases h1 : r.flags[1] = true <;>
    simp_all [CharTwo.add_self_eq_zero]

/-- **A record's output word, packed**: its written word plus one plus its flag sum times the
dead output, below the capacity, and the dead output from the capacity on. -/
theorem packedWord_outputWord (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (c : Fin keccak.partitions.length) (ξ : F128) (i ℓ : ℕ) :
    packedWord ξ (g.outputWord ramAt c i ℓ) =
      (if i < g.capacity c then packedWord ξ (writtenWord (cornerPartition keccak c)
          (g.records c i) (ramAt (g.records c i).cycle) ℓ) else 0) +
        (1 + if i < g.capacity c then flagBit (g.records c i) 0 + flagBit (g.records c i) 1
          else 0) * packedWord ξ (deadOutputWord ℓ) := by
  unfold CornerRecords.outputWord
  by_cases hi : i < g.capacity c
  · simp only [hi, ↓reduceIte, packedWord_xor]
    by_cases hne : (g.records c i).flags[0] ≠ (g.records c i).flags[1]
    · rw [ite_eq_left hne, flagBit_sum_of_ne _ hne, packedWord_zero, CharTwo.add_self_eq_zero,
        zero_mul, add_zero]
    · rw [ite_eq_right hne, flagBit_sum_of_eq _ (not_not.1 hne), add_zero, one_mul]
  · simp only [hi, ↓reduceIte, zero_add, add_zero, one_mul]

/-- **The output table's written lane at the `KeccakLow` draw.** It is the extension factor
times the records' written words at the record point, plus one plus the extension factor times
the committed flag reads, times the dead output. -/
theorem writtenActual_eq (params : Params F128) (g : CornerRecords keccak entries)
    (ramAt : ℕ → Ram) (tables : KeccakTables)
    (written : OutputTableWritten g ramAt tables) (low : Fin keccak.low → F128)
    (c : Fin keccak.partitions.length) (ℓ : Fin 25) (hℓ : ℓ.val < cornerWidth keccak c) :
    writtenActual params keccak low c tables ℓ =
      extensionFactor low (cornerLog keccak c) *
          ∑ r ∈ Finset.range (g.capacity c), eqIndex (lowPrefix low (cornerLog keccak c)) r *
            packedWord params.wordBasis (writtenWord (cornerPartition keccak c) (g.records c r)
              (ramAt (g.records c r).cycle) ℓ.val) +
        (1 + extensionFactor low (cornerLog keccak c) *
          (g.flagRead c (lowPrefix low (cornerLog keccak c)) 0 +
            g.flagRead c (lowPrefix low (cornerLog keccak c)) 1)) *
          packedWord params.wordBasis (deadOutputWord ℓ.val) := by
  have hword : ∀ i : Fin (2 ^ keccak.low),
      word params.wordBasis (tables.outputs (i.val + 2 ^ keccak.low * c.val)) ℓ =
        packedWord params.wordBasis (g.outputWord ramAt c i.val ℓ.val) := fun i => by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [written c i.val i.isLt ℓ hℓ z]
    by_cases hb : (g.outputWord ramAt c i.val ℓ.val).getLsbD z.val <;> simp [hb, bitValue, bitOf]
  rw [writtenActual, partialAt, Finset.sum_congr rfl fun i _ => by rw [hword i, eqAt_eq_eqIndex],
    ← Finset.sum_range (fun i => eqIndex low i *
      packedWord params.wordBasis (g.outputWord ramAt c i ℓ.val))]
  simp only [packedWord_outputWord g, mul_add, add_mul, one_mul, Finset.sum_add_distrib]
  rw [sum_low_capacity g low c _ fun i hi => by rw [ite_eq_right (Nat.not_lt.2 hi)]]
  rw [← Finset.sum_mul, sum_eqIndex, one_mul]
  have hflags := sum_low_capacity g low c
    (fun i => if i < g.capacity c then flagBit (g.records c i) 0 + flagBit (g.records c i) 1
      else 0) fun i hi => by rw [ite_eq_right (Nat.not_lt.2 hi)]
  simp only [← mul_assoc, ← Finset.sum_mul] at hflags ⊢
  rw [hflags]
  have hread : ∑ i ∈ Finset.range (g.capacity c),
      eqIndex (lowPrefix low (cornerLog keccak c)) i *
      (if i < g.capacity c then flagBit (g.records c i) 0 + flagBit (g.records c i) 1 else 0) =
      g.flagRead c (lowPrefix low (cornerLog keccak c)) 0 +
        g.flagRead c (lowPrefix low (cornerLog keccak c)) 1 := by
    rw [CornerRecords.flagRead, CornerRecords.flagRead, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi), mul_add]
  have hW : ∑ i ∈ Finset.range (g.capacity c), eqIndex (lowPrefix low (cornerLog keccak c)) i *
      (if i < g.capacity c then packedWord params.wordBasis (writtenWord
        (cornerPartition keccak c) (g.records c i) (ramAt (g.records c i).cycle) ℓ.val) else 0) =
      ∑ r ∈ Finset.range (g.capacity c), eqIndex (lowPrefix low (cornerLog keccak c)) r *
        packedWord params.wordBasis (writtenWord (cornerPartition keccak c) (g.records c r)
          (ramAt (g.records c r).cycle) ℓ.val) :=
    Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi)]
  rw [hread, hW]
  ring

/-- **The lane factors weigh the lanes below a width**: the masked sum over the 25 lanes is the
sum over the lanes below the width. -/
theorem sum_maskLanes (lane : Fin 5 → F128) {W : ℕ} (hW : W ≤ 25) (x : Fin 25 → F128) :
    ∑ l : Fin 25, eqAt lane l.val * maskLanes W x l =
      ∑ ℓ ∈ Finset.range W, eqIndex lane ℓ * laneAt x ℓ := by
  have h : ∀ l : Fin 25, eqAt lane l.val * maskLanes W x l =
      (fun ℓ => if ℓ < W then eqIndex lane ℓ * laneAt x ℓ else 0) l.val := fun l => by
    simp only [maskLanes, laneAt, l.isLt, dite_true, eqAt_eq_eqIndex]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun l _ => h l,
    ← Finset.sum_range (fun ℓ => if ℓ < W then eqIndex lane ℓ * laneAt x ℓ else 0),
    ← Finset.sum_range_add_sum_Ico _ hW,
    Finset.sum_eq_zero (s := Finset.Ico W 25) fun i hi =>
      ite_eq_right (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1), add_zero]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)

/-- **The multilinear identity of the post-state endpoint.** Take corner `c`'s post-state
endpoint at an output point whose bit point is the word tail, whose record point is the first
coordinates of the `KeccakLow` draw `low`, and whose claimed flags are the committed flag reads
there. Let the RAM sources name the records' written words, and the viewed output table hold the
words the endpoint reads (`CornerRecords.outputWord`). Then the endpoint's residual is the inverse
word scale times the output table's written lanes at `low` minus the claimed lanes, each weighted
by the lane factor at the output point's lane point. Lanes past the written width do not enter.

So the endpoint closes exactly when the two weighted sums agree. The dead output cancels: the
output table adds it at the records with equal flags and past the capacity, whose share at `low`
is one plus the extension factor times the flag reads, which is Rust's padding factor.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117-146` (`RamGatherPoint::output`) -/
theorem outputEndpoint_residual_written (params : Params F128) (htail : params.WordTailDefined)
    (hdead : DeadOutputPacked params.wordBasis) (g : CornerRecords keccak entries)
    (ramAt : ℕ → Ram) (sources : RamSources bundle)
    (data : bundle.Data) (named : SourcesName keccak g.tables g.records ramAt sources data)
    (tables : KeccakTables) (written : OutputTableWritten g ramAt tables)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (q : OutputPoint keccak)
    (c : Fin keccak.partitions.length) (hbit : q.bit c = wordTail params.wordBasis)
    (hrecord : (fun i : Fin (cornerLog keccak c) => q.record c i.val) =
      lowPrefix low (cornerLog keccak c))
    (hflags : ∀ k, g.flagRead c (fun i => q.record c i.val) k = outputs.flags c k) :
    (outputEndpoint keccak g.tables low outputs q c).residual sources data =
      (wordScale params.wordBasis)⁻¹ *
        (∑ l : Fin 25, eqAt q.lane l.val *
            maskLanes (cornerWidth keccak c) (writtenActual params keccak low c tables) l -
          ∑ l : Fin 25, eqAt q.lane l.val *
            maskLanes (cornerWidth keccak c) (outputs.lanes c) l) := by
  have hW : cornerWidth keccak c ≤ 25 := writerWords_le _
  rw [hrecord] at hflags
  rw [outputEndpoint_residual keccak g.tables g.records ramAt sources data named
      g.tables_live_le low outputs q c, sum_maskLanes q.lane hW, sum_maskLanes q.lane hW,
    mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp only [outputValue, outputEndpoint, hbit, hrecord, eqIndex_wordTail_zero params htail,
    wordValue_wordTail params htail, listRange_sum, CornerRecords.tables_live]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' : ℓ < cornerWidth keccak c := Finset.mem_range.1 hℓ
  have hlane : laneAt (writtenActual params keccak low c tables) ℓ =
      writtenActual params keccak low c tables ⟨ℓ, lt_of_lt_of_le hℓ' hW⟩ :=
    dite_eq_left (lt_of_lt_of_le hℓ' hW)
  rw [hlane, writtenActual_eq params g ramAt tables written low c _ hℓ', hflags, hflags,
    hdead]
  simp only [mul_left_comm _ (wordScale params.wordBasis)⁻¹, ← Finset.mul_sum]
  linear_combination
    (-((wordScale params.wordBasis)⁻¹ * eqIndex q.lane ℓ *
      (1 + extensionFactor low (cornerLog keccak c) * (outputs.flags c 0 + outputs.flags c 1)) *
        packedWord params.wordBasis (deadOutputWord ℓ))) * CharTwo.two_eq_zero (R := F128)

end BinaryJoltQed.Piop.Keccak.Link
