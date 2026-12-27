import BinaryJoltQed.Piop.Memory.Advice.Defs.Protocol
import BinaryJoltQed.Spec.Full.Epoch1.AdviceShape
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# Admitted advice regions

Rust builds an advice region only through `AdviceRegion::new`, which rejects a region unless it
passes six checks. This module states those checks as a predicate on the modelled `Region`. It
also builds the `Region` of an epoch-1 statement from its `AdviceShape`, and shows that this
region passes the checks. Finally it bundles the shape with the checks of `validate_points` and
of batch `memory.read` into `CheckedConfig`. Later batches take this configuration, so they cannot
use a region that Rust rejects.

The capacity of the region enters only the checks. The modelled `Region` does not store it, so
the predicate takes the capacity as a separate argument.

## Main definitions

* `Region.Admitted`: the checks of `AdviceRegion::new`.
* `AdviceShape.toRegion`: the region of an epoch-1 advice shape.
* `CheckedConfig`, `CheckedConfig.toConfig`: the configuration of the reduction for an advice
  shape, with the address and RAM checks that Rust makes before the reduction runs.

## Main results

* `AdviceShape.toRegion_admitted`: the region of an advice shape passes the checks.
* `Region.Admitted.capacityWords_eq`, `Region.Admitted.startWord_mod`,
  `Region.Admitted.fullWords_le_capacityWords`, `Region.Admitted.fullWords_le_tableWords`: the
  facts about an admitted region that the closed form of the full-word weight uses.
* `CheckedConfig.logWords_eq`: the reduction runs Rust's number of rounds, fixed by the advice
  length. An example pins the case of 33 bytes, which runs five rounds.
-/

namespace BinaryJoltQed.Piop.Memory.Advice

open BinaryJoltQed.Verifier.Transcript

/-! ## The checks of `AdviceRegion::new` -/

/-- **An admitted advice region** of capacity `capacityBytes`: it passes the arithmetic checks of
`AdviceRegion::new`. Read `region.Admitted capacityBytes` as "these numbers pass Rust's checks".

The predicate is over natural numbers. Rust applies the checks to `u64` inputs, after the layout
has remapped the region. So the predicate holds for every region that Rust accepts, but not
conversely: it also allows values that no `u64` holds, such as a capacity of $2^{64}$ bytes. At
the Rust boundary, use the region of an epoch-1 shape (`AdviceShape.toRegion`), whose fields are
`u64` values, through `CheckedConfig`.

* The advice has at least one byte. An empty region is the absence of advice.
* The advice fits the capacity.
* The capacity is a power of two and at least one 8-byte word.
* The start word is a multiple of the capacity in words, so the region is one aligned block of
  RAM words.
* The table has $2^w$ words with $w = \max(5, \lceil \log_2 \lceil L/8 \rceil \rceil)$.
* The table has at most $2^{22}$ words.

Rust computes $w$ as `div_ceil(8).checked_next_power_of_two().ilog2().max(5)`. That is the
ceiling logarithm `Full.clog2` of $\lceil L/8 \rceil$, at least 5.

`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new`;
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::aligned_capacity_words` -/
structure Region.Admitted (region : Region) (capacityBytes : ℕ) : Prop where
  /-- The advice has at least one byte. -/
  nonempty : 0 < region.byteLength
  /-- The advice fits the capacity. -/
  within : region.byteLength ≤ capacityBytes
  /-- The capacity is a power of two and at least one 8-byte word. -/
  capacityPow2 : 8 ≤ capacityBytes ∧ Full.isPow2 capacityBytes = true
  /-- The start word is a multiple of the capacity in words. -/
  startAligned : region.startWord % (capacityBytes / 8) = 0
  /-- The table size: $w = \max(5, \lceil \log_2 \lceil L/8 \rceil \rceil)$. -/
  logWords_eq :
    region.logWords = max Full.minAdviceLogWords (Full.clog2 ((region.byteLength + 7) / 8))
  /-- The table has at most $2^{22}$ words. -/
  logWords_le : region.logWords ≤ Full.maxAdviceLogWords

/-! ## The region of an epoch-1 statement -/

/-- **The region of an epoch-1 advice shape.** The start word and the length carry over. The
table has `shape.logWords` word variables, so `shape.logWords - 2` row variables. The capacity is
`shape.capacityBytes`, which the region does not store.

`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
def _root_.BinaryJoltQed.Spec.Full.Epoch1.AdviceShape.toRegion
    (shape : Spec.Full.Epoch1.AdviceShape) : Region where
  startWord := shape.startWord.toNat
  byteLength := shape.byteLength.toNat
  logRows := shape.logWords - 2

/-- The region of an advice shape has the shape's table size. The shape's table has at least
$2^5$ words, so the two slot variables fit. -/
theorem _root_.BinaryJoltQed.Spec.Full.Epoch1.AdviceShape.toRegion_logWords
    (shape : Spec.Full.Epoch1.AdviceShape) : shape.toRegion.logWords = shape.logWords := by
  have h : Full.minAdviceLogWords ≤ shape.logWords := le_max_left _ _
  unfold Full.minAdviceLogWords at h
  show 2 + (shape.logWords - 2) = shape.logWords
  omega

/-- **The region of an advice shape is admitted** with the shape's capacity. Every check of
`AdviceRegion::new` is a field of `AdviceShape`, so this only moves the fields across.

`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
theorem _root_.BinaryJoltQed.Spec.Full.Epoch1.AdviceShape.toRegion_admitted
    (shape : Spec.Full.Epoch1.AdviceShape) :
    shape.toRegion.Admitted shape.capacityBytes.toNat := by
  refine ⟨shape.nonempty, shape.within, shape.capacityPow2, shape.startAligned, ?_, ?_⟩
  · rw [shape.toRegion_logWords]
    rfl
  · rw [shape.toRegion_logWords]
    exact shape.logWordsBounded

/-! ## Facts about an admitted region -/

variable {region : Region} {capacityBytes : ℕ}

/-- The capacity of an admitted region is $8 \cdot 2^c$ bytes for some $c$. -/
private theorem capacityBytes_eq (h : region.Admitted capacityBytes) :
    ∃ c, capacityBytes = 8 * 2 ^ c := by
  obtain ⟨h8, hp⟩ := h.capacityPow2
  have hBits : capacityBytes ≠ 0 ∧ capacityBytes &&& (capacityBytes - 1) = 0 := by
    simpa [Full.isPow2] using hp
  obtain ⟨k, hk⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp hBits
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := by
    refine ⟨k - 3, ?_⟩
    by_contra hlt
    have h' : capacityBytes < 2 ^ 3 := hk ▸ Nat.pow_lt_pow_right (by norm_num) (by omega)
    norm_num at h'
    omega
  exact ⟨m, by rw [hk, pow_add, mul_comm]; norm_num⟩

/-- The capacity of an admitted region is $2^c$ words for some $c$. -/
theorem Region.Admitted.capacityWords_eq (h : region.Admitted capacityBytes) :
    ∃ c, capacityBytes / 8 = 2 ^ c := by
  obtain ⟨c, hc⟩ := capacityBytes_eq h
  exact ⟨c, by rw [hc]; omega⟩

/-- The start word of an admitted region is a multiple of $2^d$ for every $d$ with $2^d$ dividing
the capacity in words. -/
theorem Region.Admitted.startWord_mod (h : region.Admitted capacityBytes) {d : ℕ}
    (hd : 2 ^ d ∣ capacityBytes / 8) : region.startWord % 2 ^ d = 0 :=
  Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero h.startAligned))

/-- The full words of an admitted region fit its capacity. -/
theorem Region.Admitted.fullWords_le_capacityWords (h : region.Admitted capacityBytes) :
    region.fullWords ≤ capacityBytes / 8 :=
  Nat.div_le_div_right h.within

/-- The full words of an admitted region fit its table of $2^w$ words. -/
theorem Region.Admitted.fullWords_le_tableWords (h : region.Admitted capacityBytes) :
    region.fullWords ≤ 2 ^ region.logWords := by
  have hw : Full.clog2 ((region.byteLength + 7) / 8) ≤ region.logWords := by
    rw [h.logWords_eq]
    exact le_max_right _ _
  calc region.fullWords ≤ (region.byteLength + 7) / 8 := Nat.div_le_div_right (by omega)
    _ ≤ 2 ^ Full.clog2 ((region.byteLength + 7) / 8) := Full.le_two_pow_clog2 _
    _ ≤ 2 ^ region.logWords := Nat.pow_le_pow_right (by norm_num) hw

/-- The words that hold advice bytes, $\lceil L/8 \rceil$, fit the table of $2^w$ words. -/
theorem Region.Admitted.usedWords_le_tableWords (h : region.Admitted capacityBytes) :
    (region.byteLength + 7) / 8 ≤ 2 ^ region.logWords := by
  have hw : Full.clog2 ((region.byteLength + 7) / 8) ≤ region.logWords := by
    rw [h.logWords_eq]
    exact le_max_right _ _
  exact (Full.le_two_pow_clog2 _).trans (Nat.pow_le_pow_right (by norm_num) hw)

/-- The words that hold advice bytes, $\lceil L/8 \rceil$, fit the capacity. The capacity is a
multiple of eight bytes, so rounding the length up to whole words stays within it. -/
theorem Region.Admitted.usedWords_le_capacityWords (h : region.Admitted capacityBytes) :
    (region.byteLength + 7) / 8 ≤ capacityBytes / 8 := by
  obtain ⟨c, hc⟩ := capacityBytes_eq h
  have := h.within
  rw [hc] at this ⊢
  omega

/-! ## The checked configuration -/

/-- **The checked configuration of the advice reduction**: an epoch-1 advice shape, the RAM
address width, and the committed table, with the checks that Rust makes before the reduction
runs. Later batches use this structure, so a region that Rust rejects cannot reach them.

* `shape` is admitted by construction (`AdviceShape.toRegion_admitted`). It fixes the table size
  $w$, and so the number of Sum-check rounds.
* `variables_le` and `address_le`: the RAM address point has at least $w$ and at most 61
  coordinates. `validate_points` checks both before the reduction.
* `inRam`: the whole capacity lies inside the RAM of $2^{\mathrm{logKRam}}$ words
  (`AdviceShape.InRam`). Batch `memory.read` rejects any other advice region.

`crates/binary-jolt-verifier/src/advice/reduction.rs::validate_points`;
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::draw` -/
structure CheckedConfig where
  /-- The advice shape of the epoch-1 statement. -/
  shape : Spec.Full.Epoch1.AdviceShape
  /-- The number $a$ of RAM address variables. -/
  logKRam : ℕ
  /-- The committed data that holds the advice table. -/
  Oracle : Interactive.OracleBundle
  /-- The advice table: the value of column `c` at row `k`. -/
  table : Oracle.Data → Fin (2 ^ shape.toRegion.logRows) → Fin 256 → F128
  /-- The RAM address point has at least $w$ coordinates. -/
  variables_le : shape.logWords ≤ logKRam
  /-- The RAM address point has at most 61 coordinates. -/
  address_le : logKRam ≤ 61
  /-- The capacity ends inside the RAM. -/
  inRam : shape.InRam logKRam

namespace CheckedConfig

variable (checked : CheckedConfig)

/-- The capacity ends inside the RAM: $s + C/8 \le 2^a$. -/
theorem region_end :
    checked.shape.startWord.toNat + checked.shape.capacityBytes.toNat / 8 ≤ 2 ^ checked.logKRam :=
  checked.inRam

/-- The configuration of the advice reduction that a checked configuration runs: the region of
the shape, with the same address width and table. -/
def toConfig : AdviceConfig where
  region := checked.shape.toRegion
  logKRam := checked.logKRam
  Oracle := checked.Oracle
  table := checked.table

/-- The region of a checked configuration is admitted with the shape's capacity. -/
theorem admitted : checked.toConfig.region.Admitted checked.shape.capacityBytes.toNat :=
  checked.shape.toRegion_admitted

/-- **The round schedule is Rust's.** The reduction runs $w$ Sum-check rounds, with
$w = \max(5, \lceil \log_2 \lceil L/8 \rceil \rceil)$ computed from the advice length alone.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream`;
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
theorem logWords_eq : checked.toConfig.region.logWords =
    max Full.minAdviceLogWords (Full.clog2 ((checked.shape.byteLength.toNat + 7) / 8)) :=
  checked.shape.toRegion_logWords

/-- The RAM address point has at least $w$ coordinates. -/
theorem logWords_le : checked.toConfig.region.logWords ≤ checked.toConfig.logKRam :=
  checked.shape.toRegion_logWords.trans_le checked.variables_le

/-- The words that hold advice bytes end inside the RAM: $s + \lceil L/8 \rceil \le 2^a$. -/
theorem usedEnd_le :
    checked.toConfig.region.startWord + (checked.toConfig.region.byteLength + 7) / 8 ≤
      2 ^ checked.toConfig.logKRam :=
  (Nat.add_le_add_left checked.admitted.usedWords_le_capacityWords _).trans checked.region_end

/-- The start word is a RAM word: $s < 2^a$. -/
theorem startWord_lt : checked.toConfig.region.startWord < 2 ^ checked.toConfig.logKRam := by
  have hEnd := checked.usedEnd_le
  have hNonempty := checked.admitted.nonempty
  omega

end CheckedConfig

/-! ## Advice of 33 bytes -/

/-- An advice region of 33 bytes at word 0, with a capacity of 64 bytes. -/
private def thirtyThreeBytes : Spec.Full.Epoch1.AdviceShape where
  startWord := 0
  capacityBytes := 64
  byteLength := 33
  nonempty := by decide
  within := by decide
  capacityPow2 := by decide
  startAligned := rfl
  logWordsBounded := by decide

-- keep: (b) the region fixes the round count: 33 bytes run Rust's 5 rounds, not 2, and the
-- partial word 4 holds byte 33 in its first 8 bits.
example : thirtyThreeBytes.toRegion.logWords = 5 ∧ thirtyThreeBytes.toRegion.fullWords = 4 ∧
    thirtyThreeBytes.toRegion.tailBits = 8 := by
  decide

end BinaryJoltQed.Piop.Memory.Advice
