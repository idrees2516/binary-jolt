import BinaryJoltQed.Piop.Keccak.Link.Proofs.InputTargets
import BinaryJoltQed.Piop.Keccak.Link.Sources
import BinaryJoltQed.Piop.Keccak.Link.Proofs.NativeTail

/-!
# Segment 0 read from the RAM

The GKR's segment starts take segment 1 from the committed checkpoints and segment 0 from a
table `base` (`CornerRecords.checkpointStates`). This module defines that table from the RAM:
record `j` of corner `c` starts from the words its input ports name in the RAM before its cycle,
XOR its flags times the flavours' initialization constants. Records past the capacity, and
instances past every corner, start from the zero state.

On this table the layout `InputLayout` holds at every point whose input flags are the committed
flags read at the point's record coordinates. Those reads are what Rust's flag claims assert
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:258`, `Routing::flag_claims`): at the input
opening the short flags (`:454`), and at the middle opening the output flags, claimed at the
output record point (`:490`), which a native tail makes the middle record point.

## Main definitions

* `inputLane`: lane `lane` of a record's input, read from the RAM.
* `CornerRecords.inputStates`: the starts whose segment 0 holds every record's input.
* `CornerRecords.flagRead`, `RoutedFlagsHold`: the committed flag reads and the routed flag
  claims that assert them.
* `RoutedClaimsHold`: every routed checkpoint and flag claim holds.

## Main statements

* `cornerRecordPoint_middle`: a native tail's middle record point is its output record point.
* `CornerRecords.inputLayout`: `InputLayout` holds for `inputStates` at every point whose short
  flags are the committed flag reads.
* `CornerRecords.layouts_of_routed`: true routed flag claims give the layout at both boundary
  points of a native tail.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape Partition)
open Verifier.Transcript (F128)
open Rv64i (Word)
open Ports (keccakFlavour KeccakPortRecord Ram)
open Piop.Keccak (States bitValue position eqAt)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {entries : RecordEntries} {keccak : KeccakShape}

/-! ## The input of a record -/

/-- Bit `k` of a record's flags as a field element. -/
def flagBit (record : KeccakPortRecord) (k : Fin 2) : F128 :=
  if record.flags[k.val]'k.isLt then 1 else 0

/-- **The flagged constants of lane `lane`.** For the short partition, the XOR over the two
flavours of the flavour's initialization constant where its flag is set. The sponge flavours
have no constant.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:85-92`, `RamGatherPoint::add_input` -/
def flagConstant (p : Partition) (record : KeccakPortRecord) (lane : ℕ) : Word :=
  if p = .short then
    (if record.flags[0] then (keccakFlavour false 0).initConstant lane else 0) ^^^
      (if record.flags[1] then (keccakFlavour false 1).initConstant lane else 0)
  else 0

/-- **Lane `lane` of a record's input, read from the RAM.** The XOR of the input ports' words at
that lane (`inputPortWord`), XOR the flagged constants. For a record with at most one flag set
it is `routedInput`, which `routedInput_matches` identifies with the permutation input of an
honest call.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74-113`, `RamGatherPoint::add_input` -/
def inputLane (p : Partition) (record : KeccakPortRecord) (ram : Ram) (lane : ℕ) : Word :=
  ((inputPorts p).map fun entry => inputPortWord p record ram entry lane).foldl (· ^^^ ·) 0 ^^^
    flagConstant p record lane

/-- **The input word of record `j` of corner `c` at lane `l`**: `inputLane` in the RAM before
the record's cycle below the capacity, and zero from the capacity on. -/
def CornerRecords.inputWord (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (c : Fin keccak.partitions.length) (j : ℕ) (l : Fin 25) : Word :=
  if j < g.capacity c then
    inputLane (cornerPartition keccak c) (g.records c j) (ramAt (g.records c j).cycle) l.val
  else 0

/-- **The segment starts read from the RAM.** Instance `j + 2^ℓ c` of segment 0, for an
occupied corner `c`, holds record `j`'s input words bit by bit. Here `ℓ` is the number of low
instance coordinates. Every other instance and segment holds the zero state. As `base`, it is
the segment 0 that Rust's pre-state gathers name.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74-113`, `RamGatherPoint::add_input` -/
def CornerRecords.inputStates (g : CornerRecords keccak entries) (ramAt : ℕ → Ram) : States :=
  fun inst m position =>
    if h : m = 0 ∧ inst / 2 ^ keccak.low < keccak.partitions.length then
      if (g.inputWord ramAt ⟨inst / 2 ^ keccak.low, h.2⟩ (inst % 2 ^ keccak.low)
          ⟨position.val / 64, by omega⟩).getLsbD (position.val % 64) then 1 else 0
    else 0

/-- **The committed read of corner `c`'s flag `k`** at a record point: $\sum_{j < B}
\mathrm{eq}(\rho, j)\, f_k(j)$ over the records below the capacity $B$. The dead record's flags
are zero, so the records past the capacity add nothing.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:258`, `Routing::flag_claims` -/
def CornerRecords.flagRead (g : CornerRecords keccak entries) (c : Fin keccak.partitions.length)
    (record : Fin (cornerLog keccak c) → F128) (k : Fin 2) : F128 :=
  ∑ j ∈ Finset.range (g.capacity c), eqIndex record j * flagBit (g.records c j) k

/-- **Every routed flag claim holds** on the committed records `g`.

Why it is a premise: the opening stage certifies the routed claims against the committed flag
columns.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:258`, `Routing::flag_claims` -/
def RoutedFlagsHold (g : CornerRecords keccak entries) (routed : List (RoutedClaim keccak)) :
    Prop :=
  ∀ c record k value, RoutedClaim.flag c record k value ∈ routed → g.flagRead c record k = value

/-- **Every routed claim holds** on the committed records `g`: the checkpoint claims and the
flag claims.

Why it is a premise: the opening stage certifies the routed claims against the committed
columns.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:438-491`, `Routing::finish` -/
def RoutedClaimsHold (g : CornerRecords keccak entries) (routed : List (RoutedClaim keccak)) :
    Prop :=
  RoutedCheckpointsHold g routed ∧ RoutedFlagsHold g routed

/-! ## Sums -/

/-- A list sum of finite sums is the finite sum of the list sums. -/
theorem list_sum_finsetSum {α β : Type} (L : List α) (s : Finset β) (h : α → β → F128) :
    (L.map fun a => ∑ b ∈ s, h a b).sum = ∑ b ∈ s, (L.map fun a => h a b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- A sum over `List.range n` is the sum over `Finset.range n`. -/
theorem listRange_sum (n : ℕ) (f : ℕ → F128) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

/-- The value of an XOR is the sum of the values. -/
theorem wordValue_xor (bit : Fin 6 → F128) (x y : Word) :
    wordValue bit (x ^^^ y) = wordValue bit x + wordValue bit y := by
  simp only [wordValue, bitOf_xor, mul_add, Finset.sum_add_distrib]

/-- The value of an XOR fold is the accumulator's value plus the sum of the values. -/
theorem wordValue_foldl_xor (bit : Fin 6 → F128) (L : List Word) (acc : Word) :
    wordValue bit (L.foldl (· ^^^ ·) acc) = wordValue bit acc + (L.map (wordValue bit)).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons w L ih =>
    rw [List.foldl_cons, ih, wordValue_xor, List.map_cons, List.sum_cons, add_assoc]

/-! ## One record -/

/-- Every input port of a partition fits in the 25 lanes. -/
theorem inputPorts_fit (p : Partition) :
    ∀ entry ∈ inputPorts p, entry.2.firstSlot + entry.2.words ≤ 25 := by
  cases p <;> decide

/-- An input port's word at a lane is the port word at the lane minus the first slot, inside the
port's lanes. -/
theorem inputPortWord_eq (p : Partition) (record : KeccakPortRecord) (ram : Ram)
    (entry : ℕ × Ext.Port) (lane : ℕ) :
    inputPortWord p record ram entry lane =
      if entry.2.firstSlot ≤ lane ∧ lane < entry.2.firstSlot + entry.2.words then
        portWordAt p record ram entry.1 (lane - entry.2.firstSlot)
      else 0 := by
  unfold inputPortWord portWordAt
  split_ifs <;> rfl

/-- **One input port's share of a record's lane value**: its words, each weighted by the lane
factor at the port's first slot plus the word's index. -/
theorem portLanes_value (p : Partition) (record : KeccakPortRecord) (ram : Ram)
    (lane : Fin 5 → F128) (bit : Fin 6 → F128) (entry : ℕ × Ext.Port)
    (fit : entry.2.firstSlot + entry.2.words ≤ 25) :
    ∑ l : Fin 25, eqIndex lane l.val * wordValue bit (inputPortWord p record ram entry l.val) =
      ((List.range entry.2.words).map fun ℓ => eqIndex lane (entry.2.firstSlot + ℓ) *
        wordValue bit (portWordAt p record ram entry.1 ℓ)).sum := by
  rw [Fin.sum_univ_eq_sum_range
    (fun l => eqIndex lane l * wordValue bit (inputPortWord p record ram entry l)), listRange_sum]
  simp only [inputPortWord_eq, apply_ite (wordValue bit), wordValue_zero, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hs : (Finset.range 25).filter
      (fun l => entry.2.firstSlot ≤ l ∧ l < entry.2.firstSlot + entry.2.words) =
      Finset.Ico entry.2.firstSlot (entry.2.firstSlot + entry.2.words) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hs, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [Nat.add_sub_cancel_left]

/-- The initialization constants vanish past lane 24. -/
theorem initConstant_high (call : Ext.Keccak.Call) {L : ℕ} (h : 25 ≤ L) :
    call.initConstant L = 0 := by
  have h8 : L ≠ 8 := by omega
  have h16 : L ≠ 16 := by omega
  cases call <;> simp [Ext.Keccak.Call.initConstant, h8, h16]

/-- **A flavour's constants over the 25 lanes** are its padding constants over the 32 slots. -/
theorem laneConstant_eq (lane : Fin 5 → F128) (bit : Fin 6 → F128) (call : Ext.Keccak.Call) :
    ∑ l : Fin 25, eqIndex lane l.val * wordValue bit (call.initConstant l.val) =
      laneConstant lane bit call := by
  unfold laneConstant
  rw [Fin.sum_univ_eq_sum_range (fun l => eqIndex lane l * wordValue bit (call.initConstant l)),
    ← Finset.sum_range_add_sum_Ico _ (by norm_num : 25 ≤ 32),
    Finset.sum_eq_zero (s := Finset.Ico 25 32) fun l hl => by
      rw [initConstant_high call (Finset.mem_Ico.1 hl).1, wordValue_zero, mul_zero],
    add_zero]

/-- The value of a word kept by a flag is the flag times the word's value. -/
theorem wordValue_flagged (bit : Fin 6 → F128) (b : Bool) (w : Word) :
    wordValue bit (if b then w else 0) = (if b then 1 else 0) * wordValue bit w := by
  cases b <;> simp [wordValue, bitOf]

/-- **The input ports' value of a record** at a lane and bit point: per input port and port
word, the lane factor times the word's value, in the order of the endpoint's weights. -/
def portsValue (p : Partition) (record : KeccakPortRecord) (ram : Ram) (lane : Fin 5 → F128)
    (bit : Fin 6 → F128) : F128 :=
  ((inputPorts p).map fun entry => ((List.range entry.2.words).map fun ℓ =>
    eqIndex lane (entry.2.firstSlot + ℓ) *
      wordValue bit (portWordAt p record ram entry.1 ℓ)).sum).sum

/-- **The flagged constants' value of a record**: for the short partition, each flag times the
flavour's padding constants. -/
def constantsValue (p : Partition) (record : KeccakPortRecord) (lane : Fin 5 → F128)
    (bit : Fin 6 → F128) : F128 :=
  if p = .short then
    ∑ k : Fin 2, flagBit record k * laneConstant lane bit (keccakFlavour false k)
  else 0

/-- **A record's input lanes at a lane and bit point** are its input ports' value plus its
flagged constants' value. -/
theorem inputLane_value (p : Partition) (record : KeccakPortRecord) (ram : Ram)
    (lane : Fin 5 → F128) (bit : Fin 6 → F128) :
    checkpointRowValue lane bit (fun l => inputLane p record ram l.val) =
      portsValue p record ram lane bit + constantsValue p record lane bit := by
  unfold checkpointRowValue inputLane
  simp only [wordValue_xor, wordValue_foldl_xor, wordValue_zero, zero_add, List.map_map,
    mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Function.comp_def, ← List.sum_map_mul_left]
    rw [← list_sum_finsetSum]
    unfold portsValue
    congr 1
    refine List.map_congr_left fun entry mem => ?_
    exact portLanes_value p record ram lane bit entry (inputPorts_fit p entry mem)
  · unfold constantsValue flagConstant
    by_cases hs : p = .short
    · simp only [hs, ↓reduceIte]
      have b0 : flagBit record 0 = if record.flags[0] then 1 else 0 := rfl
      have b1 : flagBit record 1 = if record.flags[1] then 1 else 0 := rfl
      rw [Fin.sum_univ_two, ← laneConstant_eq, ← laneConstant_eq, b0, b1]
      simp only [wordValue_xor, wordValue_flagged, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => by ring)
        (Finset.sum_congr rfl fun l _ => by ring)
    · simp only [hs, ↓reduceIte]
      simp [wordValue, bitOf]

/-! ## The layout -/

/-- **The value of segment `m` from a word layout.** If instance `j + 2^ℓ c` of segment `m`
holds the words `W c j` bit by bit, segment `m`'s value at a point is the sum over corners of the
corner factor times the low-weighted row values of `W`. -/
theorem segmentValue_of_words (nonempty : keccak.partitions ≠ []) (start : States) (m : ℕ)
    (W : Fin keccak.partitions.length → ℕ → Fin 25 → Word)
    (layout : ∀ (c : Fin keccak.partitions.length) (j : ℕ), j < 2 ^ keccak.low →
      ∀ (l : Fin 25) (z : Fin 64),
        (bitValue (start (j + 2 ^ keccak.low * c.val) m (position l z)) : F128) =
          bitOf (W c j l) z.val)
    (point : Fin (keccak.instanceLog + 12) → F128) :
    segmentValue keccak start point m =
      ∑ c, topFactor (openingPointOf keccak point).top c.val *
        ∑ j ∈ Finset.range (2 ^ keccak.low), eqIndex (openingPointOf keccak point).low j *
          checkpointRowValue (openingPointOf keccak point).lane (openingPointOf keccak point).bit
            (W c j) := by
  set o := openingPointOf keccak point with ho
  unfold segmentValue segmentValueAt
  have inner : ∀ (l : Fin 25) (z : Fin 64),
      ∑ i : Fin (2 ^ keccak.instanceLog), eqAt (instancePart keccak point) i.val *
          bitValue (start i m (position l z)) =
        ∑ c, topFactor o.top c.val * ∑ j ∈ Finset.range (2 ^ keccak.low),
          eqIndex o.low j * bitOf (W c j l) z.val := by
    intro l z
    rw [sum_instance_blocks keccak nonempty point
      (fun i => bitValue (start i m (position l z)))]
    exact Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun j hj => by
      rw [layout c j (Finset.mem_range.1 hj) l z])
  rw [← ho]
  simp only [inner]
  simp only [checkpointRowValue, wordValue, eqAt_eq_eqIndex, Finset.mul_sum, Finset.sum_range]
  rw [sum_reorder4 (Finset.univ : Finset (Fin 64))]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => by ring

/-- Segment 0 of `inputStates` holds the input words bit by bit. -/
theorem CornerRecords.inputStates_layout (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (c : Fin keccak.partitions.length) {j : ℕ} (hj : j < 2 ^ keccak.low) (l : Fin 25)
    (z : Fin 64) :
    (bitValue (g.inputStates ramAt (j + 2 ^ keccak.low * c.val) 0 (position l z)) : F128) =
      bitOf (g.inputWord ramAt c j l) z.val := by
  have hq : (j + 2 ^ keccak.low * c.val) / 2 ^ keccak.low = c.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hr : (j + 2 ^ keccak.low * c.val) % 2 ^ keccak.low = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hl : (64 * l.val + z.val) / 64 = l.val := by omega
  have hz : (64 * l.val + z.val) % 64 = z.val := by omega
  unfold CornerRecords.inputStates
  rw [dite_eq_left ⟨rfl, by rw [hq]; exact c.isLt⟩]
  simp only [position, hl, hz, hq, hr, Fin.eta]
  by_cases hb : (g.inputWord ramAt c j l).getLsbD z.val <;> simp [hb, bitValue, bitOf]

/-- The first `cornerLog c` low coordinates, padded, are the corner's record point. -/
theorem lowPrefix_cornerLog (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) :
    lowPrefix o.low (cornerLog keccak c) = cornerRecordPoint o c := by
  funext i
  simp only [lowPrefix, cornerRecordPoint,
    dite_eq_left (lt_of_lt_of_le i.isLt (cornerLog_le_low keccak c))]

/-- **One corner's share of segment 0**: the extension factor times the record-weighted input
values below the capacity. -/
theorem CornerRecords.inputCorner (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) :
    ∑ j ∈ Finset.range (2 ^ keccak.low),
        eqIndex o.low j * checkpointRowValue o.lane o.bit (g.inputWord ramAt c j) =
      extensionFactor o.low (cornerLog keccak c) *
        ∑ j ∈ Finset.range (g.capacity c), eqIndex (cornerRecordPoint o c) j *
          checkpointRowValue o.lane o.bit (fun l => inputLane (cornerPartition keccak c)
            (g.records c j) (ramAt (g.records c j).cycle) l.val) := by
  have hcap := g.capacity_le c
  have hkl : 2 ^ cornerLog keccak c ≤ 2 ^ keccak.low :=
    Nat.pow_le_pow_right (by norm_num) (cornerLog_le_low keccak c)
  rw [← Finset.sum_range_add_sum_Ico _ (hcap.trans hkl), Finset.mul_sum]
  have dead : ∑ j ∈ Finset.Ico (g.capacity c) (2 ^ keccak.low),
      eqIndex o.low j * checkpointRowValue o.lane o.bit (g.inputWord ramAt c j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hw : g.inputWord ramAt c j = fun _ => 0 := funext fun l => by
        simp [CornerRecords.inputWord, Nat.not_lt.2 (Finset.mem_Ico.1 hj).1]
      simp [hw, checkpointRowValue, wordValue, bitOf]
  rw [dead, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have hw : g.inputWord ramAt c j = fun l => inputLane (cornerPartition keccak c)
      (g.records c j) (ramAt (g.records c j).cycle) l.val :=
    funext fun l => by simp [CornerRecords.inputWord, hj]
  have e : eqIndex o.low j =
      eqIndex (cornerRecordPoint o c) j * extensionFactor o.low (cornerLog keccak c) :=
    eqIndex_prefix o.low (cornerLog_le_low keccak c) (lt_of_lt_of_le hj hcap)
  rw [hw, e]
  ring

/-- **The records' input port words, corner by corner.** -/
theorem inputValue_corners (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (o : OpeningPoint keccak) :
    inputValue keccak g.tables g.records ramAt o =
      ∑ c, cornerFactor keccak o.low o.top c *
        ∑ r ∈ Finset.range (g.capacity c), eqIndex (cornerRecordPoint o c) r *
          portsValue (cornerPartition keccak c) (g.records c r) (ramAt (g.records c r).cycle)
            o.lane o.bit := by
  unfold inputValue portsValue
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [CornerRecords.tables_live, lowPrefix_cornerLog, Finset.mul_sum, ← mul_assoc,
    ← List.sum_map_mul_left]
  simp only [← list_sum_finsetSum]
  refine congrArg List.sum (List.map_congr_left fun entry _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun ℓ _ => ?_)
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **The constants of an input endpoint, corner by corner**, when the short flags are the
committed flag reads at the corner's record point. -/
theorem inputConstants_corners (g : CornerRecords keccak entries) (o : OpeningPoint keccak)
    (flags : Fin keccak.partitions.length → Fin 2 → F128)
    (read : ∀ c, cornerPartition keccak c = .short →
      ∀ k, flags c k = g.flagRead c (cornerRecordPoint o c) k)
    (c : Fin keccak.partitions.length) :
    inputConstants keccak o flags c =
      cornerFactor keccak o.low o.top c *
        ∑ r ∈ Finset.range (g.capacity c), eqIndex (cornerRecordPoint o c) r *
          constantsValue (cornerPartition keccak c) (g.records c r) o.lane o.bit := by
  unfold inputConstants constantsValue
  split_ifs with hs
  · simp only [read c hs, CornerRecords.flagRead, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
  · simp

/-- **Segment 0 read from the RAM follows `InputLayout`.** At every boundary point whose short
input flags are the committed flag reads at the point's record coordinates, segment 0 of
`inputStates` is the records' RAM input words minus the flagged constants.

Why the premise: Rust's input endpoint adds the constants at the flags it is given
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:85-92`), and segment 0 adds them at
the committed flags. They agree when the flags are the committed reads, which the routed flag
claims assert (`RoutedFlagsHold`). Sponge corners have no constants.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74-113`, `RamGatherPoint::add_input` -/
theorem CornerRecords.inputLayout (g : CornerRecords keccak entries) (ramAt : ℕ → Ram)
    (nonempty : keccak.partitions ≠ []) (flags : Fin keccak.partitions.length → Fin 2 → F128)
    (p : Fin (keccak.instanceLog + 12) → F128)
    (read : ∀ c, cornerPartition keccak c = .short →
      ∀ k, flags c k = g.flagRead c (cornerRecordPoint (openingPointOf keccak p) c) k) :
    InputLayout g ramAt (g.inputStates ramAt) flags p := by
  unfold InputLayout
  rw [segmentValue_of_words nonempty _ 0 (g.inputWord ramAt)
      (fun c _ hj l z => g.inputStates_layout ramAt c hj l z),
    CharTwo.sub_eq_add, inputValue_corners,
    Finset.sum_congr rfl fun c _ => inputConstants_corners g _ flags read c,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [g.inputCorner ramAt, cornerFactor, ← mul_add, ← Finset.sum_add_distrib]
  simp only [inputLane_value, mul_add, Finset.sum_add_distrib]
  ring

/-- **A native tail's middle record point is its output record point.** At every corner, the
record coordinates of the middle opening are those of the output opening: both are the first
coordinates of the `KeccakLow` draw. So the output flags, claimed and routed at the output
record point, are the flags at the middle opening's record point that the middle input endpoint
needs (`InputLayout`).

Without the tail the two points are unrelated: a claims value whose middle opening has other low
coordinates than its output opening has other flags at the two points.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:457` (the middle input endpoint takes the
output flags), `crates/binary-jolt-verifier/src/stages/link/keccak.rs:490` (the output flags are
routed at the output record point) -/
theorem cornerRecordPoint_middle {params : Piop.Keccak.Params F128}
    (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims)
    (c : Fin keccak.partitions.length) :
    cornerRecordPoint (checkedOpenings keccak run.claims split).middle c =
      fun i => (checkedOpenings keccak run.claims split).output.record c i.val := by
  funext i
  have hlow := lt_of_lt_of_le i.isLt (cornerLog_le_low keccak c)
  simp only [cornerRecordPoint, checkedMiddle_low run split]
  rw [checkedOutput_record run split c i.val (lt_of_lt_of_le hlow (low_le_instanceLog keccak))]
  exact ((congrArg (Fin.append run.low run.top) (Fin.ext rfl)).trans
    (Fin.append_left run.low run.top ⟨i.val, hlow⟩)).symm

/-- **True routed flag claims give the layout at both boundary points of a native tail.** At
the middle opening the input flags are the output flags, routed at the output record point,
which is the middle record point (`cornerRecordPoint_middle`). At the input opening they are the
short flags, routed at the input record point.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:450-458`, `Routing::finish` -/
theorem CornerRecords.layouts_of_routed {params : Piop.Keccak.Params F128}
    (g : CornerRecords keccak entries) (ramAt : ℕ → Ram) (nonempty : keccak.partitions ≠ [])
    (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims)
    (flagsHold : RoutedFlagsHold g
      (routedOf split.targets run.outputs (checkedOpenings keccak run.claims split))) :
    InputLayout g ramAt (g.inputStates ramAt) run.outputs.flags (boundaryPoint split.middle) ∧
      InputLayout g ramAt (g.inputStates ramAt)
        (fun c => if cornerPartition keccak c = .short then split.targets.shortFlags else 0)
        (boundaryPoint run.claims.inputs) := by
  refine ⟨g.inputLayout ramAt nonempty _ _ fun c _ k => ?_,
    g.inputLayout ramAt nonempty _ _ fun c hs k => ?_⟩
  · rw [← flagsHold c
      (fun i => (checkedOpenings keccak run.claims split).output.record c i.val) k
      (run.outputs.flags c k) (List.mem_append_right _ (List.mem_flatMap.2
        ⟨c, List.mem_finRange c, by fin_cases k <;> simp [flagPair]⟩))]
    exact congrArg (fun ρ => g.flagRead c ρ k) (cornerRecordPoint_middle run split c).symm
  · rw [ite_eq_left hs]
    refine (flagsHold c _ k _ ?_).symm
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨c, List.mem_finRange c, List.mem_append_left _ ?_⟩))
    rw [ite_eq_left hs]
    fin_cases k <;> simp [flagPair, checkedOpenings]

end BinaryJoltQed.Piop.Keccak.Link
