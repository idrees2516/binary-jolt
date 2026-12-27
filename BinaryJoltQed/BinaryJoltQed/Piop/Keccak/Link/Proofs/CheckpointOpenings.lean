import BinaryJoltQed.Piop.Keccak.Link.Endpoints
import BinaryJoltQed.Piop.Keccak.Link.Proofs.SplitCheckpoint
import BinaryJoltQed.Piop.Keccak.Link.Proofs.OutputPoints
import BinaryJoltQed.Piop.Keccak.Proofs.PackedProduct

/-!
# The checkpoint side of a split from the corner checkpoint openings

Rust hands each partition's checkpoint value to one claim on the partition's committed
checkpoint columns. The claim reads the opening's record, lane and bit coordinates. Its value is
the checkpoint value plus the dead record's padding times the suffix mass: the weight of the
records from the capacity to the end of the partition's cube. The opening stage certifies the
claim.

This module proves that these claims give `CheckpointSideOpened`. The premise that joins the two
sides is the layout of the GKR's segment-1 starts. Instance `j + 2^ℓ c` holds corner `c`'s
committed checkpoint at record `j` below the capacity, and the dead checkpoint elsewhere. Here
`ℓ` is the number of low instance coordinates. This is the layout that Rust's GKR witness uses.

## Main definitions

* `CornerRecords.checkpointWord`: the checkpoint word of the joint layout at a corner's record.
* `CheckpointLayout`: the GKR's segment-1 starts follow that layout.
* `CornerRecords.checkpointRead`, `CornerRecords.suffixMass`: the committed read and the suffix
  mass of a corner's checkpoint claim.
* `CheckpointClaimsHold`: every corner's checkpoint claim holds.

## Main statements

* `CornerRecords.suffixMass_eq_one_add`: the suffix mass in Rust's form.
* `checkpointSideOpened_of_claims`: the claims give `CheckpointSideOpened`.
* `checkedCheckpoints_of_claims`: the claims of both openings give `CheckedCheckpoints`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Rv64i (Word)
open Piop.Keccak (States eqAt bitValue position)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {entries : RecordEntries}

/-- **The admitted capacity of corner `c`**, read through its records: the capacity of the
partition's record entry in the header (`cornerCapacity`).
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs:83`,
`RecordEntries::capacity` -/
abbrev CornerRecords.capacity {keccak : KeccakShape} (_g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) : ℕ :=
  cornerCapacity keccak entries c

/-! ## The claims and the layout -/

/-- **The checkpoint word at record `j` of corner `c`, lane `l`.** Below the capacity it is the
committed checkpoint of the record. From the capacity on it is the dead record's checkpoint, as
the GKR pads with the dead state.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
def CornerRecords.checkpointWord {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (j : ℕ) (l : Fin 25) : Word :=
  if j < g.capacity c then (g.records c j).s12[l.val]'(by omega)
  else Ports.deadCheckpoint[l.val]'(by omega)

/-- **The GKR's segment-1 starts follow the checkpoint layout.** Instance `j + 2^ℓ c` holds
corner `c`'s checkpoint word at record `j`, bit by bit. Here `ℓ` is the number of low instance
coordinates and `j < 2^ℓ`.

Why it is a premise: no verifier check compares the GKR's states with the committed columns.
The split check and the checkpoint claims together tie the opening to this layout. It is the
layout of Rust's GKR witness.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
def CheckpointLayout {keccak : KeccakShape} (g : CornerRecords keccak entries) (start : States) :
    Prop :=
  ∀ (c : Fin keccak.partitions.length) (j : ℕ), j < 2 ^ keccak.low → ∀ (l : Fin 25) (z : Fin 64),
    (bitValue (start (j + 2 ^ keccak.low * c.val) 1 (position l z)) : F128) =
      bitOf (g.checkpointWord c j l) z.val

/-- **The value of one record's 25 checkpoint words** at the lane and bit point: the sum over the
lanes of the lane equality factor times the word's value at the bit point.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:352-356`, `Routing::checkpoint_claim` -/
def checkpointRowValue (lane : Fin 5 → F128) (bit : Fin 6 → F128) (words : Fin 25 → Word) :
    F128 :=
  ∑ l : Fin 25, eqIndex lane l.val * wordValue bit (words l)

/-- **The record point of corner `c`**: the first `cornerLog c` low coordinates of an opening.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:446-448`, `Routing::finish` -/
def cornerRecordPoint {keccak : KeccakShape} (o : OpeningPoint keccak)
    (c : Fin keccak.partitions.length) : Fin (cornerLog keccak c) → F128 :=
  fun i => o.low ⟨i.val, lt_of_lt_of_le i.isLt (cornerLog_le_low keccak c)⟩

/-- **The committed read of corner `c`'s checkpoint claim**: $\sum_{j < B} \mathrm{eq}(\rho, j)
\, C(j)$. Here $B$ is the capacity, $\rho$ the record point and $C(j)$ the value of record `j`'s
committed checkpoint. Only committed cells enter it. Rust reads it span by span.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
def CornerRecords.checkpointRead {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) : F128 :=
  ∑ j ∈ Finset.range (g.capacity c), eqIndex (cornerRecordPoint o c) j *
    checkpointRowValue o.lane o.bit fun l => (g.records c j).s12[l.val]'(by omega)

/-- **The suffix mass of corner `c`**: $\sum_{B \le j < 2^k} \mathrm{eq}(\rho, j)$, the weight
of the records past the capacity $B$ in the corner's cube of exponent $k$.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:119`,
`RecordPieces::suffix_mass` -/
def CornerRecords.suffixMass {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) : F128 :=
  ∑ j ∈ Finset.Ico (g.capacity c) (2 ^ cornerLog keccak c), eqIndex (cornerRecordPoint o c) j

/-- **Every corner's checkpoint claim holds** at the opening `point`. Corner `c`'s committed read
is its checkpoint value plus the suffix mass times the dead record's padding.

Why it is a premise: Rust hands these claims to the opening stage, which certifies them.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:362-365`, `Routing::checkpoint_claim` -/
def CheckpointClaimsHold {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (point : Fin (keccak.instanceLog + 12) → F128) (targets : BoundaryTargets keccak) : Prop :=
  ∀ c, g.checkpointRead (openingPointOf keccak point) c =
    targets.checkpoints c + g.suffixMass (openingPointOf keccak point) c *
      checkpointPadding (openingPointOf keccak point).lane (openingPointOf keccak point).bit

/-! ## Equality factors -/

/-- The GKR's equality factor is `eqIndex`: in characteristic two, $1 - r = 1 + r$. -/
theorem eqAt_eq_eqIndex {n : ℕ} (r : Fin n → F128) (b : ℕ) : eqAt r b = eqIndex r b := by
  unfold eqAt eqIndex
  simp only [CharTwo.sub_eq_add]

/-- **The equality factors of a cube sum to one.** -/
theorem sum_eqIndex {n : ℕ} (r : Fin n → F128) :
    ∑ j ∈ Finset.range (2 ^ n), eqIndex r j = 1 := by
  simp only [← eqAt_eq_eqIndex]
  rw [Finset.sum_range]
  exact sum_eqAt_one r

/-- **A low index below `2^k` splits off the zero-extension factor.** Its equality factor at the
low point is the factor at the first `k` coordinates times `extensionFactor low k`. -/
theorem eqIndex_prefix {n k : ℕ} (low : Fin n → F128) (hk : k ≤ n) {j : ℕ} (hj : j < 2 ^ k) :
    eqIndex low j =
      eqIndex (fun i : Fin k => low ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) j *
        extensionFactor low k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have ext : extensionFactor low k = ∏ i : Fin m, (1 + low (Fin.natAdd k i)) := by
    unfold extensionFactor
    rw [Fin.prod_univ_add, Finset.prod_eq_one fun i _ => by simp [not_le.2 i.isLt], one_mul]
    exact Finset.prod_congr rfl fun i _ => by simp
  rw [ext]
  unfold eqIndex
  rw [Fin.prod_univ_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have high : j.testBit (k + i.val) = false := Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [high]

/-- `eqIndex` does not see a cast of the coordinates. -/
theorem eqIndex_cast {a b : ℕ} (h : b = a) (f : Fin a → F128) (j : ℕ) :
    eqIndex (fun i : Fin b => f (Fin.cast h i)) j = eqIndex f j := by
  subst h
  rfl

/-- A sum over `n * m` indices splits into `m` blocks of `n`. -/
theorem sum_range_mul_blocks (n m : ℕ) (f : ℕ → F128) :
    ∑ i ∈ Finset.range (n * m), f i = ∑ c ∈ Finset.range m, ∑ j ∈ Finset.range n, f (j + n * c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [Nat.add_comm]

/-- **A sum over three nested sums moves its outer two sums inside.** -/
theorem sum_reorder4 {α β γ δ : Type} (sa : Finset α) (sb : Finset β) (sc : Finset γ)
    (sd : Finset δ) (f : α → β → γ → δ → F128) :
    ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, f a b c d =
      ∑ c ∈ sc, ∑ d ∈ sd, ∑ b ∈ sb, ∑ a ∈ sa, f a b c d := by
  calc _ = ∑ a ∈ sa, ∑ c ∈ sc, ∑ d ∈ sd, ∑ b ∈ sb, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ sc, ∑ a ∈ sa, ∑ d ∈ sd, ∑ b ∈ sb, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ sc, ∑ d ∈ sd, ∑ a ∈ sa, ∑ b ∈ sb, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

/-! ## The joint instance splits into corners -/

/-- **An occupied shape has one corner per value of the partition coordinate.** -/
theorem partitions_length_eq (keccak : KeccakShape) (nonempty : keccak.partitions ≠ []) :
    keccak.partitions.length = 2 ^ keccak.top.toNat := by
  obtain ⟨short, sponge, _⟩ := keccak
  cases short <;> cases sponge <;> simp_all [KeccakShape.partitions, KeccakShape.top]

/-- The instance coordinates of a boundary point are its low coordinates, then its partition
coordinate. -/
theorem instancePart_eq (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128) :
    instancePart keccak point = fun i => Fin.append (openingPointOf keccak point).low
      (openingPointOf keccak point).top (Fin.cast (low_add_top keccak).symm i) := by
  funext i
  obtain ⟨i, hi⟩ := i
  by_cases hl : i < keccak.low
  · have h : Fin.cast (low_add_top keccak).symm ⟨i, hi⟩ =
        Fin.castAdd keccak.top.toNat ⟨i, hl⟩ := rfl
    rw [h, Fin.append_left]
    rfl
  · have := low_add_top keccak
    have h : Fin.cast (low_add_top keccak).symm ⟨i, hi⟩ =
        Fin.natAdd keccak.low ⟨i - keccak.low, by omega⟩ := Fin.ext (by simp; omega)
    rw [h, Fin.append_right]
    simp only [instancePart, openingPointOf]
    congr 1
    ext
    simp
    omega

/-- **The instance equality factor splits into the low and partition factors.** -/
theorem eqIndex_instancePart (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128)
    {j : ℕ} (hj : j < 2 ^ keccak.low) (c : ℕ) :
    eqIndex (instancePart keccak point) (j + 2 ^ keccak.low * c) =
      eqIndex (openingPointOf keccak point).low j * eqIndex (openingPointOf keccak point).top c := by
  rw [instancePart_eq, eqIndex_cast, Nat.add_comm j, eqIndex_append _ _ _ _ hj]

/-- **A sum over the joint instances splits into corners.** Instance `j + 2^ℓ c` is record `j`
of corner `c`. Its weight is the corner factor times the low equality factor. -/
theorem sum_instance_blocks (keccak : KeccakShape) (nonempty : keccak.partitions ≠ [])
    (point : Fin (keccak.instanceLog + 12) → F128) (F : ℕ → F128) :
    ∑ i : Fin (2 ^ keccak.instanceLog), eqAt (instancePart keccak point) i.val * F i.val =
      ∑ c : Fin keccak.partitions.length, topFactor (openingPointOf keccak point).top c.val *
        ∑ j ∈ Finset.range (2 ^ keccak.low),
          eqIndex (openingPointOf keccak point).low j * F (j + 2 ^ keccak.low * c.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => eqAt (instancePart keccak point) i * F i),
    show 2 ^ keccak.instanceLog = 2 ^ keccak.low * 2 ^ keccak.top.toNat by
      rw [← pow_add, low_add_top],
    sum_range_mul_blocks,
    Fin.sum_univ_eq_sum_range (fun c => topFactor (openingPointOf keccak point).top c *
      ∑ j ∈ Finset.range (2 ^ keccak.low),
        eqIndex (openingPointOf keccak point).low j * F (j + 2 ^ keccak.low * c)),
    partitions_length_eq keccak nonempty]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [eqAt_eq_eqIndex, eqIndex_instancePart keccak point (Finset.mem_range.1 hj), topFactor]
  ring

/-! ## One corner -/

/-- The dead checkpoint's words 25 to 31 are zero. -/
theorem deadCheckpoint_high {l : ℕ} (h25 : 25 ≤ l) (h32 : l < 32) :
    Ports.deadCheckpoint[l] = 0 := by
  unfold Ports.deadCheckpoint
  simp [Array.getD, Nat.not_lt.2 h25]

/-- A zero word has value zero. -/
theorem wordValue_zero (bit : Fin 6 → F128) : wordValue bit 0 = 0 := by
  simp [wordValue, bitOf]

/-- **The dead record's row value is the padding.** The padding sums 32 lane slots, and the dead
checkpoint's words past lane 25 are zero. -/
theorem checkpointRowValue_dead (lane : Fin 5 → F128) (bit : Fin 6 → F128) :
    checkpointRowValue lane bit (fun l => Ports.deadCheckpoint[l.val]'(by omega)) =
      checkpointPadding lane bit := by
  let G : ℕ → F128 := fun l =>
    if h : l < 32 then eqIndex lane l * wordValue bit Ports.deadCheckpoint[l] else 0
  have hG : ∀ n (hn : n ≤ 32), ∑ l : Fin n, eqIndex lane l.val *
      wordValue bit (Ports.deadCheckpoint[l.val]'(lt_of_lt_of_le l.isLt hn)) =
        ∑ l ∈ Finset.range n, G l := by
    intro n hn
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun l _ => by simp [G, lt_of_lt_of_le l.isLt hn]
  have h25 : checkpointRowValue lane bit (fun l => Ports.deadCheckpoint[l.val]'(by omega)) =
      ∑ l ∈ Finset.range 25, G l := hG 25 (by norm_num)
  have h32 : checkpointPadding lane bit = ∑ l ∈ Finset.range 32, G l := hG 32 le_rfl
  rw [h25, h32, ← Finset.sum_range_add_sum_Ico G (by norm_num : 25 ≤ 32)]
  have zero : ∑ l ∈ Finset.Ico 25 32, G l = 0 := Finset.sum_eq_zero fun l hl => by
    obtain ⟨h25, h32⟩ := Finset.mem_Ico.1 hl
    simp only [G, h32, dite_true, deadCheckpoint_high h25 h32]
    rw [wordValue_zero, mul_zero]
  rw [zero, add_zero]

/-- **The suffix mass in Rust's form**: one plus the mass of the records below the capacity.
The equality factors of the cube sum to one. In characteristic two, one minus a mass is one plus
it. Rust sums the mass below the capacity span by span.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:119`,
`RecordPieces::suffix_mass` -/
theorem CornerRecords.suffixMass_eq_one_add {keccak : KeccakShape}
    (g : CornerRecords keccak entries) (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) :
    g.suffixMass o c = 1 + ∑ j ∈ Finset.range (g.capacity c), eqIndex (cornerRecordPoint o c) j := by
  have total := sum_eqIndex (cornerRecordPoint o c)
  rw [← Finset.sum_range_add_sum_Ico _ (g.capacity_le c)] at total
  unfold CornerRecords.suffixMass
  rw [← total, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **One corner's share of the segment-1 value.** Corner `c`'s checkpoint words, weighted by the
low equality factors over all $2^\ell$ low indices, give the corner's term of the checkpoint
side: the extension factor times the checkpoint value, plus one plus that factor times the
padding. The premise is corner `c`'s checkpoint claim. -/
theorem cornerSum_eq {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) (value : F128)
    (claim : g.checkpointRead o c = value + g.suffixMass o c * checkpointPadding o.lane o.bit) :
    ∑ j ∈ Finset.range (2 ^ keccak.low),
        eqIndex o.low j * checkpointRowValue o.lane o.bit (g.checkpointWord c j) =
      extensionFactor o.low (cornerLog keccak c) * value +
        (1 + extensionFactor o.low (cornerLog keccak c)) * checkpointPadding o.lane o.bit := by
  have hk := cornerLog_le_low keccak c
  have hcap := g.capacity_le c
  have hkl : 2 ^ cornerLog keccak c ≤ 2 ^ keccak.low := Nat.pow_le_pow_right (by norm_num) hk
  have e : ∀ j < 2 ^ cornerLog keccak c, eqIndex o.low j =
      eqIndex (cornerRecordPoint o c) j * extensionFactor o.low (cornerLog keccak c) :=
    fun j hj => eqIndex_prefix o.low hk hj
  have hlow := sum_eqIndex o.low
  rw [← Finset.sum_range_add_sum_Ico _ (hcap.trans hkl)] at hlow
  have hrec := sum_eqIndex (cornerRecordPoint o c)
  rw [← Finset.sum_range_add_sum_Ico _ hcap] at hrec
  have hL : ∑ j ∈ Finset.range (g.capacity c), eqIndex o.low j =
      extensionFactor o.low (cornerLog keccak c) *
        ∑ j ∈ Finset.range (g.capacity c), eqIndex (cornerRecordPoint o c) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [e j (lt_of_lt_of_le (Finset.mem_range.1 hj) hcap), mul_comm]
  have hread : ∑ j ∈ Finset.range (g.capacity c),
      eqIndex o.low j * checkpointRowValue o.lane o.bit (g.checkpointWord c j) =
        extensionFactor o.low (cornerLog keccak c) * g.checkpointRead o c := by
    unfold CornerRecords.checkpointRead
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have hw : g.checkpointWord c j = fun l => (g.records c j).s12[l.val]'(by omega) :=
      funext fun l => by simp [CornerRecords.checkpointWord, hj]
    rw [hw, e j (lt_of_lt_of_le hj hcap)]
    ring
  have hdead : ∑ j ∈ Finset.Ico (g.capacity c) (2 ^ keccak.low),
      eqIndex o.low j * checkpointRowValue o.lane o.bit (g.checkpointWord c j) =
        (∑ j ∈ Finset.Ico (g.capacity c) (2 ^ keccak.low), eqIndex o.low j) *
          checkpointPadding o.lane o.bit := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := (Finset.mem_Ico.1 hj).1
    have hw : g.checkpointWord c j = fun l => Ports.deadCheckpoint[l.val]'(by omega) :=
      funext fun l => by simp [CornerRecords.checkpointWord, Nat.not_lt.2 hj]
    rw [hw, checkpointRowValue_dead]
  have two : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [← Finset.sum_range_add_sum_Ico _ (hcap.trans hkl), hread, hdead]
  unfold CornerRecords.suffixMass at claim
  linear_combination extensionFactor o.low (cornerLog keccak c) * claim +
    checkpointPadding o.lane o.bit * hlow - checkpointPadding o.lane o.bit * hL -
    extensionFactor o.low (cornerLog keccak c) * checkpointPadding o.lane o.bit * hrec +
    (extensionFactor o.low (cornerLog keccak c) *
        (∑ j ∈ Finset.Ico (g.capacity c) (2 ^ cornerLog keccak c), eqIndex (cornerRecordPoint o c) j) *
        checkpointPadding o.lane o.bit -
      extensionFactor o.low (cornerLog keccak c) * checkpointPadding o.lane o.bit) * two

/-! ## The checkpoint side -/

/-- **The checkpoint claims certify the checkpoint side of a split.** Suppose the GKR's segment-1
starts follow the checkpoint layout, and every corner's checkpoint claim holds at the opening.
Then the checkpoint side equals segment 1's value at the opening, which is
`CheckpointSideOpened`.

Why each premise: `nonempty` holds because Rust builds the Keccak routing only for an occupied
partition. `layout` is the layout of the GKR witness, which no check compares with the columns.
`claims` holds because the opening stage certifies Rust's checkpoint claims.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:464-466`, `Routing::finish` -/
theorem checkpointSideOpened_of_claims {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (start : States) (nonempty : keccak.partitions ≠ []) (layout : CheckpointLayout g start)
    (point : Fin (keccak.instanceLog + 12) → F128) (targets : BoundaryTargets keccak)
    (claims : CheckpointClaimsHold g point targets) :
    CheckpointSideOpened keccak start point targets := by
  unfold CheckpointSideOpened
  set o := openingPointOf keccak point with ho
  calc splitCheckpoint keccak o targets
      = ∑ c, topFactor o.top c.val * ∑ j ∈ Finset.range (2 ^ keccak.low),
          eqIndex o.low j * checkpointRowValue o.lane o.bit (g.checkpointWord c j) :=
        Finset.sum_congr rfl fun c _ => by rw [cornerSum_eq g o c _ (claims c)]
    _ = segmentValue keccak start point 1 := by
        unfold segmentValue segmentValueAt
        have inner : ∀ (l : Fin 25) (z : Fin 64),
            ∑ i : Fin (2 ^ keccak.instanceLog), eqAt (instancePart keccak point) i.val *
                bitValue (start i 1 (position l z)) =
              ∑ c, topFactor o.top c.val * ∑ j ∈ Finset.range (2 ^ keccak.low),
                eqIndex o.low j * bitOf (g.checkpointWord c j l) z.val := by
          intro l z
          rw [sum_instance_blocks keccak nonempty point
            (fun i => bitValue (start i 1 (position l z)))]
          exact Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun j hj => by
            rw [layout c j (Finset.mem_range.1 hj) l z])
        simp only [inner]
        simp only [checkpointRowValue, wordValue, eqAt_eq_eqIndex, Finset.mul_sum,
          Finset.sum_range]
        rw [sum_reorder4 (Finset.univ : Finset (Fin 64))]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The checkpoint claims of both openings certify both checkpoint sides.** This discharges
`CheckedCheckpoints` from Rust's checkpoint claims at the middle and input openings. -/
theorem checkedCheckpoints_of_claims {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (g : CornerRecords keccak entries) (start : States) (nonempty : keccak.partitions ≠ [])
    (layout : CheckpointLayout g start)
    (middle : CheckpointClaimsHold g (boundaryPoint split.middle) split.targets.middle)
    (inputs : CheckpointClaimsHold g (boundaryPoint claims.inputs) split.targets.inputs) :
    CheckedCheckpoints keccak split start :=
  ⟨checkpointSideOpened_of_claims g start nonempty layout _ _ middle,
    checkpointSideOpened_of_claims g start nonempty layout _ _ inputs⟩

end BinaryJoltQed.Piop.Keccak.Link
