import BinaryJoltQed.Piop.Keccak.Link.Proofs.PortBridge

/-!
# The endpoint lane weights, weight by weight

An endpoint's lane weights on a corner add up its weights at each record, port, lane and bit.
This module splits that sum back into the endpoint's weights. The port sums of the corners under
the endpoint's lane weights become a sum over the weights. Each weight then contributes, on its
own corner, its value at each live record and bit times the bits of the record's word at the
weight's offset.

## Main definitions

* `weightLaneWeights`: the lane weights of one weight on one corner.
* `accessBits`, `offsetBits`: bit `z` of the word that a record's lanes place at an offset.

## Main statements

* `sum_laneSum_endpointLaneWeights`: the port sums split into one sum per weight.
* `laneSum_weightLaneWeights`: one weight's port sum, by live record and bit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Rv64i (Word)
open Ledger.Full (KeccakShape Partition)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (OffsetWeight liveWeight)
open Ports (PortAccess KeccakPortRecord)
open Ports.Epoch1 (CommittedRecord LaneWeights laneSum)
open Straddle (wordBits)

/-- **The lane weights of one weight on corner `c`.** At the record, port, lane and bit, it is
the weight's live value when the weight sits on corner `c` at that port and lane's offset. It is
zero elsewhere. -/
def weightLaneWeights (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (w : OffsetWeight) : LaneWeights F128 := fun r port lane z =>
  if w.provider = c.val ∧
      w.offset = weightOffset (writerWords (cornerPartition keccak c)) port lane then
    liveWeight w.table w.weight r z
  else 0

/-- **Bit `z` of the word a list of accesses places at offset `o`.** It adds, over the accesses
and their lanes whose offset is `o`, bit `z` of the word that `wordOf` assigns to that lane.
Offsets use the width `width`. When lanes are below the width, at most one lane has offset `o`. -/
def accessBits (width : ℕ) (accesses : List PortAccess) (wordOf : PortAccess → ℕ → Word)
    (o z : ℕ) : F128 :=
  ∑ p : Fin accesses.length, ∑ lane ∈ Finset.range accesses[p].words,
    if o = weightOffset width p lane then wordBits (wordOf accesses[p] lane) z else 0

/-- **Bit `z` of the word a record places at offset `o`**: `accessBits` of the record's accesses,
with the words that `word` assigns to the record's lanes. -/
def offsetBits (width : ℕ) (record : CommittedRecord)
    (word : CommittedRecord → PortAccess → ℕ → Word) (o z : ℕ) : F128 :=
  accessBits width record.accesses (word record) o z

/-- An endpoint's lane weights are the sum of its weights' lane weights. -/
theorem endpointLaneWeights_eq_sum (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (e : Endpoint) (r port lane z : ℕ) :
    endpointLaneWeights keccak c e r port lane z =
      (e.weights.map fun w => weightLaneWeights keccak c w r port lane z).sum := by
  unfold endpointLaneWeights
  induction e.weights with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    unfold weightLaneWeights
    split_ifs <;> simp_all

/-- **A port sum is additive in its lane weights**, over a list of lane weights. -/
theorem laneSum_list_sum {α : Type} (records : List CommittedRecord)
    (word : CommittedRecord → PortAccess → ℕ → Word) (ws : List α)
    (f : α → LaneWeights F128) :
    laneSum records word (fun r port lane z => (ws.map fun w => f w r port lane z).sum) =
      (ws.map fun w => laneSum records word (f w)).sum := by
  induction ws with
  | nil => simp [laneSum]
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [laneSum, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]

/-- **The port sums split into one sum per weight.** The corners' port sums under an endpoint's
lane weights equal the sum, over the endpoint's weights, of the corners' port sums under that
weight's lane weights. This holds for any word assignment `word`. -/
theorem sum_laneSum_endpointLaneWeights (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (word : CommittedRecord → PortAccess → ℕ → Word) (e : Endpoint) :
    ∑ c, laneSum (cornerCommitted keccak tables records c) word (endpointLaneWeights keccak c e) =
      (e.weights.map fun w => ∑ c,
        laneSum (cornerCommitted keccak tables records c) word (weightLaneWeights keccak c w)).sum := by
  have split : ∀ c, laneSum (cornerCommitted keccak tables records c) word
      (endpointLaneWeights keccak c e) = (e.weights.map fun w =>
        laneSum (cornerCommitted keccak tables records c) word (weightLaneWeights keccak c w)).sum :=
    fun c => by
      rw [← laneSum_list_sum]
      congr 1
      funext r port lane z
      exact endpointLaneWeights_eq_sum keccak c e r port lane z
  simp only [split]
  induction e.weights with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- A port sum over the committed records of a corner, by live record. -/
theorem laneSum_cornerCommitted (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (c : Fin keccak.partitions.length) (word : CommittedRecord → PortAccess → ℕ → Word)
    (w : LaneWeights F128) :
    laneSum (cornerCommitted keccak tables records c) word w =
      ∑ n ∈ Finset.range (tables c).live,
        let record := CommittedRecord.ofPort
          (.keccak (partitionSponge (cornerPartition keccak c)) (records c n))
        ∑ p : Fin record.accesses.length, ∑ lane ∈ Finset.range record.accesses[p].words,
          ∑ z ∈ Finset.range 64, w n p lane z * wordBits (word record record.accesses[p] lane) z := by
  unfold laneSum cornerCommitted
  rw [Finset.sum_range]
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun r => ?_
  have entry : (List.ofFn fun r : Fin (tables c).live => CommittedRecord.ofPort
      (.keccak (partitionSponge (cornerPartition keccak c)) (records c r)))[r] =
        CommittedRecord.ofPort
          (.keccak (partitionSponge (cornerPartition keccak c)) (records c r)) := by
    simp
  exact congrArg (fun x : CommittedRecord => ∑ p : Fin x.accesses.length,
    ∑ lane ∈ Finset.range x.accesses[p].words, ∑ z ∈ Finset.range 64,
      w r p lane z * wordBits (word x x.accesses[p] lane) z) entry

/-- **One weight's port sum, by live record and bit.** On corner `c`, a weight of that corner
contributes its live value at each live record `n` and bit `z` times `offsetBits` of record `n`
at the weight's offset. A weight of another corner contributes nothing. -/
theorem laneSum_weightLaneWeights (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (c : Fin keccak.partitions.length) (word : CommittedRecord → PortAccess → ℕ → Word)
    (w : OffsetWeight) :
    laneSum (cornerCommitted keccak tables records c) word (weightLaneWeights keccak c w) =
      if w.provider = c.val then
        ∑ n ∈ Finset.range (tables c).live, ∑ z ∈ Finset.range 64,
          liveWeight w.table w.weight n z *
            offsetBits (writerWords (cornerPartition keccak c))
              (CommittedRecord.ofPort
          (.keccak (partitionSponge (cornerPartition keccak c)) (records c n))) word w.offset z
      else 0 := by
  rw [laneSum_cornerCommitted]
  split_ifs with hc
  · refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only
    simp only [offsetBits, accessBits, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lane _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [weightLaneWeights, hc, true_and]
    split_ifs <;> simp
  · simp [weightLaneWeights, hc]

end BinaryJoltQed.Piop.Keccak.Link
