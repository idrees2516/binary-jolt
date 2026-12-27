import BinaryJoltQed.Piop.Keccak.Link.Proofs.LaneRegroup

/-!
# The Keccak RAM gathers equal the port sums

This module proves `GathersFeedPorts`. Each weight of a Keccak RAM endpoint sits on one corner at
the offset of one port lane of the partition. Its pairing with the honest sources reads, at each
live record, the bits of that port lane's word. The port sums read the same bits through the
committed record's access at that port and lane. A flavour with fewer ports, as `KECCAKF` in the
sponge partition, has no access at the missing port, and the honest source holds zero there.

## Main definitions

* `LaneOf`: a lane below the written port's width, which each flavour that has the port reads.
  A flavour without the port, as `KECCAKF` without the message port, contributes zero there.
* `WeightShaped`: a weight sits on one corner's table at the offset of such a lane.

## Main statements

* `offsetBits_readBefore`, `offsetBits_readAfter`: a record's words at an offset are the honest
  source's bits there.
* `ramEndpoints_weightShaped`: every Keccak RAM weight is shaped.
* `gathersFeedPorts`: if the live records fit their tables (`fits`) and inactive records have
  zero increments (`InactiveZero`), each endpoint's honest pairings equal `readSum` or
  `afterSum`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Rv64i (Word)
open Ledger.Full (KeccakShape Partition)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable Weight pair)
open Router.Slots.Virtual (RamSide RamSources OffsetWeight liveWeight)
open Ports (PortAccess KeccakPortRecord Ram keccakFlavour)
open Ports.Epoch1 (CommittedRecord LaneWeights laneSum readSum afterSum)
open Straddle (wordBits)

variable {bundle : Interactive.OracleBundle}

/-! ## Ports and lanes of a partition -/

/-- **A conditional width bound on a lane.** The lane lies below the written port's width. If a
flavour has port `port`, that port has more than `lane` words. A flavour may lack the port, so
the bound does not say that every flavour reads the lane: `KECCAKF` has no message port. -/
def LaneOf (p : Partition) (port lane : ℕ) : Prop :=
  lane < writerWords p ∧ ∀ f : Fin 2, ∀ h : port < (keccakFlavour (partitionSponge p) f).ports.length,
    lane < (keccakFlavour (partitionSponge p) f).ports[port].words

/-- Every port of every flavour of a partition is at most as wide as the written port. -/
theorem flavour_words_le (p : Partition) (f : Fin 2) :
    ∀ i (h : i < (keccakFlavour (partitionSponge p) f).ports.length),
      (keccakFlavour (partitionSponge p) f).ports[i].words ≤ writerWords p := by
  cases p <;> revert f <;> decide

/-- Every flavour of a partition has the written port. -/
theorem writerIndex_lt_flavour (p : Partition) (f : Fin 2) :
    writerIndex p < (keccakFlavour (partitionSponge p) f).ports.length := by
  cases p <;> revert f <;> decide

/-- Every lane of every input port is a lane of the partition. -/
theorem inputPorts_laneOf (p : Partition) :
    ∀ entry ∈ inputPorts p, ∀ lane < entry.2.words, LaneOf p entry.1 lane := by
  unfold LaneOf
  cases p <;> decide

/-- Every lane of the written port is a lane of the partition. -/
theorem writer_laneOf (p : Partition) : ∀ lane < writerWords p, LaneOf p (writerIndex p) lane := by
  unfold LaneOf
  cases p <;> decide

/-- Two lanes below the width with the same offset are the same port and lane. -/
theorem weightOffset_inj {width port lane port' lane' : ℕ} (h : lane < width)
    (h' : lane' < width) (eq : weightOffset width port lane = weightOffset width port' lane') :
    port = port' ∧ lane = lane' := by
  obtain ⟨d, m⟩ := weightOffset_div_mod (port := port) h
  obtain ⟨d', m'⟩ := weightOffset_div_mod (port := port') h'
  rw [eq] at d m
  exact ⟨d.symm.trans d', m.symm.trans m'⟩

/-! ## A record's words at an offset -/

/-- A record without a flavour places no word at any offset. -/
theorem offsetBits_of_none (p : Partition) (record : KeccakPortRecord)
    (hcall : record.flavour? (partitionSponge p) = none)
    (word : CommittedRecord → PortAccess → ℕ → Word) (width o z : ℕ) :
    offsetBits width (CommittedRecord.ofPort (.keccak (partitionSponge p) record)) word o z =
      0 := by
  unfold offsetBits
  rw [ofPort_keccak_accesses_of_none p record hcall]
  simp [accessBits]

/-- **An active record places at a lane's offset the word of its access there.** When the
flavour lacks the port, it places nothing. -/
theorem offsetBits_of_some (p : Partition) (record : KeccakPortRecord) (call : Ext.Keccak.Call)
    (hcall : record.flavour? (partitionSponge p) = some call)
    (word : CommittedRecord → PortAccess → ℕ → Word) (port lane : ℕ) (hlane : LaneOf p port lane)
    (z : ℕ) :
    offsetBits (writerWords p) (CommittedRecord.ofPort (.keccak (partitionSponge p) record)) word
        (weightOffset (writerWords p) port lane) z =
      if h : port <
          (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length then
        wordBits (word (CommittedRecord.ofPort (.keccak (partitionSponge p) record))
          ((CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses[port]) lane) z
      else 0 := by
  obtain ⟨f, rfl⟩ := flavour?_eq_some hcall
  obtain ⟨hW, hports⟩ := hlane
  have hlen := ofPort_keccak_length p record _ hcall
  have wide : ∀ (i : ℕ)
      (hi : i < (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length),
      ∀ l < ((CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses[i]).words,
        l < writerWords p := by
    intro i hi l hl
    rw [ofPort_keccak_words p record _ hcall i hi] at hl
    exact hl.trans_le (flavour_words_le p f i _)
  unfold offsetBits accessBits
  split_ifs with hp
  · rw [Finset.sum_eq_single ⟨port, hp⟩]
    · rw [Finset.sum_eq_single lane]
      · simp
      · intro l hl hne
        refine ite_eq_right_iff.2 fun eq => (?_ : False).elim
        exact hne (weightOffset_inj hW (wide port hp l (Finset.mem_range.1 hl)) eq).2.symm
      · intro hl
        exfalso
        apply hl
        rw [Finset.mem_range, Fin.getElem_fin, ofPort_keccak_words p record _ hcall port hp]
        exact hports f (hlen ▸ hp)
    · intro b _ hne
      refine Finset.sum_eq_zero fun l hl => ?_
      refine ite_eq_right_iff.2 fun eq => (?_ : False).elim
      exact hne (Fin.ext (weightOffset_inj hW (wide b b.isLt l (Finset.mem_range.1 hl)) eq).1.symm)
    · simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun l hl => ?_
    refine ite_eq_right_iff.2 fun eq => (?_ : False).elim
    exact hp ((weightOffset_inj hW (wide b b.isLt l (Finset.mem_range.1 hl)) eq).1 ▸ b.isLt)

/-- **The words read before the cycle are the honest old bits.** At a lane's offset, a record's
words read before its cycle give the bits of its port word there. -/
theorem offsetBits_readBefore (p : Partition) (record : KeccakPortRecord) (ramAt : ℕ → Ram)
    (port lane : ℕ) (hlane : LaneOf p port lane) (z : ℕ) :
    offsetBits (writerWords p) (CommittedRecord.ofPort (.keccak (partitionSponge p) record))
        (fun r access lane => access.readBefore ramAt r.cycle lane)
        (weightOffset (writerWords p) port lane) z =
      bitOf (portWordAt p record (ramAt record.cycle) port lane) z := by
  cases hcall : record.flavour? (partitionSponge p) with
  | none =>
    rw [offsetBits_of_none p record hcall]
    simp [portWordAt, portWord, hcall, bitOf]
  | some call =>
    rw [offsetBits_of_some p record call hcall _ port lane hlane z]
    split_ifs with hp
    · exact congrArg (bitOf · z) (ofPort_keccak_readBefore p record ramAt call hcall port hp lane)
    · rw [ofPort_keccak_length p record call hcall] at hp
      simp [portWordAt, portWord, hcall, hp, bitOf]

/-- **The words after the record's increments are the honest old and increment bits.** At a
lane's offset, a record's words after its own increments give the bits of its port word there,
plus the bits of its increment on the written port. An inactive record must have zero increments:
the honest increment table reads them. -/
theorem offsetBits_readAfter (p : Partition) (record : KeccakPortRecord) (ramAt : ℕ → Ram)
    (hzero : record.flavour? (partitionSponge p) = none →
      record.increment = Vector.replicate 25 0)
    (port lane : ℕ) (hlane : LaneOf p port lane) (z : ℕ) :
    offsetBits (writerWords p) (CommittedRecord.ofPort (.keccak (partitionSponge p) record))
        (fun r access lane => access.readAfter ramAt r.cycle lane)
        (weightOffset (writerWords p) port lane) z =
      bitOf (portWordAt p record (ramAt record.cycle) port lane) z +
        if port = writerIndex p then bitOf (incrementWord record lane) z else 0 := by
  cases hcall : record.flavour? (partitionSponge p) with
  | none =>
    rw [offsetBits_of_none p record hcall]
    simp [portWordAt, portWord, hcall, bitOf, incrementWord, hzero hcall]
  | some call =>
    rw [offsetBits_of_some p record call hcall _ port lane hlane z]
    obtain ⟨f, rfl⟩ := flavour?_eq_some hcall
    by_cases hp :
        port < (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).accesses.length
    · simp only [hp, ↓reduceDIte]
      have hp' := (ofPort_keccak_length p record _ hcall) ▸ hp
      have hc : (CommittedRecord.ofPort (.keccak (partitionSponge p) record)).cycle =
          record.cycle := rfl
      rw [hc, ofPort_keccak_readAfter p record ramAt _ hcall port hp lane (hlane.2 f hp')]
      change bitOf _ z = _
      rw [bitOf_xor]
      congr 1
      split_ifs <;> simp [bitOf]
    · simp only [hp, ↓reduceDIte]
      rw [ofPort_keccak_length p record _ hcall] at hp
      have hw : port ≠ writerIndex p := fun h => hp (h ▸ writerIndex_lt_flavour p f)
      simp [portWordAt, portWord, hcall, hp, hw, bitOf]

/-! ## The weights of the endpoints -/

/-- **A weight on one corner at a lane's offset.** Its provider is corner `c`, its table is the
corner's table, and its offset is that of a lane of the corner's partition. -/
def WeightShaped (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (w : OffsetWeight) : Prop :=
  ∃ c : Fin keccak.partitions.length, w.provider = c.val ∧ w.table = tables c ∧
    ∃ port lane, LaneOf (cornerPartition keccak c) port lane ∧
      w.offset = weightOffset (writerWords (cornerPartition keccak c)) port lane

/-- **Every Keccak RAM weight is shaped.** Input weights sit at input port lanes, output weights
at written port lanes. -/
theorem ramEndpoints_weightShaped (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) :
    ∀ e ∈ ramEndpoints keccak tables low outputs r, ∀ w ∈ e.weights,
      WeightShaped keccak tables w := by
  intro e he w hw
  simp only [ramEndpoints, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_finRange, true_and] at he
  rcases he with rfl | rfl | ⟨c, rfl⟩
  · simp only [inputEndpoint, inputWeights, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_finRange, true_and] at hw
    obtain ⟨c, entry, hentry, ℓ, hℓ, rfl⟩ := hw
    exact ⟨c, rfl, rfl, entry.1, ℓ, inputPorts_laneOf _ entry hentry ℓ hℓ, rfl⟩
  · simp only [inputEndpoint, inputWeights, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_finRange, true_and] at hw
    obtain ⟨c, entry, hentry, ℓ, hℓ, rfl⟩ := hw
    exact ⟨c, rfl, rfl, entry.1, ℓ, inputPorts_laneOf _ entry hentry ℓ hℓ, rfl⟩
  · simp only [outputEndpoint, List.mem_map, List.mem_range] at hw
    obtain ⟨ℓ, hℓ, rfl⟩ := hw
    exact ⟨c, rfl, rfl, _, ℓ, writer_laneOf _ ℓ hℓ, rfl⟩

/-- **A pairing on live records.** When the live records fit the table, a pairing with the live
weight sums over the live records only. -/
theorem pair_liveWeight (T : RecordTable) (fits : T.live ≤ 2 ^ T.logRecords)
    (W S : Weight F128) :
    pair T.logRecords (liveWeight T W) S =
      ∑ n ∈ Finset.range T.live, ∑ z ∈ Finset.range 64, liveWeight T W n z * S n z := by
  unfold pair
  refine (Finset.sum_subset (Finset.range_mono fits) fun n _ hn => ?_).symm
  have hn' : ¬n < T.live := by simpa using hn
  simp [liveWeight, hn']

/-- **One weight pairs as the port sums read it.** Take a shaped weight and a source that holds,
at each live record and bit, the bits that the record places at the weight's offset. Then the
pairing equals the corners' port sums under the weight's lane weights. -/
theorem pair_eq_laneSum (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (fits : ∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords)
    (word : CommittedRecord → PortAccess → ℕ → Word) (w : OffsetWeight) (S : Weight F128)
    (c : Fin keccak.partitions.length) (hc : w.provider = c.val) (ht : w.table = tables c)
    (hS : ∀ n < (tables c).live, ∀ z < 64, S n z = offsetBits (writerWords (cornerPartition
      keccak c)) (CommittedRecord.ofPort (.keccak (partitionSponge (cornerPartition keccak c))
        (records c n))) word w.offset z) :
    pair w.table.logRecords (liveWeight w.table w.weight) S =
      ∑ c', laneSum (cornerCommitted keccak tables records c') word (weightLaneWeights keccak c' w) := by
  rw [Finset.sum_eq_single c, laneSum_weightLaneWeights]
  · simp only [hc, ↓reduceIte]
    rw [ht, pair_liveWeight _ (fits c)]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun z hz => ?_
    rw [hS n (Finset.mem_range.1 hn) z (Finset.mem_range.1 hz)]
  · intro c' _ hne
    rw [laneSum_weightLaneWeights]
    split_ifs with h
    · exact absurd (Fin.ext (h.symm.trans hc)) hne
    · rfl
  · simp

/-! ## The bridge -/

/-- The honest increment table at a lane's offset: the increment bits on the written port, zero
elsewhere. -/
theorem honestSources_increment (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord)
    (ramAt : ℕ → Ram) (data : bundle.Data) (c : Fin keccak.partitions.length)
    (port lane r b : ℕ) (hlane : lane < writerWords (cornerPartition keccak c)) :
    (honestSources (bundle := bundle) keccak records ramAt).increment data c.val
        (weightOffset (writerWords (cornerPartition keccak c)) port lane) r b =
      if port = writerIndex (cornerPartition keccak c) then
        bitOf (incrementWord (records c r) lane) b
      else 0 := by
  obtain ⟨hdiv, hmod⟩ := weightOffset_div_mod (port := port) hlane
  simp only [honestSources, c.isLt, ↓reduceDIte, Fin.eta, honestIncrement, hdiv, hmod]

/-- **The Keccak RAM gathers feed the port check**: `GathersFeedPorts` holds for every record
list, RAM history and opening. It has two premises. `fits` says each table's live records fit
its record space. `InactiveZero` says each live record without a flavour has zero increments.
Under both, each endpoint's honest pairings equal `readSum` or `afterSum`.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
theorem gathersFeedPorts (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) (ramAt : ℕ → Ram)
    (data : bundle.Data) (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (r : RamOpenings keccak) : GathersFeedPorts keccak tables records ramAt data low outputs r := by
  intro fits inactive e he
  have shaped := ramEndpoints_weightShaped keccak tables low outputs r e he
  rcases e with ⟨side, value, weights⟩
  cases side
  · simp only [↓reduceIte, readSum]
    rw [sum_laneSum_endpointLaneWeights]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨c, hc, ht, port, lane, hlane, ho⟩ := shaped w hw
    refine pair_eq_laneSum keccak tables records fits _ w _ c hc ht fun n _ z _ => ?_
    simp only [reduceCtorEq, ↓reduceIte, add_zero, hc, ho]
    rw [honestSources_old _ _ _ _ c port lane n z hlane.1, offsetBits_readBefore _ _ _ _ _ hlane]
  · simp only [reduceCtorEq, ↓reduceIte, afterSum]
    rw [sum_laneSum_endpointLaneWeights]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨c, hc, ht, port, lane, hlane, ho⟩ := shaped w hw
    refine pair_eq_laneSum keccak tables records fits _ w _ c hc ht fun n hn z _ => ?_
    simp only [↓reduceIte, Pi.add_apply, hc, ho]
    rw [honestSources_old _ _ _ _ c port lane n z hlane.1,
      honestSources_increment _ _ _ _ c port lane n z hlane.1,
      offsetBits_readAfter _ _ _ (inactive c n hn) _ _ hlane]

end BinaryJoltQed.Piop.Keccak.Link
