import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak

/-!
# Idle rows of a Keccak table add nothing to the increment check

The prover pads a Keccak table up to its admitted capacity with the dead record, which sets no
flag. So a committed table has rows of two kinds: records of a called flavour, and idle rows that
set no flag. `keccakDescriptor_incrementLaws` asks every row inside the table to be of the first
kind, which a padded table is not.

The laws themselves cannot hold for a table with idle rows. They ask the selectors to be one-hot
on every row inside the table, and an idle row has no selector set. This file proves instead the
statement the laws serve: the increment summand sums to the family's true increment. An idle row
adds zero to both sides. Its selectors are zero, and as a committed record it has no port.

The proof replaces each idle row by a record of a called flavour whose increments are zero. That
record adds zero to both sides too, and the new table meets the laws. The increment column holds
an idle row's raw words, which need not be zero. They add nothing because the row's selectors are
zero, and the summand multiplies each increment by a selector.

## Main definitions

* `KeccakIdle`, `KeccakCalledOrIdle`: a row with no flag, and a row of a called flavour or idle.
* `keccakIdleFill`, `keccakRevive`: the zero-increment record of a flavour, and the replacement.
* `rowIncrement`, `keccakTermValue`: one row's share of each side of the identity.

## Main statements

* `cubeSum_keccakIncrement_of_idle`: the increment summand sums to the true increment when every
  row is of a called flavour or idle.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (KeccakPortRecord PortRecord PortAccess keccakFlavour callAccesses
  laneIncrement)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord LaneWeights incrementSum laneSum)
open Memory.Read.Epoch1 (Endpoint FamilyReads)
open Straddle (wordBits)

variable {O : OracleBundle} {S : Type}

/-! ### Idle rows -/

/-- **An idle row** sets no flag. The dead record that pads a table is idle.

`crates/binary-jolt-arith/src/records.rs::KeccakRecord::DEAD` -/
def KeccakIdle (record : KeccakPortRecord) : Prop :=
  record.flags = #v[false, false]

/-- **A row of a called flavour, or an idle row.** This is what a padded table satisfies: each
live record sets the one flag of a called flavour, and each padding row sets none.

`crates/binary-jolt-arith/src/records.rs::KeccakRecord::flavour` -/
def KeccakCalledOrIdle (called : Fin 2 → Bool) (record : KeccakPortRecord) : Prop :=
  KeccakIdle record ∨ KeccakCalled called record

/-- **The flags of flavour `f`**: the one flag of `f` set. -/
def keccakFlagsFor (f : Fin 2) : Vector Bool 2 :=
  if f = 0 then #v[true, false] else #v[false, true]

/-- **The zero-increment record of flavour `f`**: the dead record with the flag of `f` set. It
writes zero to every lane, so it adds nothing to an increment sum. -/
def keccakIdleFill (f : Fin 2) : KeccakPortRecord :=
  { KeccakPortRecord.dead with flags := keccakFlagsFor f }

/-- **The replacement of an idle row** by the zero-increment record of flavour `f`. A row with a
flag set stays as it is. -/
def keccakRevive (f : Fin 2) (record : KeccakPortRecord) : KeccakPortRecord :=
  if record.flags = #v[false, false] then keccakIdleFill f else record

/-- The replacement of a row of a called flavour or an idle row is of a called flavour, when
flavour `f` is called. -/
theorem keccakRevive_called {called : Fin 2 → Bool} {f : Fin 2} (hf : called f = true)
    {record : KeccakPortRecord} (h : KeccakCalledOrIdle called record) :
    KeccakCalled called (keccakRevive f record) := by
  unfold KeccakCalledOrIdle KeccakIdle at h
  unfold keccakRevive
  split_ifs with hidle
  · unfold KeccakCalled keccakIdleFill keccakFlagsFor
    fin_cases f <;> simp_all
  · rcases h with h | h
    · exact absurd h hidle
    · exact h

/-- A table row of a mapped list is the mapped row, inside the table. -/
theorem keccakRow_map_revive (f : Fin 2) (records : List KeccakPortRecord) (i : ℕ) :
    keccakRow (records.map (keccakRevive f)) i = keccakRow records i ∨
      (KeccakIdle (keccakRow records i) ∧
        keccakRow (records.map (keccakRevive f)) i = keccakIdleFill f) := by
  by_cases hi : i < records.length
  · have mapped : keccakRow (records.map (keccakRevive f)) i = keccakRevive f records[i] := by
      simp [keccakRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have plain : keccakRow records i = records[i] := by
      simp [keccakRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [mapped, plain]
    unfold keccakRevive KeccakIdle
    split_ifs with h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl rfl
  · left
    simp only [keccakRow]
    rw [List.getD_eq_default _ _
        (by simpa using hi : (records.map (keccakRevive f)).length ≤ i),
      List.getD_eq_default _ _ (not_lt.mp hi)]

/-- An idle row has no port. -/
theorem accesses_idle (sponge : Bool) {record : KeccakPortRecord} (h : KeccakIdle record) :
    (PortRecord.keccak sponge record).accesses = [] := by
  unfold KeccakIdle at h
  simp [PortRecord.accesses, KeccakPortRecord.flavour?, h]

/-- The zero increment vector reads zero on every lane. -/
theorem replicate_getD (lane : ℕ) :
    (Vector.replicate 25 (0 : Rv64i.Word)).toArray.getD lane 0 = 0 := by
  simp [Array.getD]

/-- Every port of a zero-increment record has zero increments. -/
theorem increment_of_mem_fill {sponge : Bool} {f : Fin 2} {access : PortAccess}
    (h : access ∈ (PortRecord.keccak sponge (keccakIdleFill f)).accesses) (lane : ℕ) :
    access.increment lane = 0 := by
  simp only [PortRecord.accesses] at h
  split at h
  · simp only [callAccesses, List.mem_map] at h
    obtain ⟨⟨port, index⟩, -, rfl⟩ := h
    simp only [laneIncrement]
    split_ifs
    · exact replicate_getD lane
    · rfl
  · simp at h

/-- An idle row has zero selectors. -/
theorem keccakSelector_idle {recordBits : ℕ} {records : List KeccakPortRecord}
    {record : Vertex recordBits} (h : KeccakIdle (keccakRow records (vertexIndex record)))
    (g : Fin 2) : keccakSelector records g record = 0 := by
  unfold keccakSelector
  unfold KeccakIdle at h
  rw [h]
  fin_cases g <;> rfl

/-- A zero-increment record has zero raw words. -/
theorem keccakRawWord_fill (sponge : Bool) (f : Fin 2) (π lane : ℕ) :
    keccakRawWord sponge (keccakIdleFill f) π lane = 0 := by
  unfold keccakRawWord
  split
  · simp only [laneIncrement]
    split_ifs
    · exact replicate_getD lane
    · rfl
  · rfl

/-- A zero-increment row has zero increments in the increment column. -/
theorem keccakIncrement_fill {laneBits recordBits : ℕ} (sponge : Bool) (p : Fin 6 → F128)
    {records : List KeccakPortRecord} (f : Fin 2) {record : Vertex recordBits}
    (h : keccakRow records (vertexIndex record) = keccakIdleFill f)
    (π : Fin (keccakPortCount sponge)) (lane : Vertex laneBits) :
    keccakIncrement sponge p records π lane record = 0 := by
  unfold keccakIncrement
  rw [h, keccakRawWord_fill]
  simp [bitPointValue, wordBits, Straddle.boolF]

/-! ### The replacement keeps both sides -/

/-- **The weighted increment bits of one committed record** at position `r` under the lane
weights `w`. The increment sum of a list of records is the sum of these over the positions. -/
def rowIncrement (record : CommittedRecord) (r : ℕ) (w : LaneWeights F128) : F128 :=
  ∑ port : Fin record.accesses.length,
    ∑ lane ∈ Finset.range record.accesses[port].words, ∑ z ∈ Finset.range 64,
      w r port lane z * wordBits (record.accesses[port].increment lane) z

/-- The increment sum of committed Keccak records is the sum of their row increments. -/
theorem incrementSum_keccak (sponge : Bool) (records : List KeccakPortRecord)
    (w : LaneWeights F128) :
    incrementSum (records.map fun record => CommittedRecord.ofPort (.keccak sponge record)) w =
      ∑ r : Fin records.length,
        rowIncrement (CommittedRecord.ofPort (.keccak sponge records[r])) r w := by
  unfold incrementSum laneSum
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun r => ?_
  change rowIncrement _ (r : ℕ) w = _
  simp only [Fin.getElem_fin, List.getElem_map]
  rfl

/-- A record with no port has zero row increment. -/
theorem rowIncrement_nil {record : CommittedRecord} (h : record.accesses = []) (r : ℕ)
    (w : LaneWeights F128) : rowIncrement record r w = 0 := by
  unfold rowIncrement
  exact Finset.sum_eq_zero fun port _ => absurd port.2 (by simp [h])

/-- A zero-increment record has zero row increment. -/
theorem rowIncrement_fill (sponge : Bool) (f : Fin 2) (r : ℕ) (w : LaneWeights F128) :
    rowIncrement (CommittedRecord.ofPort (.keccak sponge (keccakIdleFill f))) r w = 0 := by
  unfold rowIncrement
  refine Finset.sum_eq_zero fun port _ => Finset.sum_eq_zero fun lane _ =>
    Finset.sum_eq_zero fun z _ => ?_
  have zero :
      ((CommittedRecord.ofPort (.keccak sponge (keccakIdleFill f))).accesses[port]).increment
        lane = 0 := increment_of_mem_fill (List.getElem_mem port.2) lane
  rw [zero]
  simp [wordBits, Straddle.boolF]

/-- An idle row and its replacement have the same row increment: zero. -/
theorem rowIncrement_revive (sponge : Bool) (f : Fin 2) (record : KeccakPortRecord) (r : ℕ)
    (w : LaneWeights F128) :
    rowIncrement (CommittedRecord.ofPort (.keccak sponge (keccakRevive f record))) r w =
      rowIncrement (CommittedRecord.ofPort (.keccak sponge record)) r w := by
  unfold keccakRevive
  split_ifs with h
  · rw [rowIncrement_fill,
      rowIncrement_nil (record := CommittedRecord.ofPort (.keccak sponge record))
        (accesses_idle sponge h)]
  · rfl

/-- **The replacement keeps the true increment.** -/
theorem incrementPart_revive (sponge : Bool) (f : Fin 2) (records : List KeccakPortRecord)
    (endpoints : List Endpoint) (p : Fin 6 → F128) :
    (keccakReads sponge (records.map (keccakRevive f)) endpoints).incrementPart p =
      (keccakReads sponge records endpoints).incrementPart p := by
  have key : ∀ w : LaneWeights F128,
      incrementSum ((records.map (keccakRevive f)).map fun record =>
        CommittedRecord.ofPort (.keccak sponge record)) w =
      incrementSum (records.map fun record =>
        CommittedRecord.ofPort (.keccak sponge record)) w := by
    intro w
    rw [incrementSum_keccak, incrementSum_keccak]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun r => ?_
    simp only [Fin.getElem_fin, List.getElem_map]
    exact rowIncrement_revive sponge f _ _ w
  exact key _

section TermValue

variable (sponge : Bool) (called : Fin 2 → Bool) (capacity : ℕ)
  (endpointsOf : S → List Endpoint) (p : Fin 6 → F128)

/-- **One term of the Keccak increment summand** at a grid point: the descriptor's `termValue`,
written with the Keccak columns of the table `records`. -/
def keccakTermValue (records : List KeccakPortRecord) (statement : S) (g : Fin 2)
    (π : Fin (keccakPortCount sponge)) (lane : Vertex (keccakLaneBits sponge called))
    (record : Vertex (keccakRecordBits capacity)) : F128 :=
  if keccakRoutes sponge called g π then
    keccakSelector records g record *
      laneMask (keccakWords sponge called g π) (keccakIncrement sponge p records π) lane record *
      pushedWeight (FamilyReads.incrementWeight ⟨[], endpointsOf statement⟩) π lane record
  else 0

/-- The replacement keeps each term of the summand. -/
theorem keccakTermValue_revive (f : Fin 2) (records : List KeccakPortRecord) (statement : S)
    (g : Fin 2) (π : Fin (keccakPortCount sponge)) (lane : Vertex (keccakLaneBits sponge called))
    (record : Vertex (keccakRecordBits capacity)) :
    keccakTermValue sponge called capacity endpointsOf p (records.map (keccakRevive f)) statement
        g π lane record =
      keccakTermValue sponge called capacity endpointsOf p records statement g π lane record := by
  unfold keccakTermValue
  rcases keccakRow_map_revive f records (vertexIndex record) with same | ⟨idle, fill⟩
  · have selector : keccakSelector (records.map (keccakRevive f)) g record =
        keccakSelector records g record := by
      unfold keccakSelector
      rw [same]
    have increment : ∀ lane : Vertex (keccakLaneBits sponge called),
        keccakIncrement sponge p (records.map (keccakRevive f)) π lane record =
          keccakIncrement sponge p records π lane record := fun lane => by
      unfold keccakIncrement
      rw [same]
    simp only [selector, laneMask, increment]
  · rw [keccakSelector_idle idle]
    simp only [laneMask, keccakIncrement_fill sponge p f fill]
    simp

end TermValue

variable (sponge : Bool) (called : Fin 2 → Bool) (capacity : ℕ)
  (records : O.Data → List KeccakPortRecord) (p : Fin 6 → F128)
  (endpoints : S → List Endpoint)
  (geometry : PortedGeometry O S (keccakLaneBits sponge called) (keccakRecordBits capacity) 2
    (keccakPortCount sponge))

/-- The cube sum of the Keccak increment summand is the sum of its terms over the grid. -/
theorem cubeSum_keccakTermValue (statement : S) (data : O.Data) :
    Hosted.cubeSum ((keccakDescriptor sponge called capacity records p endpoints geometry)
        |>.incrementSummand statement data) =
      ∑ record, ∑ lane, ∑ g, ∑ π,
        keccakTermValue sponge called capacity endpoints p (records data) statement g π lane
          record :=
  PortedDescriptor.cubeSum_eq_termValue _ statement data

/-- **The replacement keeps the increment summand's cube sum.** An idle row has zero selectors,
and its replacement has zero increments, so both add zero. -/
theorem cubeSum_revive (f : Fin 2) (statement : S) (data : O.Data) :
    Hosted.cubeSum ((keccakDescriptor sponge called capacity
        (fun data => (records data).map (keccakRevive f)) p endpoints geometry)
        |>.incrementSummand statement data) =
      Hosted.cubeSum ((keccakDescriptor sponge called capacity records p endpoints geometry)
        |>.incrementSummand statement data) := by
  rw [cubeSum_keccakTermValue, cubeSum_keccakTermValue]
  refine Finset.sum_congr rfl fun record _ => Finset.sum_congr rfl fun lane _ =>
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun π _ => ?_
  exact keccakTermValue_revive sponge called capacity endpoints p f (records data) statement g π
    lane record

/-- **The Keccak increment summand sums to the family's true increment, with padding.** The
cube sum of $\sum_{(f,\pi)} s_f\,[\ell < n_{f,\pi}]\,\Delta_\pi\,\omega_{{\rm Out},\pi}$ is the
`RamPost` weights on the committed increments. The table may hold idle rows anywhere.

This is `cubeSum_keccakIncrement` with `active` weakened to `calledOrIdle`. It should replace it:
a table padded to its capacity meets `calledOrIdle` but not `active`.

Why each premise is there:
* `fits`: the table's admitted capacity holds every row.
* `calledOrIdle`: every row sets the one flag of a called flavour, or no flag.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs::KeccakPortRecord::dead`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::new` -/
theorem cubeSum_keccakIncrement_of_idle (statement : S) (data : O.Data)
    (fits : (records data).length ≤ capacity)
    (calledOrIdle : ∀ record ∈ records data, KeccakCalledOrIdle called record) :
    Hosted.cubeSum ((keccakDescriptor sponge called capacity records p endpoints geometry)
        |>.incrementSummand statement data) =
      (keccakReads sponge (records data) (endpoints statement)).incrementPart p := by
  by_cases hc : ∃ g, called g = true
  · obtain ⟨g, hg⟩ := hc
    rw [← cubeSum_revive sponge called capacity records p endpoints geometry g statement data,
      ← incrementPart_revive sponge g (records data) (endpoints statement) p]
    refine cubeSum_keccakIncrement sponge called capacity
      (fun data => (records data).map (keccakRevive g)) p endpoints geometry statement data
      (by simpa using fits) fun record hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact keccakRevive_called hg (calledOrIdle a ha)
  · have uncalled : ∀ g, called g = false := fun g => by simpa using not_exists.mp hc g
    have idle : ∀ record ∈ records data, KeccakIdle record := fun record hr => by
      rcases calledOrIdle record hr with h | h
      · exact h
      · exfalso
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [uncalled] at h
    rw [cubeSum_keccakTermValue]
    simp only [keccakTermValue, keccakRoutes, uncalled, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero]
    simp only [FamilyReads.incrementPart, keccakReads]
    rw [incrementSum_keccak]
    exact (Finset.sum_eq_zero fun r _ =>
      rowIncrement_nil (accesses_idle sponge (idle _ (List.getElem_mem r.2))) _ _).symm

end BinaryJoltQed.Piop.Reduce.Ports.Ported
