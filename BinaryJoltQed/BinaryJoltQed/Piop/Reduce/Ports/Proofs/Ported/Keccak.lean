import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Keccak
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Increment

/-!
# The Keccak descriptor follows the Keccak records

The increment summand of a ported family sums to the family's true increment when the
descriptor's tables follow the family's records (`PortedDescriptor.IncrementLaws`). This file
proves those laws for the descriptor of a Keccak partition, against the reads built from the same
committed records.

The laws need two facts about the records. The table has room for every active record, and every
active record sets exactly one flag, of a flavour that the port plan activates.

## Main definitions

* `KeccakCalled`, `keccakFlagOf`: a record of a called flavour, and its flag index.

## Main statements

* `keccakDescriptor_incrementLaws`: the Keccak descriptor meets the increment laws.
* `cubeSum_keccakIncrement`: its increment summand sums to the family's true increment.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (KeccakPortRecord PortRecord keccakFlavour callAccesses
  laneIncrement)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open Memory.Read.Epoch1 (Endpoint FamilyReads pointWeight)
open Straddle (wordBits)

variable {O : OracleBundle} {S : Type}

/-- **A record of a called flavour**: it sets exactly one flag, and the port plan activates that
flavour.

Rust admits an active record only with one flag set (`flavour`). A key's plan activates both
flavours (`keccakKeyCalls`), so for a key the second condition always holds.

`crates/binary-jolt-arith/src/records.rs::KeccakRecord::flavour` -/
def KeccakCalled (called : Fin 2 → Bool) (record : KeccakPortRecord) : Prop :=
  (record.flags = #v[true, false] ∧ called 0 = true) ∨
    (record.flags = #v[false, true] ∧ called 1 = true)

/-- **The flag index of a record**: one when its second flag is set, and zero otherwise. -/
def keccakFlagOf (record : KeccakPortRecord) : Fin 2 :=
  if record.flags[1] then 1 else 0

/-- The flavour of each committed record of `keccakReads`, read from its flags. -/
def keccakFlavourOf (sponge : Bool) (records : List KeccakPortRecord) (endpoints : List Endpoint)
    (r : Fin (keccakReads sponge records endpoints).records.length) : Fin 2 :=
  keccakFlagOf (keccakRow records r)

/-- Row `r` of the reads is the committed form of row `r` of the table. -/
theorem keccakReads_getElem (sponge : Bool) (records : List KeccakPortRecord)
    (endpoints : List Endpoint) (r : ℕ)
    (h : r < (keccakReads sponge records endpoints).records.length) :
    (keccakReads sponge records endpoints).records[r] =
      CommittedRecord.ofPort (.keccak sponge (keccakRow records r)) := by
  have hr : r < records.length := by simpa [keccakReads] using h
  simp [keccakReads, keccakRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

/-- A row inside the table holds one of its records. -/
theorem keccakRow_mem {records : List KeccakPortRecord} {r : ℕ} (h : r < records.length) :
    keccakRow records r ∈ records := by
  simp [keccakRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A called record sets the flag of `f` exactly when its flag index is `f`. -/
theorem flags_iff_flagOf {called : Fin 2 → Bool} {record : KeccakPortRecord}
    (h : KeccakCalled called record) (f : Fin 2) :
    record.flags[f] = true ↔ keccakFlagOf record = f := by
  rcases h with ⟨hf, -⟩ | ⟨hf, -⟩ <;> fin_cases f <;> simp [keccakFlagOf, hf]

/-- A Keccak partition has a port. -/
theorem keccakPortCount_pos (sponge : Bool) : 0 < keccakPortCount sponge := by
  cases sponge <;> decide

/-- The ports of a record of a called flavour are those of its flavour. -/
theorem accesses_of_called {sponge : Bool} {called : Fin 2 → Bool} {record : KeccakPortRecord}
    (h : KeccakCalled called record) :
    (PortRecord.keccak sponge record).accesses =
      callAccesses (keccakFlavour sponge (keccakFlagOf record)).ports record.bases
        record.increment := by
  rcases h with ⟨hf, -⟩ | ⟨hf, -⟩ <;>
    simp [PortRecord.accesses, KeccakPortRecord.flavour?, keccakFlagOf, hf]

/-- A record of a called flavour has the flavour of its flag index, which the plan activates. -/
theorem called_flagOf {called : Fin 2 → Bool} {record : KeccakPortRecord}
    (h : KeccakCalled called record) : called (keccakFlagOf record) = true := by
  rcases h with ⟨hf, hc⟩ | ⟨hf, hc⟩ <;> simp [keccakFlagOf, hf, hc]

/-- **The port facts of a called record**: its ports fit the partition, its word counts are the
descriptor's, and a port without an output view has no increment. -/
theorem called_ports {sponge : Bool} {called : Fin 2 → Bool} {record : KeccakPortRecord}
    (h : KeccakCalled called record) (π : Fin (keccakPortCount sponge)) :
    (PortRecord.keccak sponge record).accesses.length ≤ keccakPortCount sponge ∧
    keccakWords sponge called (keccakFlagOf record) π =
      (if hπ : (π : ℕ) < (PortRecord.keccak sponge record).accesses.length then
        ((PortRecord.keccak sponge record).accesses[(π : ℕ)]).words else 0) ∧
    ∀ (hπ : (π : ℕ) < (PortRecord.keccak sponge record).accesses.length) (lane : ℕ),
      keccakRoutes sponge called (keccakFlagOf record) π = false →
        lane < ((PortRecord.keccak sponge record).accesses[(π : ℕ)]).words →
          ((PortRecord.keccak sponge record).accesses[(π : ℕ)]).increment lane = 0 := by
  simp only [accesses_of_called h]
  obtain ⟨π, hπ⟩ := π
  rcases h with ⟨hf, hc⟩ | ⟨hf, hc⟩ <;> cases sponge <;>
    simp only [keccakPortCount, keccakFlavour, Ext.Keccak.Call.ports, List.length_cons,
      List.length_nil] at hπ <;>
    interval_cases π <;>
    simp [keccakFlagOf, hf, hc, keccakWords, keccakRoutes, keccakFlavour, keccakPortCount,
      callAccesses, laneIncrement, Ext.Keccak.Call.ports, Ext.Direction.writes]

/-- **On a record of a called flavour the raw word is the record's increment.** Port `π` of
the record's flavour reads the same word as the raw column, and a port that the flavour lacks
reads zero. So the raw column agrees with the semantic increment on every live row. -/
theorem keccakRawWord_of_called {sponge : Bool} {called : Fin 2 → Bool}
    {record : KeccakPortRecord} (h : KeccakCalled called record)
    (π : Fin (keccakPortCount sponge)) (lane : ℕ) :
    keccakRawWord sponge record π lane =
      (((PortRecord.keccak sponge record).accesses[(π : ℕ)]?).map
        fun access => access.increment lane).getD 0 := by
  rw [accesses_of_called h]
  obtain ⟨π, hπ⟩ := π
  rcases h with ⟨hf, -⟩ | ⟨hf, -⟩ <;> cases sponge <;>
    simp only [keccakPortCount, keccakFlavour, Ext.Keccak.Call.ports, List.length_cons,
      List.length_nil] at hπ <;>
    interval_cases π <;>
    simp [keccakRawWord, keccakFlagOf, hf, keccakFlavour, callAccesses, laneIncrement,
      Ext.Keccak.Call.ports, Ext.Direction.writes]

variable (sponge : Bool) (called : Fin 2 → Bool) (capacity : ℕ)
  (records : O.Data → List KeccakPortRecord) (p : Fin 6 → F128) (endpoints : S → List Endpoint)
  (geometry : PortedGeometry O S (keccakLaneBits sponge called) (keccakRecordBits capacity) 2
    (keccakPortCount sponge))

/-- Every word count fits the lane cube. -/
theorem keccakWords_le (f : Fin 2) (π : Fin (keccakPortCount sponge)) :
    keccakWords sponge called f π ≤ 2 ^ keccakLaneBits sponge called :=
  calc keccakWords sponge called f π
      ≤ Finset.univ.sup fun g => keccakWords sponge called g π :=
        Finset.le_sup (f := fun g => keccakWords sponge called g π) (Finset.mem_univ f)
    _ ≤ 2 ^ Nat.clog 2 (Finset.univ.sup fun g => keccakWords sponge called g π) :=
        Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ keccakLaneBits sponge called :=
        Nat.pow_le_pow_right (by norm_num)
          (Finset.le_sup (f := fun π : Fin (keccakPortCount sponge) =>
            Nat.clog 2 (Finset.univ.sup fun g => keccakWords sponge called g π))
            (Finset.mem_univ π))

/-- A table of `capacity` rows fits the record cube. -/
theorem le_two_pow_keccakRecordBits {n : ℕ} (fits : n ≤ capacity) :
    n ≤ 2 ^ keccakRecordBits capacity := by
  have := Nat.lt_size_self (capacity - 1)
  unfold keccakRecordBits
  omega

/-- **The Keccak descriptor meets the increment laws** against the reads of the same records,
with the endpoints that the bridge registered for the statement.

Why each premise is there:
* `fits`: the table's admitted capacity holds every active record.
* `active`: every active record sets one flag, of a flavour that the port plan activates.
  Rust's record admission gives the flag. A key's plan activates both flavours.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family` -/
theorem keccakDescriptor_incrementLaws (statement : S) (data : O.Data)
    (fits : (records data).length ≤ capacity)
    (active : ∀ record ∈ records data, KeccakCalled called record) :
    (keccakDescriptor sponge called capacity records p endpoints geometry).IncrementLaws
      statement data (keccakReads sponge (records data) (endpoints statement)) p
      (keccakFlavourOf sponge (records data) (endpoints statement)) where
  fits := by
    show (keccakReads sponge (records data) (endpoints statement)).records.length ≤
      2 ^ keccakRecordBits capacity
    simpa [keccakReads] using le_two_pow_keccakRecordBits capacity fits
  selector f record := by
    show keccakSelector (records data) f record = _
    by_cases h : vertexIndex record < (records data).length
    · rw [dite_eq_left_of_eq_true (by simpa [keccakReads] using h)]
      have key := flags_iff_flagOf (active _ (keccakRow_mem h)) f
      simp only [keccakSelector, keccakFlavourOf]
      by_cases hb : keccakFlagOf (keccakRow (records data) (vertexIndex record)) = f
      · exact (ite_eq_left (key.mpr hb)).trans (ite_eq_left hb).symm
      · exact (ite_eq_right (mt key.mp hb)).trans (ite_eq_right hb).symm
    · rw [dite_eq_right_of_eq_false (by simpa [keccakReads] using h)]
      have hflags : (keccakRow (records data) (vertexIndex record)).flags = #v[false, false] := by
        rw [keccakRow, List.getD_eq_default _ _ (not_lt.mp h)]
        rfl
      simp only [keccakSelector]
      rw [hflags]
      fin_cases f <;> simp <;> rfl
  ports_le r := by
    have hr : (r : ℕ) < (records data).length := by simpa [keccakReads] using r.2
    have key : (keccakReads sponge (records data) (endpoints statement)).records[r] =
        CommittedRecord.ofPort (.keccak sponge (keccakRow (records data) r)) :=
      keccakReads_getElem _ _ _ r r.2
    rw [key]
    exact (called_ports (active _ (keccakRow_mem hr)) ⟨0, keccakPortCount_pos sponge⟩).1
  words r π := by
    have hr : (r : ℕ) < (records data).length := by simpa [keccakReads] using r.2
    have key : (keccakReads sponge (records data) (endpoints statement)).records[r] =
        CommittedRecord.ofPort (.keccak sponge (keccakRow (records data) r)) :=
      keccakReads_getElem _ _ _ r r.2
    have facts := (called_ports (sponge := sponge) (active _ (keccakRow_mem hr)) π).2.1
    generalize hrec : (keccakReads sponge (records data) (endpoints statement)).records[r] = rec
    rw [key] at hrec
    subst hrec
    exact facts
  lanes f π := keccakWords_le sponge called f π
  increment record h π hπ lane := by
    have hr : vertexIndex record < (records data).length := by simpa [keccakReads] using h
    have key := keccakReads_getElem sponge (records data) (endpoints statement) _ h
    show keccakIncrement sponge p (records data) π lane record = _
    generalize hrec : (keccakReads sponge (records data) (endpoints statement)).records[
      vertexIndex record]'h = rec at hπ ⊢
    rw [key] at hrec
    subst hrec
    simp only [keccakIncrement, CommittedRecord.ofPort] at hπ ⊢
    rw [keccakRawWord_of_called (active _ (keccakRow_mem hr)) π (vertexIndex lane),
      List.getElem?_eq_getElem hπ]
    rfl
  unrouted r π hπ lane routed small := by
    have hr : (r : ℕ) < (records data).length := by simpa [keccakReads] using r.2
    have key : (keccakReads sponge (records data) (endpoints statement)).records[r] =
        CommittedRecord.ofPort (.keccak sponge (keccakRow (records data) r)) :=
      keccakReads_getElem _ _ _ r r.2
    have facts := (called_ports (sponge := sponge) (active _ (keccakRow_mem hr)) π).2.2
    have general : ∀ rec : CommittedRecord,
        rec = CommittedRecord.ofPort (.keccak sponge (keccakRow (records data) r)) →
        ∀ hπ : (π : ℕ) < rec.accesses.length, lane < rec.accesses[(π : ℕ)].words →
          rec.accesses[(π : ℕ)].increment lane = 0 := by
      rintro _ rfl hπ small
      exact facts hπ lane routed small
    exact general _ key hπ small
  out _ _ _ := rfl

/-- **The Keccak increment summand sums to the family's true increment**: the cube sum of
$\sum_{(f,\pi)} s_f\,[\ell < n_{f,\pi}]\,\Delta_\pi\,\omega_{{\rm Out},\pi}$ is the `RamPost`
weights on the committed increments. The premises are those of
`keccakDescriptor_incrementLaws`. -/
theorem cubeSum_keccakIncrement (statement : S) (data : O.Data)
    (fits : (records data).length ≤ capacity)
    (active : ∀ record ∈ records data, KeccakCalled called record) :
    Hosted.cubeSum ((keccakDescriptor sponge called capacity records p endpoints geometry)
        |>.incrementSummand statement data) =
      (keccakReads sponge (records data) (endpoints statement)).incrementPart p :=
  PortedDescriptor.cubeSum_incrementSummand
    (keccakDescriptor_incrementLaws sponge called capacity records p endpoints geometry statement
      data fits active)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
