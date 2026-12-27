import BinaryJoltQed.Piop.Keccak.Link.Proofs.Ram

/-!
# Rust's merged gather weights give the same residual

Rust's RAM gather stores one weight per provider and pointer offset. When an endpoint adds a
weight at a key that is already stored, Rust adds the two weights. The stored weights are read
in key order. `registerGathers` instead keeps one scaled weight per endpoint and offset.

This module defines Rust's merged list and proves that merging does not change the residual.
The pairing of a weight with the RAM source is linear in the weight. So two weights at one key
pair to the same sum as their merged weight. The only premise is that each provider reads one
record table. The Keccak endpoints meet it, because corner `c` always reads `tables c`.

Merging happens after Rust draws the coefficients, and it changes only the weights. So the
gathers' values and the ledger's draw count stay as `ramEvents_eq_endpoints` states them.

## Main definitions

* `insertWeight`, `mergeWeights`: Rust's merged list, in Rust's key order.
* `mergedSideGather`, `mergedGathers`: the two gathers with merged weights.

## Main statements

* `mergeWeights_pairing`: the merged list pairs to the same sum as the unmerged list.
* `mergedGathers_residual`: the merged gathers' residual is the weighted endpoint residual.
* `ramEndpoints_tablesOf`, `ramMergedGathers_residual`: the Keccak endpoints meet the premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable Weight pair)
open Router.Slots.Virtual (RoutedGather RamSide RamSources OffsetWeight liveWeight)

variable {bundle : Interactive.OracleBundle}

/-! ## Rust's merged list -/

/-- Whether two weights share their provider and their pointer offset: Rust's map key. -/
def sameKey (v w : OffsetWeight) : Bool :=
  v.provider == w.provider && v.offset == w.offset

/-- Whether the key of `w` comes strictly before the key of `v`. Keys compare by provider, then
by offset, as Rust's ordered map does. -/
def keyBefore (w v : OffsetWeight) : Bool :=
  w.provider < v.provider || (w.provider == v.provider && w.offset < v.offset)

/-- **The sum of two weights at one key.** It keeps the key and the table of `v`. -/
def addWeight (v w : OffsetWeight) : OffsetWeight :=
  { v with weight := fun r b => v.weight r b + w.weight r b }

/-- **One step of Rust's merge.** If the list holds a weight at the key of `w`, it adds `w` to
that weight. Otherwise it inserts `w` before the first larger key. On a list sorted by key with
distinct keys, the result is again sorted with distinct keys.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:95`, `OffsetGather::add_port_weight` -/
def insertWeight (w : OffsetWeight) : List OffsetWeight → List OffsetWeight
  | [] => [w]
  | v :: rest =>
    if sameKey v w then addWeight v w :: rest
    else if keyBefore w v then w :: v :: rest
    else v :: insertWeight w rest

/-- **Rust's merged weights.** It folds `insertWeight` over the weights in the order the
endpoints add them. The result lists one weight per key, in key order, as Rust reads them.
Lean's provider number is the corner position, and corners come short first. So Lean's key
order is Rust's order on `PortProvider::Keccak(partition)`.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:113`, `OffsetGather::port_weights` -/
def mergeWeights (weights : List OffsetWeight) : List OffsetWeight :=
  weights.foldl (fun merged w => insertWeight w merged) []

/-- **The gather of one source side with merged weights.** Its value is that of `sideGather`.
Its weights are the merged scaled weights of that side's endpoints.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
def mergedSideGather (sources : RamSources bundle) (side : RamSide)
    (pairs : List (F128 × Endpoint)) : RoutedGather bundle :=
  let own := pairs.filter fun ce => decide (ce.2.side = side)
  RoutedGather.ofRam side sources (own.map fun ce => ce.1 * ce.2.value).sum
    (mergeWeights (own.flatMap fun ce => ce.2.weights.map (scaleWeight ce.1)))

/-- **The two RAM gathers as Rust stores them**, pre-state first. Endpoint `i` takes
coefficient `i`, as in `registerGathers`. Only the weights differ: here they are merged.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
def mergedGathers (sources : RamSources bundle) (endpoints : List Endpoint)
    (coefficients : Fin endpoints.length → F128) : List (RoutedGather bundle) :=
  [mergedSideGather sources .pre (coefficientPairs endpoints coefficients),
    mergedSideGather sources .post (coefficientPairs endpoints coefficients)]

/-- **Each provider reads one record table**: every weight's table is `tableOf` of its
provider. The merged weight keeps the first table, so merging needs this premise. -/
def TablesOf (tableOf : ℕ → RecordTable) (weights : List OffsetWeight) : Prop :=
  ∀ w ∈ weights, w.table = tableOf w.provider

/-! ## Merging keeps the pairing -/

/-- Two weights at one key, on one table, pair to the pairing of their sum. -/
theorem weightPairing_addWeight (sources : RamSources bundle) (data : bundle.Data)
    (side : RamSide) (v w : OffsetWeight) (provider : v.provider = w.provider)
    (offset : v.offset = w.offset) (table : v.table = w.table) :
    weightPairing sources data side (addWeight v w) =
      weightPairing sources data side v + weightPairing sources data side w := by
  obtain ⟨p, o, T, V⟩ := v
  obtain ⟨p', o', T', W⟩ := w
  dsimp only at provider offset table
  subst provider offset table
  simp only [weightPairing, addWeight, pair, liveWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hr : r < T.live <;> simp [hr, add_mul]

/-- One merge step keeps every table equal to its provider's table. -/
theorem insertWeight_tablesOf (tableOf : ℕ → RecordTable) (w : OffsetWeight)
    (hw : w.table = tableOf w.provider) :
    ∀ merged, TablesOf tableOf merged → TablesOf tableOf (insertWeight w merged)
  | [], _ => by simpa [TablesOf, insertWeight] using hw
  | v :: rest, h => by
    have hv : v.table = tableOf v.provider := h v (by simp)
    have hrest : TablesOf tableOf rest := fun u hu => h u (by simp [hu])
    unfold insertWeight
    split_ifs
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact hrest u hu
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact hw
      · exact hv
      · exact hrest u hu
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact insertWeight_tablesOf tableOf w hw rest hrest u hu

/-- **One merge step adds the new weight's pairing** to the list's sum. -/
theorem insertWeight_pairing (sources : RamSources bundle) (data : bundle.Data) (side : RamSide)
    (tableOf : ℕ → RecordTable) (w : OffsetWeight) (hw : w.table = tableOf w.provider) :
    ∀ merged, TablesOf tableOf merged →
      ((insertWeight w merged).map (weightPairing sources data side)).sum =
        weightPairing sources data side w + (merged.map (weightPairing sources data side)).sum
  | [], _ => by simp [insertWeight]
  | v :: rest, h => by
    have hv : v.table = tableOf v.provider := h v (by simp)
    have hrest : TablesOf tableOf rest := fun u hu => h u (by simp [hu])
    unfold insertWeight
    split_ifs with key
    · simp only [sameKey, Bool.and_eq_true, beq_iff_eq] at key
      have table : v.table = w.table := by rw [hv, hw, key.1]
      simp only [List.map_cons, List.sum_cons,
        weightPairing_addWeight sources data side v w key.1 key.2 table]
      ring
    · simp
    · simp only [List.map_cons, List.sum_cons,
        insertWeight_pairing sources data side tableOf w hw rest hrest]
      ring

/-- The fold of `mergeWeights` from any start list adds the pairings of the folded weights. -/
theorem foldl_insertWeight_pairing (sources : RamSources bundle) (data : bundle.Data)
    (side : RamSide) (tableOf : ℕ → RecordTable) :
    ∀ (weights merged : List OffsetWeight), TablesOf tableOf weights →
      TablesOf tableOf merged →
      ((weights.foldl (fun merged w => insertWeight w merged) merged).map
          (weightPairing sources data side)).sum =
        (merged.map (weightPairing sources data side)).sum +
          (weights.map (weightPairing sources data side)).sum
  | [], _, _, _ => by simp
  | w :: rest, merged, hws, hmerged => by
    have hw : w.table = tableOf w.provider := hws w (by simp)
    have hrest : TablesOf tableOf rest := fun u hu => hws u (by simp [hu])
    rw [List.foldl_cons, foldl_insertWeight_pairing sources data side tableOf rest _ hrest
      (insertWeight_tablesOf tableOf w hw merged hmerged),
      insertWeight_pairing sources data side tableOf w hw merged hmerged]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **Rust's merged list pairs to the same sum as the unmerged list**, when each provider reads
one record table. -/
theorem mergeWeights_pairing (sources : RamSources bundle) (data : bundle.Data) (side : RamSide)
    (tableOf : ℕ → RecordTable) (weights : List OffsetWeight) (h : TablesOf tableOf weights) :
    ((mergeWeights weights).map (weightPairing sources data side)).sum =
      (weights.map (weightPairing sources data side)).sum := by
  rw [mergeWeights, foldl_insertWeight_pairing sources data side tableOf weights [] h
    (by simp [TablesOf])]
  simp

/-- A RAM gather with merged weights has the residual of the unmerged gather. -/
theorem residual_ofRam_mergeWeights (logT : ℕ) (side : RamSide) (sources : RamSources bundle)
    (value : F128) (tableOf : ℕ → RecordTable) (weights : List OffsetWeight)
    (h : TablesOf tableOf weights) (data : bundle.Data) :
    (RoutedGather.ofRam side sources value (mergeWeights weights)).residual logT data =
      (RoutedGather.ofRam side sources value weights).residual logT data := by
  have hsum := mergeWeights_pairing sources data side tableOf weights h
  simp only [RoutedGather.residual]
  rw [Router.Slots.Virtual.pairing_ofRam, Router.Slots.Virtual.pairing_ofRam]
  simp only [RoutedGather.ofRam]
  exact congrArg (· - value) hsum

/-- Scaled endpoint weights keep their tables. -/
theorem tablesOf_scaled (tableOf : ℕ → RecordTable) (pairs : List (F128 × Endpoint))
    (h : ∀ ce ∈ pairs, TablesOf tableOf ce.2.weights) :
    TablesOf tableOf (pairs.flatMap fun ce => ce.2.weights.map (scaleWeight ce.1)) := by
  intro w hw
  simp only [List.mem_flatMap, List.mem_map] at hw
  obtain ⟨ce, hce, u, hu, hw⟩ := hw
  rw [← hw, scaleWeight_eq]
  exact h ce hce u hu

/-- **One side's merged gather has the residual of `sideGather`**, when every endpoint weight
reads its provider's table. -/
theorem mergedSideGather_residual (logT : ℕ) (sources : RamSources bundle) (side : RamSide)
    (tableOf : ℕ → RecordTable) (pairs : List (F128 × Endpoint))
    (h : ∀ ce ∈ pairs, TablesOf tableOf ce.2.weights) (data : bundle.Data) :
    (mergedSideGather sources side pairs).residual logT data =
      (sideGather sources side pairs).residual logT data := by
  have hw := tablesOf_scaled tableOf (pairs.filter fun ce => decide (ce.2.side = side))
    fun ce hce => h ce (List.mem_of_mem_filter hce)
  have hsum := mergeWeights_pairing sources data side tableOf _ hw
  simp only [RoutedGather.residual, mergedSideGather, sideGather]
  rw [Router.Slots.Virtual.pairing_ofRam, Router.Slots.Virtual.pairing_ofRam]
  simp only [RoutedGather.ofRam]
  exact congrArg (· - _) hsum

/-- **The merged gathers' residuals sum to the weighted endpoint residual**, as
`registerGathers_residual` states for the unmerged gathers. The premise says each provider
reads one record table. -/
theorem mergedGathers_residual (logT : ℕ) (sources : RamSources bundle)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128) (data : bundle.Data)
    (tableOf : ℕ → RecordTable) (h : ∀ e ∈ endpoints, TablesOf tableOf e.weights) :
    ((mergedGathers sources endpoints coefficients).map fun g => g.residual logT data).sum =
      weightedResidual sources data endpoints coefficients := by
  have hpairs : ∀ ce ∈ coefficientPairs endpoints coefficients, TablesOf tableOf ce.2.weights := by
    intro ce hce
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hce
    exact h _ (by simp)
  rw [← registerGathers_residual logT sources endpoints coefficients data]
  simp only [mergedGathers, registerGathers, List.map_cons, List.map_nil,
    mergedSideGather_residual logT sources _ tableOf _ hpairs data]

/-- **Merging keeps the gathers' values.** Rust adds `coefficient * value` per endpoint
before it merges any weight. So the shares, and the draws behind them, do not change. -/
theorem mergedGathers_value (sources : RamSources bundle) (endpoints : List Endpoint)
    (coefficients : Fin endpoints.length → F128) :
    (mergedGathers sources endpoints coefficients).map RoutedGather.value =
      (registerGathers sources endpoints coefficients).map RoutedGather.value :=
  rfl

/-! ## The Keccak endpoints -/

/-- **The record table of provider `n`**: the table of corner `n`, and an empty table past the
last corner. -/
def cornerTable (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (n : ℕ) : RecordTable :=
  if h : n < keccak.partitions.length then tables ⟨n, h⟩ else ⟨0, 0, fun _ => 0⟩

/-- The table of corner `c` is `cornerTable` at its position. -/
theorem cornerTable_val (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (c : Fin keccak.partitions.length) :
    cornerTable keccak tables c.val = tables c := by
  simp [cornerTable]

/-- **Every Keccak RAM weight reads its provider's table.** A weight of corner `c` has provider
`c` and table `tables c`. -/
theorem ramEndpoints_tablesOf (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) :
    ∀ e ∈ ramEndpoints keccak tables low outputs r,
      TablesOf (cornerTable keccak tables) e.weights := by
  have input : ∀ (o : OpeningPoint keccak) target flags,
      TablesOf (cornerTable keccak tables)
        (inputEndpoint keccak tables o target flags).weights := by
    intro o target flags w hw
    simp only [inputEndpoint, inputWeights, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨c, -, entry, -, ℓ, -, rfl⟩ := hw
    exact (cornerTable_val keccak tables c).symm
  intro e he
  simp only [ramEndpoints, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at he
  rcases he with rfl | rfl | ⟨c, -, rfl⟩
  · exact input _ _ _
  · exact input _ _ _
  · intro w hw
    simp only [outputEndpoint, List.mem_map] at hw
    obtain ⟨ℓ, -, rfl⟩ := hw
    exact (cornerTable_val keccak tables c).symm

/-- **The Keccak gathers as Rust stores them give the weighted endpoint residual.** So each
statement proved through that residual holds for Rust's merged gathers. These are
`registerGathers_closed`, the batch bound and the residual over the honest sources. Statements
about the weight lists themselves, such as the term limit, do not transfer this way.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
theorem ramMergedGathers_residual (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (sources : RamSources bundle)
    (coefficients : Fin (ramEndpoints keccak tables low outputs r).length → F128)
    (data : bundle.Data) :
    ((mergedGathers sources (ramEndpoints keccak tables low outputs r) coefficients).map
        fun g => g.residual logT data).sum =
      weightedResidual sources data (ramEndpoints keccak tables low outputs r) coefficients :=
  mergedGathers_residual logT sources _ coefficients data (cornerTable keccak tables)
    (ramEndpoints_tablesOf keccak tables low outputs r)

end BinaryJoltQed.Piop.Keccak.Link
