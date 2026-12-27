import BinaryJoltQed.Piop.Keccak.Link.Proofs.MergedWeights

/-!
# The Keccak RAM gathers stay within Rust's term limit

Rust stores one compact weight per provider and pointer offset, its key. A compact weight is a
list of rank-one tensors, its terms. Each Keccak endpoint weight is one tensor. When an endpoint
adds a weight at a stored key, Rust appends the tensor, and it fails past 64 terms.

This module shows each key of a Keccak RAM gather gets at most two terms. The pre-state gather
has two endpoints, and each adds at most one weight per key. The post-state gather has one
endpoint per corner. Each reads its own provider, at distinct offsets. So the limit never fires.

## Main definitions

* `maxTerms`: Rust's limit of 64 terms per weight.
* `weightKey`, `keyTerms`, `sideWeights`: the keys, the term count per key, and the weights one
  side adds before merging.

## Main statements

* `ramSideWeights_keyTerms_le_two`: each key of a Keccak RAM gather gets at most two terms.
* `ramSideWeights_keyTerms_le_maxTerms`: so Rust's term limit never fires.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape Partition)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RamSide OffsetWeight)

/-! ## Terms per key -/

/-- **Rust's term limit**: a compact weight holds at most 64 rank-one tensors.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs:44`, `MAX_TERMS` -/
def maxTerms : ℕ := 64

/-- **The key of a weight**: its provider and pointer offset, Rust's map key.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:95`, `OffsetGather::add_port_weight` -/
def weightKey (w : OffsetWeight) : ℕ × ℕ :=
  (w.provider, w.offset)

/-- **The weights one side adds, in order**, before Rust merges them: each endpoint of that side
adds its weights scaled by its coefficient. `mergedSideGather` merges exactly this list.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:185`, `register_port_gathers_with` -/
def sideWeights (side : RamSide) (pairs : List (F128 × Endpoint)) : List OffsetWeight :=
  (pairs.filter fun ce => decide (ce.2.side = side)).flatMap fun ce =>
    ce.2.weights.map (scaleWeight ce.1)

/-- **The number of terms Rust stores at a key**: the number of weights added at that key. Each
Keccak endpoint weight is one rank-one tensor, and adding a weight appends its tensor.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:57`, `RamGatherPoint::weight`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs:755`, `Omega::try_add_scaled` -/
def keyTerms (weights : List OffsetWeight) (key : ℕ × ℕ) : ℕ :=
  (weights.map weightKey).count key

/-! ## The keys of the Keccak endpoints -/

/-- The offsets of one corner's input weights, in order. -/
def inputOffsets (p : Partition) : List ℕ :=
  (inputPorts p).flatMap fun entry =>
    (List.range entry.2.words).map (weightOffset (writerWords p) entry.1)

/-- The offsets of one corner's output weights, in order. -/
def outputOffsets (p : Partition) : List ℕ :=
  (List.range (writerWords p)).map (weightOffset (writerWords p) (writerIndex p))

/-- The short partition's written port has four words. -/
theorem writerWords_short : writerWords .short = 4 :=
  rfl

/-- The sponge partition's written port has 25 words. -/
theorem writerWords_sponge : writerWords .sponge = 25 :=
  rfl

/-- The short partition's input lanes fill offsets 0 to 7. -/
theorem inputOffsets_short : inputOffsets .short = List.range 8 := by
  rw [inputOffsets, inputPorts_short, writerWords_short, show 8 = 4 + 4 from rfl, List.range_add]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- The sponge partition's input lanes fill offsets 0 to 41. -/
theorem inputOffsets_sponge : inputOffsets .sponge = List.range 42 := by
  rw [inputOffsets, inputPorts_sponge, writerWords_sponge, show 42 = 25 + 17 from rfl,
    List.range_add]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- The input ports' lanes sit at distinct offsets. -/
theorem inputOffsets_nodup (p : Partition) : (inputOffsets p).Nodup := by
  cases p
  · rw [inputOffsets_short]
    exact List.nodup_range
  · rw [inputOffsets_sponge]
    exact List.nodup_range

/-- The written port's lanes sit at distinct offsets. -/
theorem outputOffsets_nodup (p : Partition) : (outputOffsets p).Nodup :=
  List.nodup_range.map fun _ _ h => by simpa [weightOffset] using h

/-- Offsets tagged by distinct corners give distinct keys. -/
theorem tagged_nodup {n : ℕ} (f : Fin n → List ℕ) (hf : ∀ c, (f c).Nodup) :
    ((List.finRange n).flatMap fun c => (f c).map fun o => (c.val, o)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => (hf c).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange n).imp fun {a b} hab => List.disjoint_left.2 fun {x} hx hy => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨o', -, h⟩ := List.mem_map.1 hy
  exact hab (Fin.ext (Prod.mk.inj h).1).symm

/-- The keys of an input endpoint: each corner's input offsets, tagged by the corner. -/
theorem inputEndpoint_keys (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (o : OpeningPoint keccak)
    (target : F128) (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    (inputEndpoint keccak tables o target flags).weights.map weightKey =
      (List.finRange keccak.partitions.length).flatMap fun c =>
        (inputOffsets (cornerPartition keccak c)).map fun off => (c.val, off) := by
  simp only [inputEndpoint, inputWeights, inputOffsets, List.map_flatMap, List.map_map,
    Function.comp_def, weightKey]

/-- The keys of corner `c`'s output endpoint: its output offsets, tagged by the corner. -/
theorem outputEndpoint_keys (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (q : OutputPoint keccak) (c : Fin keccak.partitions.length) :
    (outputEndpoint keccak tables low outputs q c).weights.map weightKey =
      (outputOffsets (cornerPartition keccak c)).map fun off => (c.val, off) := by
  simp only [outputEndpoint, outputOffsets, List.map_map, Function.comp_def, weightKey]

/-- An input endpoint adds at most one weight per key. -/
theorem inputEndpoint_keys_nodup (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (o : OpeningPoint keccak)
    (target : F128) (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    ((inputEndpoint keccak tables o target flags).weights.map weightKey).Nodup := by
  rw [inputEndpoint_keys]
  exact tagged_nodup _ fun c => inputOffsets_nodup _

/-! ## The bound -/

/-- The keys of the endpoints of one side, in order. -/
def endpointKeys (side : RamSide) (endpoints : List Endpoint) : List (ℕ × ℕ) :=
  (endpoints.filter fun e => decide (e.side = side)).flatMap fun e => e.weights.map weightKey

/-- The keys of an append are the keys of each part. -/
theorem endpointKeys_append (side : RamSide) (l l' : List Endpoint) :
    endpointKeys side (l ++ l') = endpointKeys side l ++ endpointKeys side l' := by
  rw [endpointKeys, endpointKeys, endpointKeys, List.filter_append, List.flatMap_append]

/-- No endpoints give no keys. -/
theorem endpointKeys_nil (side : RamSide) : endpointKeys side [] = [] :=
  rfl

/-- An endpoint of the side contributes its keys first. -/
theorem endpointKeys_cons_of_side {side : RamSide} {e : Endpoint} (h : e.side = side)
    (l : List Endpoint) :
    endpointKeys side (e :: l) = e.weights.map weightKey ++ endpointKeys side l := by
  rw [endpointKeys, endpointKeys, List.filter_cons_of_pos (by simpa using h), List.flatMap_cons]

/-- An endpoint of the other side contributes no keys. -/
theorem endpointKeys_cons_of_ne {side : RamSide} {e : Endpoint} (h : e.side ≠ side)
    (l : List Endpoint) : endpointKeys side (e :: l) = endpointKeys side l := by
  rw [endpointKeys, endpointKeys, List.filter_cons_of_neg (by simpa using h)]

/-- Endpoints all of the other side contribute no keys. -/
theorem endpointKeys_map_of_ne {α : Type} {side : RamSide} (f : α → Endpoint)
    (hf : ∀ a, (f a).side ≠ side) (l : List α) : endpointKeys side (l.map f) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, endpointKeys_cons_of_ne (hf a), ih]

/-- Endpoints all of the side contribute their keys in order. -/
theorem endpointKeys_map_of_side {α : Type} {side : RamSide} (f : α → Endpoint)
    (hf : ∀ a, (f a).side = side) (l : List α) :
    endpointKeys side (l.map f) = l.flatMap fun a => (f a).weights.map weightKey := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, endpointKeys_cons_of_side (hf a), ih, List.flatMap_cons]

/-- An input endpoint reads the pre-state source. -/
theorem inputEndpoint_side (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (o : OpeningPoint keccak)
    (target : F128) (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    (inputEndpoint keccak tables o target flags).side = .pre :=
  rfl

/-- An output endpoint reads the post-state source. -/
theorem outputEndpoint_side (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (q : OutputPoint keccak) (c : Fin keccak.partitions.length) :
    (outputEndpoint keccak tables low outputs q c).side = .post :=
  rfl

/-- A sublist of endpoints gives a sublist of keys. -/
theorem endpointKeys_sublist (side : RamSide) {l l' : List Endpoint} (h : l.Sublist l') :
    (endpointKeys side l).Sublist (endpointKeys side l') := by
  unfold endpointKeys
  exact (h.filter _).flatMap _

/-- Scaling a weight keeps its key.

The proof rewrites by `scaleWeight_eq` and the definition of `weightKey`. A proof by `rfl` or
`dsimp` makes the kernel compare the scaled weight with the original as a whole. That unfolds
field multiplication and exhausts memory. -/
theorem weightKey_scaleWeight (a : F128) (w : OffsetWeight) :
    weightKey (scaleWeight a w) = weightKey w := by
  rw [scaleWeight_eq, weightKey, weightKey]

/-- Scaling keeps keys, so a side's keys are those of its endpoints. -/
theorem sideWeights_keys (side : RamSide) (pairs : List (F128 × Endpoint)) :
    (sideWeights side pairs).map weightKey = endpointKeys side (pairs.map Prod.snd) := by
  simp only [sideWeights, endpointKeys, List.map_flatMap, List.map_map, List.filter_map,
    List.flatMap_map, Function.comp_def, weightKey_scaleWeight]

/-- The endpoints that a coefficient list pairs with form a sublist of the endpoints. -/
theorem zip_snd_sublist : ∀ (cs : List F128) (es : List Endpoint),
    ((cs.zip es).map Prod.snd).Sublist es := by
  intro cs
  induction cs with
  | nil => intro es; simp
  | cons c cs ih =>
    intro es
    cases es with
    | nil => simp
    | cons e es => exact (ih es).cons_cons e

/-- **Each key of the Keccak endpoints of one side gets at most two weights.** -/
theorem ramEndpointKeys_count_le (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (side : RamSide) (key : ℕ × ℕ) :
    (endpointKeys side (ramEndpoints keccak tables low outputs r)).count key ≤ 2 := by
  rw [ramEndpoints, endpointKeys_append]
  cases side with
  | pre =>
    have post : ∀ c, (outputEndpoint keccak tables low outputs r.output c).side ≠ .pre :=
      fun c h => by rw [outputEndpoint_side] at h; cases h
    rw [endpointKeys_map_of_ne _ post, endpointKeys_cons_of_side (inputEndpoint_side _ _ _ _ _),
      endpointKeys_cons_of_side (inputEndpoint_side _ _ _ _ _), endpointKeys_nil,
      List.append_nil, List.append_nil, List.count_append]
    have h1 := List.nodup_iff_count_le_one.1 (inputEndpoint_keys_nodup keccak tables r.middle
      r.middleTarget outputs.flags) key
    have h2 := List.nodup_iff_count_le_one.1 (inputEndpoint_keys_nodup keccak tables r.inputs
      r.inputTarget fun c => if cornerPartition keccak c = .short then r.shortFlags else 0) key
    omega
  | post =>
    have pre : ∀ o t f, (inputEndpoint keccak tables o t f).side ≠ .post :=
      fun o t f h => by rw [inputEndpoint_side] at h; cases h
    rw [endpointKeys_cons_of_ne (pre _ _ _), endpointKeys_cons_of_ne (pre _ _ _),
      endpointKeys_nil, List.nil_append,
      endpointKeys_map_of_side _ (outputEndpoint_side keccak tables low outputs r.output)]
    simp only [outputEndpoint_keys]
    exact (List.nodup_iff_count_le_one.1
      (tagged_nodup _ fun c => outputOffsets_nodup _) key).trans (by norm_num)

/-- **Each key of a Keccak RAM gather gets at most two terms.** The two input endpoints each add
at most one weight per key. The output endpoints read distinct providers. This holds for every
side and every coefficient list. -/
theorem ramSideWeights_keyTerms_le_two (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (coefficients : List F128)
    (side : RamSide) (key : ℕ × ℕ) :
    keyTerms (sideWeights side (coefficients.zip (ramEndpoints keccak tables low outputs r)))
      key ≤ 2 := by
  rw [keyTerms, sideWeights_keys]
  exact ((endpointKeys_sublist side (zip_snd_sublist _ _)).count_le key).trans
    (ramEndpointKeys_count_le keccak tables low outputs r side key)

/-- **Rust's term limit never fires on the Keccak RAM gathers**: every key stays within 64
terms, so `add_port_weight` never returns `TermLimit` for them.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:95`, `OffsetGather::add_port_weight` -/
theorem ramSideWeights_keyTerms_le_maxTerms (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (coefficients : List F128)
    (side : RamSide) (key : ℕ × ℕ) :
    keyTerms (sideWeights side (coefficients.zip (ramEndpoints keccak tables low outputs r)))
      key ≤ maxTerms :=
  (ramSideWeights_keyTerms_le_two keccak tables low outputs r coefficients side key).trans
    (by norm_num [maxTerms])

end BinaryJoltQed.Piop.Keccak.Link
