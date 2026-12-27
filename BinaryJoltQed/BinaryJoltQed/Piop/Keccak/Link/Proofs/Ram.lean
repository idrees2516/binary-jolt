import BinaryJoltQed.Piop.Keccak.Link.Ram
import BinaryJoltQed.Piop.Router.Slots.Proofs.Virtual.Algebra
import BinaryJoltQed.Piop.Ports.Proofs.KeccakStep
import BinaryJoltQed.Piop.Router.Cycles.Defs.Join

/-!
# Soundness and completeness of the two Keccak RAM gathers

The router's gather soundness gives one equation: the registered gathers' residuals sum to zero.
The Keccak gathers' residual is the coefficient-weighted sum of the endpoint residuals. Each
coefficient is drawn after its endpoint is fixed, so a nonzero endpoint residual closes the sum
for at most one coefficient value. When every endpoint closes, the semantic lemmas say what the
targets are. An input target is the input port words that the records name in RAM. An output
target is each record's written word: the written port's word before the record's cycle, XOR
the record's own increment. It is not the RAM after the calls.

For completeness this module proves a conditional result. `registerGathers_closed` assumes
that every endpoint closes and concludes that the gathers close. `registerGathers_honest` in
`Proofs/Sources.lean` derives that closure over the honest sources from three target premises.
Here `routedInput_honest` shows only that one honest record routes its RAM words to the
permutation input. Not yet derived are the honest output flags, the short corners' padding
constants and the output identities. Those would discharge the target premises.

## Main statements

* `registerGathers_offTrace`: the gathers add no trace term.
* `registerGathers_residual`: the gathers' residual is the weighted endpoint residual.
* `coefficientPairs_eq_zip`: the coefficient pairs drop no endpoint.
* `weightedResidual_update`, `endpoint_residual_eq_zero`: two closing values of one coefficient
  force a zero endpoint residual. `Proofs/Batch.lean` lifts this to one `1/q` bound.
* `registerGathers_closed`: closed endpoints close the gathers.
* `inputEndpoint_residual`, `outputEndpoint_residual`: what a closed endpoint says about RAM.
* `routedInput_matches`, `routedInput_honest`: honest records route the permutation input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open BinaryJoltQed.Ext
open Rv64i (Word Window Reg)
open Ledger.Full (KeccakShape Partition)
open Ports (KeccakPortRecord Ram keccakFlavour keccakSponge)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable Weight pair)
open Router.Slots.Virtual (RoutedGather RamSide RamSources OffsetWeight liveWeight)

variable {bundle : Interactive.OracleBundle}

/-! ## The gathers as weighted endpoints -/

/-- **The pairing of one weight** with the RAM source of a side: the old word, plus the
increment on the post side. -/
def weightPairing (sources : RamSources bundle) (data : bundle.Data) (side : RamSide)
    (w : OffsetWeight) : F128 :=
  pair w.table.logRecords (liveWeight w.table w.weight)
    (sources.old data w.provider w.offset +
      if side = .post then sources.increment data w.provider w.offset else 0)

/-- **The residual of one endpoint**: the pairings of its weights with the RAM sources of its
side, minus its value. -/
def Endpoint.residual (sources : RamSources bundle) (data : bundle.Data) (e : Endpoint) : F128 :=
  (e.weights.map (weightPairing sources data e.side)).sum - e.value

/-- **The weighted residual of the endpoints**: the sum over endpoints `i` of coefficient `i`
times the residual of endpoint `i`. Every endpoint has a coefficient, so none drops out. -/
def weightedResidual (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128) : F128 :=
  ∑ i, coefficients i * endpoints[i].residual sources data

/-- **The gathers stay off the trace.** Every product routes to the memory or increment target. -/
theorem registerGathers_offTrace (sources : RamSources bundle) (endpoints : List Endpoint)
    (coefficients : Fin endpoints.length → F128) :
    ∀ g ∈ registerGathers sources endpoints coefficients,
      Router.Cycles.Join.traceProducts g = [] := by
  intro g hg
  simp only [registerGathers, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
  · simp only [Router.Cycles.Join.traceProducts, sideGather, RoutedGather.ofRam,
      List.filter_eq_nil_iff, List.mem_flatMap]
    rintro p ⟨w, -, hp⟩
    simp [OffsetWeight.products] at hp
    rcases hp with rfl | rfl <;> simp

/-- A scaled weight pairs to the scaled pairing. -/
theorem pair_scale (logT : ℕ) (T : RecordTable) (coefficient : F128) (W S : Weight F128) :
    pair logT (liveWeight T fun r b => coefficient * W r b) S =
      coefficient * pair logT (liveWeight T W) S := by
  simp only [pair, liveWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-- A scaled weight keeps its provider, offset and table. -/
theorem scaleWeight_eq (c : F128) (w : OffsetWeight) :
    scaleWeight c w = ⟨w.provider, w.offset, w.table, fun r b => c * w.weight r b⟩ :=
  rfl

/-- A scaled weight pairs to the scaled pairing at either side. -/
theorem weightPairing_scale (sources : RamSources bundle) (data : bundle.Data) (side : RamSide)
    (c : F128) (w : OffsetWeight) :
    weightPairing sources data side (scaleWeight c w) = c * weightPairing sources data side w := by
  rw [scaleWeight_eq]
  exact pair_scale _ _ _ _ _

/-- A flattened list of scaled weights sums to the coefficient-weighted sums. -/
theorem sum_flatMap_scaled {α β : Type} (l : List (F128 × α)) (ws : α → List β) (f : β → F128)
    (scale : F128 → β → β) (hscale : ∀ c w, f (scale c w) = c * f w) :
    ((l.flatMap fun ce => (ws ce.2).map (scale ce.1)).map f).sum =
      (l.map fun ce => ce.1 * ((ws ce.2).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons ce rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, hscale, List.sum_map_mul_left, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- **One side's gather residual** is the coefficient-weighted residual of that side's endpoints. -/
theorem residual_sideGather (logT : ℕ) (sources : RamSources bundle) (side : RamSide)
    (pairs : List (F128 × Endpoint)) (data : bundle.Data) :
    (sideGather sources side pairs).residual logT data =
      ((pairs.filter fun ce => decide (ce.2.side = side)).map fun ce =>
        ce.1 * ce.2.residual sources data).sum := by
  have own : ∀ ce ∈ pairs.filter (fun ce => decide (ce.2.side = side)), ce.2.side = side :=
    fun ce h => by simpa using (List.mem_filter.1 h).2
  simp only [RoutedGather.residual, sideGather]
  rw [Router.Slots.Virtual.pairing_ofRam]
  simp only [RoutedGather.ofRam]
  change ((List.flatMap _ _).map (weightPairing sources data side)).sum - _ = _
  rw [sum_flatMap_scaled _ Endpoint.weights _ scaleWeight (weightPairing_scale sources data side)]
  generalize pairs.filter (fun ce => decide (ce.2.side = side)) = l at own ⊢
  induction l with
  | nil => simp
  | cons ce rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Endpoint.residual, own ce (by simp), ← ih fun x hx => own x (by simp [hx])]
    ring

/-- The two side gathers of any coefficient and endpoint pairs sum to the weighted residual of
the pairs. -/
theorem pairs_residual (logT : ℕ) (sources : RamSources bundle)
    (pairs : List (F128 × Endpoint)) (data : bundle.Data) :
    ([sideGather sources .pre pairs, sideGather sources .post pairs].map
        fun g => g.residual logT data).sum =
      (pairs.map fun ce => ce.1 * ce.2.residual sources data).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    residual_sideGather]
  induction pairs with
  | nil => simp
  | cons ce rest ih =>
    cases h : ce.2.side <;> simp [h] <;> linear_combination ih

/-- The coefficient pairs are the coefficient list zipped with the endpoints. The two lists have
the same length, so the zip drops nothing. -/
theorem coefficientPairs_eq_zip (endpoints : List Endpoint)
    (coefficients : Fin endpoints.length → F128) :
    coefficientPairs endpoints coefficients = (List.ofFn coefficients).zip endpoints := by
  refine List.ext_getElem (by simp [coefficientPairs]) fun i h₁ h₂ => ?_
  simp [coefficientPairs]

/-- **The two gathers' residuals sum to the weighted endpoint residual.** -/
theorem registerGathers_residual (logT : ℕ) (sources : RamSources bundle)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128)
    (data : bundle.Data) :
    ((registerGathers sources endpoints coefficients).map fun g => g.residual logT data).sum =
      weightedResidual sources data endpoints coefficients := by
  rw [registerGathers, pairs_residual, coefficientPairs, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Changing coefficient `j` changes the weighted residual by the change times residual `j`. -/
theorem weightedResidual_update (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128)
    (j : Fin endpoints.length) (a : F128) :
    weightedResidual sources data endpoints (Function.update coefficients j a) =
      weightedResidual sources data endpoints coefficients +
        (a - coefficients j) * endpoints[j].residual sources data := by
  have key : ∀ i, Function.update coefficients j a i * endpoints[i].residual sources data =
      coefficients i * endpoints[i].residual sources data +
        if i = j then (a - coefficients j) * endpoints[j].residual sources data else 0 := by
    intro i
    by_cases h : i = j
    · subst h
      simp only [Function.update_apply, ↓reduceIte]
      ring
    · simp only [Function.update_apply, h, ↓reduceIte, add_zero]
  simp only [weightedResidual, key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **Soundness of the gathers, per endpoint.** Fix every coefficient but coefficient `j`, and any
other residual `other` of the router. If two values of coefficient `j` both close the sum, then
endpoint `j` closes. So a nonzero endpoint residual passes for at most one drawn value. -/
theorem endpoint_residual_eq_zero (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128)
    (j : Fin endpoints.length) (a a' other : F128) (hne : a ≠ a')
    (closes : weightedResidual sources data endpoints (Function.update coefficients j a) +
      other = 0)
    (closes' : weightedResidual sources data endpoints (Function.update coefficients j a') +
      other = 0) :
    endpoints[j].residual sources data = 0 := by
  rw [weightedResidual_update] at closes closes'
  have h : (a - a') * endpoints[j].residual sources data = 0 := by
    linear_combination closes - closes'
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)

/-- **Completeness of the gathers.** When every endpoint closes, both gathers close for every
choice of coefficients. -/
theorem registerGathers_closed (logT : ℕ) (sources : RamSources bundle)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128)
    (data : bundle.Data) (closed : ∀ e ∈ endpoints, e.residual sources data = 0) :
    ((registerGathers sources endpoints coefficients).map fun g => g.residual logT data).sum =
      0 := by
  rw [registerGathers_residual]
  exact Finset.sum_eq_zero fun i _ => by rw [closed _ (by simp), mul_zero]

/-! ## What a closed endpoint says -/

/-- A word weight pairs with a word's bits to the factors times the word's value. -/
theorem pair_wordWeight {d : ℕ} (T : RecordTable) (live : T.live ≤ 2 ^ T.logRecords)
    (factor : F128) (record : Fin d → F128) (bit : Fin 6 → F128) (S : Weight F128)
    (word : ℕ → Word) (hS : ∀ r b, r < T.live → b < 64 → S r b = bitOf (word r) b) :
    pair T.logRecords (liveWeight T (wordWeight factor record bit)) S =
      factor * ∑ r ∈ Finset.range T.live, eqIndex record r * wordValue bit (word r) := by
  simp only [pair]
  rw [← Finset.sum_subset (Finset.range_mono live)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    simp only [liveWeight, wordWeight, hr', ↓reduceIte, wordValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hS r b hr' (Finset.mem_range.1 hb)]
    ring
  · intro r _ hr
    have hr' : ¬r < T.live := by simpa using hr
    simp [liveWeight, hr']

/-- Every input port sits at one of the three port positions. -/
theorem inputPorts_lt (p : Partition) : ∀ entry ∈ inputPorts p, entry.1 < 3 := by
  cases p <;> decide

/-- **No input port is wider than the written port.** The short partition reads two ports of 4
words and writes 4. The sponge partition reads 25 and 17 words and writes 25. So offset
`port * writerWords + lane` names one port and lane for every input lane.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:16`, `weight_offset` -/
theorem inputPorts_words_le (p : Partition) :
    ∀ entry ∈ inputPorts p, entry.2.words ≤ writerWords p := by
  cases p <;> decide

/-- **What a closed input endpoint says.** When the sources name the records' port words, the
input endpoint's residual is the records' input port words at the opening point, minus the
target and the constants. -/
theorem inputEndpoint_residual (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) (ramAt : ℕ → Ram)
    (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (live : ∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords)
    (o : OpeningPoint keccak) (target : F128)
    (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    (inputEndpoint keccak tables o target flags).residual sources data =
      inputValue keccak tables records ramAt o -
        (target + ∑ c, inputConstants keccak o flags c) := by
  simp only [Endpoint.residual, inputEndpoint]
  delta weightPairing
  simp only [reduceCtorEq, ↓reduceIte, add_zero]
  congr 1
  rw [inputValue, Fin.sum_univ_def]
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, inputWeights]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun entry hentry => ?_)
  refine congrArg List.sum (List.map_congr_left fun ℓ hℓ => ?_)
  exact pair_wordWeight (tables c) (live c) _ _ o.bit _
    (fun r => portWordAt (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle)
      entry.1 ℓ)
    fun r b hr hb => named.old c entry hentry ℓ (List.mem_range.1 hℓ) r hr b hb

/-- **What a closed output endpoint says.** When the sources name the records' new words, the
output endpoint's residual is the written words at the output point minus the endpoint's value. -/
theorem outputEndpoint_residual (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → KeccakPortRecord) (ramAt : ℕ → Ram)
    (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (live : ∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (q : OutputPoint keccak)
    (c : Fin keccak.partitions.length) :
    (outputEndpoint keccak tables low outputs q c).residual sources data =
      outputValue keccak tables records ramAt low q c -
        (outputEndpoint keccak tables low outputs q c).value := by
  simp only [Endpoint.residual, outputEndpoint, outputValue]
  delta weightPairing
  simp only [↓reduceIte]
  congr 1
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ℓ hℓ => ?_)
  exact pair_wordWeight (tables c) (live c) _ _ (q.bit c) _
    (fun r => writtenWord (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle) ℓ)
    fun r b hr hb => named.new c ℓ (List.mem_range.1 hℓ) r hr b hb

/-! ## Honest records -/

/-- The input ports of the short partition: `rs1` and `rs2`, four words each. -/
theorem inputPorts_short :
    inputPorts .short = [(0, ⟨10, 0, 4, .read⟩), (1, ⟨11, 4, 4, .read⟩)] := by
  decide

/-- The input ports of the sponge partition: the 25 state words and the 17 message words. -/
theorem inputPorts_sponge :
    inputPorts .sponge = [(0, ⟨10, 0, 25, .readWrite⟩), (1, ⟨11, 0, 17, .read⟩)] := by
  decide

/-- **A matching record routes the permutation input.** If the record matches a call of the
partition's sponge kind, its routed input at every lane is the call's input state. -/
theorem routedInput_matches {K : ℕ} {window : Window K} {call : Keccak.Call} {cycle : ℕ}
    {regs : Reg → Word} {mem : Mem} {record : KeccakPortRecord} (p : Partition)
    (h : record.Matches window call cycle regs mem) (hp : keccakSponge call = partitionSponge p)
    (lane : Fin 25) :
    routedInput p record (Ram.ofMem window mem) lane = (call.input regs mem)[lane] := by
  obtain ⟨lane, hl⟩ := lane
  have hf := h.flavour
  have h0 := h.ram_portWord 0
  have h1 := h.ram_portWord 1
  cases p <;> cases call
  all_goals try (simp [keccakSponge, partitionSponge] at hp; done)
  all_goals
    rw [hp] at hf
    simp [Keccak.Call.ports] at h0 h1
    have h0z := h0 0
    simp only [add_zero] at h0z
    try (have h1z := h1 0; simp only [add_zero] at h1z)
    interval_cases lane <;>
      first
      | simp [routedInput, inputPortWord, portWord, constantWord, hf, inputPorts_short,
          inputPorts_sponge, Keccak.Call.input, Keccak.Call.initConstant, readWords, h0, h1,
          h0z, h1z, Keccak.Call.ports]
      | simp [routedInput, inputPortWord, portWord, constantWord, hf, inputPorts_sponge,
          Keccak.Call.input, Keccak.Call.initConstant, readWords, h0, h0z, Keccak.Call.ports]

/-- **Honest records route the permutation input.** Every record of `honestKeccakRecords` comes
from a call in the trace whose input state its routed input equals.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74`, `RamGatherPoint::add_input` -/
theorem routedInput_honest {T : ℕ} (ramBits : ℕ) (window : Window (2 ^ ramBits)) (p : Partition)
    (callAt : Fin T → Option Ports.KeccakCallState)
    (inWindow : ∀ j st, callAt j = some st → Ext.PortsInWindow window st.regs st.call.ports)
    (record : KeccakPortRecord)
    (mem : record ∈ Ports.honestKeccakRecords ramBits window (partitionSponge p) callAt) :
    ∃ st : Ports.KeccakCallState, ∃ j : Fin T, callAt j = some st ∧
      ∀ lane : Fin 25, routedInput p record (Ram.ofMem window st.mem) lane =
        (st.call.input st.regs st.mem)[lane] := by
  obtain ⟨inTrace, st, hst, hsponge, hmatch⟩ :=
    Ports.honestKeccakRecords_hold ramBits window (partitionSponge p) callAt inWindow record mem
  exact ⟨st, _, hst, routedInput_matches p hmatch hsponge⟩

end BinaryJoltQed.Piop.Keccak.Link
