import BinaryJoltQed.Piop.Keccak.Link.Proofs.Sources

/-!
# The Keccak RAM gathers read only what the sources name

A RAM weight pairs with its source only on live records and bits below 64. On those entries,
any sources that meet `SourcesName` agree with the honest sources: both hold the bits of the port
words that the records name. So the gathers' pairings, and their residual, are the same for any
such sources as for `honestSources`. The verifier's equation is then a statement about the
records' port words, whatever the committed sources hold past the live records.

## Main definitions

* `gatherPairing`: the coefficient-weighted pairings of the endpoints' weights.

## Main statements

* `weightPairing_congr`: a pairing reads only live records and bits below 64.
* `ramEndpoints_pairing_honest`: each Keccak RAM weight pairs as with the honest sources.
* `gatherPairing_honest`, `weightedResidual_honest`: the sums over the honest sources.
* `registerGathers_residual_honest`: the gathers' residual over the honest sources.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable pair)
open Router.Slots.Virtual (RoutedGather RamSide RamSources OffsetWeight liveWeight)

variable {bundle : Interactive.OracleBundle}

/-- **The coefficient-weighted pairings of the endpoints.** It sums, over endpoints `i`,
coefficient `i` times the pairings of endpoint `i`'s weights with its side's source. -/
def gatherPairing (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128) : F128 :=
  ∑ i, coefficients i * (endpoints[i].weights.map (weightPairing sources data endpoints[i].side)).sum

/-- **A pairing reads only live records and bits below 64.** Two sources that agree there give
the same pairing. -/
theorem weightPairing_congr (s s' : RamSources bundle) (data : bundle.Data) (side : RamSide)
    (w : OffsetWeight)
    (h : ∀ r < w.table.live, ∀ b < 64,
      (s.old data w.provider w.offset +
          if side = .post then s.increment data w.provider w.offset else 0) r b =
        (s'.old data w.provider w.offset +
          if side = .post then s'.increment data w.provider w.offset else 0) r b) :
    weightPairing s data side w = weightPairing s' data side w := by
  unfold weightPairing pair
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b hb => ?_
  by_cases hr : r < w.table.live
  · simp only [liveWeight, hr, ↓reduceIte]
    rw [h r hr b (Finset.mem_range.1 hb)]
  · simp only [liveWeight, hr, ↓reduceIte, zero_mul]

/-- The weights of an input endpoint pair as with the honest sources. -/
theorem inputEndpoint_pairing_honest (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (o : OpeningPoint keccak) (target : F128) (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    ∀ w ∈ (inputEndpoint keccak tables o target flags).weights,
      weightPairing sources data .pre w =
        weightPairing (honestSources keccak records ramAt) data .pre w := by
  have honest := honestSources_name (bundle := bundle) keccak tables records ramAt data
  intro w hw
  simp only [inputEndpoint, inputWeights, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_finRange, true_and] at hw
  obtain ⟨c, entry, hentry, ℓ, hℓ, rfl⟩ := hw
  refine weightPairing_congr _ _ _ _ _ fun r hr b hb => ?_
  simp only [reduceCtorEq, ↓reduceIte, add_zero]
  exact (named.old c entry hentry ℓ hℓ r hr b hb).trans
    (honest.old c entry hentry ℓ hℓ r hr b hb).symm

/-- The weights of an output endpoint pair as with the honest sources. -/
theorem outputEndpoint_pairing_honest (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (q : OutputPoint keccak)
    (c : Fin keccak.partitions.length) :
    ∀ w ∈ (outputEndpoint keccak tables low outputs q c).weights,
      weightPairing sources data .post w =
        weightPairing (honestSources keccak records ramAt) data .post w := by
  have honest := honestSources_name (bundle := bundle) keccak tables records ramAt data
  intro w hw
  simp only [outputEndpoint, List.mem_map, List.mem_range] at hw
  obtain ⟨ℓ, hℓ, rfl⟩ := hw
  refine weightPairing_congr _ _ _ _ _ fun r hr b hb => ?_
  simp only [↓reduceIte, Pi.add_apply]
  exact (named.new c ℓ hℓ r hr b hb).trans (honest.new c ℓ hℓ r hr b hb).symm

/-- **Each Keccak RAM weight pairs as with the honest sources.** The premise `named` says the
sources hold the records' port words on live records and bits below 64. -/
theorem ramEndpoints_pairing_honest (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak) :
    ∀ e ∈ ramEndpoints keccak tables low outputs r,
      e.weights.map (weightPairing sources data e.side) =
        e.weights.map (weightPairing (honestSources keccak records ramAt) data e.side) := by
  intro e he
  simp only [ramEndpoints, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_finRange, true_and] at he
  rcases he with rfl | rfl | ⟨c, rfl⟩
  · exact List.map_congr_left
      (inputEndpoint_pairing_honest keccak tables records ramAt sources data named _ _ _)
  · exact List.map_congr_left
      (inputEndpoint_pairing_honest keccak tables records ramAt sources data named _ _ _)
  · exact List.map_congr_left
      (outputEndpoint_pairing_honest keccak tables records ramAt sources data named _ _ _ c)

/-- **The gather pairings equal those over the honest sources**, for any sources that name the
records' port words. -/
theorem gatherPairing_honest (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak)
    (coefficients : Fin (ramEndpoints keccak tables low outputs r).length → F128) :
    gatherPairing sources data (ramEndpoints keccak tables low outputs r) coefficients =
      gatherPairing (honestSources keccak records ramAt) data
        (ramEndpoints keccak tables low outputs r) coefficients :=
  Finset.sum_congr rfl fun i _ => by
    rw [ramEndpoints_pairing_honest keccak tables records ramAt sources data named low outputs r
      _ (by simp)]

/-- **The weighted residual equals the one over the honest sources**, for any sources that name
the records' port words. -/
theorem weightedResidual_honest (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak)
    (coefficients : Fin (ramEndpoints keccak tables low outputs r).length → F128) :
    weightedResidual sources data (ramEndpoints keccak tables low outputs r) coefficients =
      weightedResidual (honestSources keccak records ramAt) data
        (ramEndpoints keccak tables low outputs r) coefficients :=
  Finset.sum_congr rfl fun i _ => by
    rw [Endpoint.residual, Endpoint.residual, ramEndpoints_pairing_honest keccak tables records
      ramAt sources data named low outputs r _ (by simp)]

/-- **The gathers' residual is the weighted residual over the honest sources.** Take any sources
that name the records' port words. Then the two gathers' residuals sum to the coefficient-weighted
endpoint residuals over `honestSources`. -/
theorem registerGathers_residual_honest (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak tables records ramAt sources data)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak)
    (coefficients : Fin (ramEndpoints keccak tables low outputs r).length → F128) :
    ((registerGathers sources (ramEndpoints keccak tables low outputs r) coefficients).map
        fun g => g.residual logT data).sum =
      weightedResidual (honestSources keccak records ramAt) data
        (ramEndpoints keccak tables low outputs r) coefficients := by
  rw [registerGathers_residual, weightedResidual_honest keccak tables records ramAt sources data
    named]

end BinaryJoltQed.Piop.Keccak.Link
