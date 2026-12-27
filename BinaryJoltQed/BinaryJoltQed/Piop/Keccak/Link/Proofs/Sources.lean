import BinaryJoltQed.Piop.Keccak.Link.Sources
import BinaryJoltQed.Piop.Keccak.Link.Proofs.Ram

/-!
# The honest Keccak RAM sources name the port words

The soundness statements of the two Keccak RAM gathers assume `SourcesName`: the RAM sources
hold the records' port words, read in the RAM at each record's cycle. This module shows the
honest prover's sources meet that premise for every record list and RAM history. So the
completeness of the gathers needs no premise about the sources.

## Main statements

* `honestSources_name`: the honest sources name the port words.
* `registerGathers_honest`: with the honest sources and honest targets, the two gathers'
  residuals sum to zero.
* `registerGathers_honest_each`: under the same premises, each gather's residual is zero.
* `honestSources_absorbTwice`: the premise holds when one sponge absorbs twice into the same
  words, although the two records then read different old words.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RamSources)

variable {bundle : Interactive.OracleBundle}

/-- **The honest sources name the records' port words.** For any records and any RAM history
`ramAt`, the honest tables meet `SourcesName`. Each record reads the RAM before its own cycle.
Its output words are its old words XOR its own increments. The tables' live counts play no
role. -/
theorem honestSources_name (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data) :
    SourcesName keccak tables records ramAt (honestSources keccak records ramAt) data where
  old c entry hentry lane hlane r _ b _ := honestSources_old keccak records ramAt data c entry.1
    lane r b (hlane.trans_le (inputPorts_words_le _ entry hentry))
  new c lane hlane r _ b _ := honestSources_new keccak records ramAt data c lane r b hlane

/-- **Completeness of the Keccak RAM gathers, summed.** Take the honest sources of any records and
RAM history. Suppose each input target, plus its constants, equals the records' input port words
at its opening point. Suppose each output endpoint's value equals the written words at its
point. Then, for every choice of coefficients, the residuals of the two gathers sum to zero.
`registerGathers_honest_each` gives each gather's residual zero on its own.

The three target premises are what the honest GKR outputs and the routing give. The premise on
live counts says each table fits its record space. -/
theorem registerGathers_honest (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data)
    (live : ∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak)
    (coefficients : Fin (ramEndpoints keccak tables low outputs r).length → F128)
    (middle : inputValue keccak tables records ramAt r.middle =
      r.middleTarget + ∑ c, inputConstants keccak r.middle outputs.flags c)
    (input : inputValue keccak tables records ramAt r.inputs =
      r.inputTarget + ∑ c, inputConstants keccak r.inputs
        (fun c => if cornerPartition keccak c = .short then r.shortFlags else 0) c)
    (output : ∀ c, outputValue keccak tables records ramAt low r.output c =
      (outputEndpoint keccak tables low outputs r.output c).value) :
    ((registerGathers (honestSources keccak records ramAt)
        (ramEndpoints keccak tables low outputs r) coefficients).map fun g => g.residual logT data).sum =
      0 := by
  have named := honestSources_name (bundle := bundle) keccak tables records ramAt data
  refine registerGathers_closed logT _ _ coefficients data fun e he => ?_
  simp only [ramEndpoints, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_finRange, true_and] at he
  rcases he with rfl | rfl | ⟨c, rfl⟩
  · rw [inputEndpoint_residual keccak tables records ramAt _ data named live, middle, sub_self]
  · rw [inputEndpoint_residual keccak tables records ramAt _ data named live, input, sub_self]
  · rw [outputEndpoint_residual keccak tables records ramAt _ data named live, output c,
      sub_self]

/-- **One sponge absorbing twice.** Take two records of corner `c` with the same flavour and the
same port addresses, as two absorbs into one state. Suppose bit `b` of the port word differs
between the RAM before the first cycle and the RAM before the second. The honest sources still
meet `SourcesName`, and their old tables differ at the two records.

A premise with one RAM for every record could not hold here. In one RAM the two records name
the same word, so its old tables would agree at the two records. -/
theorem honestSources_absorbTwice (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data) (c : Fin keccak.partitions.length)
    (r r' port lane b : ℕ) (hlane : lane < writerWords (cornerPartition keccak c))
    (flavour : (records c r).flavour? (partitionSponge (cornerPartition keccak c)) =
      (records c r').flavour? (partitionSponge (cornerPartition keccak c)))
    (bases : (records c r).bases = (records c r').bases)
    (changed : (portWordAt (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle)
        port lane).getLsbD b ≠
      (portWordAt (cornerPartition keccak c) (records c r') (ramAt (records c r').cycle)
        port lane).getLsbD b) :
    SourcesName keccak tables records ramAt (honestSources keccak records ramAt) data ∧
      (honestSources (bundle := bundle) keccak records ramAt).old data c.val
          (weightOffset (writerWords (cornerPartition keccak c)) port lane) r b ≠
        (honestSources (bundle := bundle) keccak records ramAt).old data c.val
          (weightOffset (writerWords (cornerPartition keccak c)) port lane) r' b ∧
      ∀ ram : Ports.Ram, portWordAt (cornerPartition keccak c) (records c r) ram port lane =
        portWordAt (cornerPartition keccak c) (records c r') ram port lane := by
  refine ⟨honestSources_name keccak tables records ramAt data, ?_, fun ram => ?_⟩
  · rw [honestSources_old keccak records ramAt data c port lane r b hlane,
      honestSources_old keccak records ramAt data c port lane r' b hlane]
    unfold bitOf
    revert changed
    cases (portWordAt (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle)
        port lane).getLsbD b <;>
      cases (portWordAt (cornerPartition keccak c) (records c r') (ramAt (records c r').cycle)
        port lane).getLsbD b <;> simp
  · unfold portWordAt portWord
    rw [flavour, bases]

/-- **Each gather closes when every endpoint closes.** A gather's residual is a weighted sum of
its side's endpoint residuals. So it is zero when each endpoint's residual is zero. -/
theorem registerGathers_each_closed (logT : ℕ) (sources : RamSources bundle)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128)
    (data : bundle.Data) (closed : ∀ e ∈ endpoints, e.residual sources data = 0) :
    ∀ g ∈ registerGathers sources endpoints coefficients, g.residual logT data = 0 := by
  intro g hg
  simp only [registerGathers, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
  · rw [residual_sideGather]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨⟨k, e⟩, hce, rfl⟩ := List.mem_map.1 hx
    have hzip := (List.mem_filter.1 hce).1
    rw [coefficientPairs_eq_zip] at hzip
    rw [closed e (List.of_mem_zip hzip).2, mul_zero]

/-- **Completeness of the Keccak RAM gathers, one gather at a time.** Under the premises of
`registerGathers_honest`, the pre-state gather and the post-state gather each have residual
zero, for every choice of coefficients. -/
theorem registerGathers_honest_each (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data)
    (live : ∀ c, (tables c).live ≤ 2 ^ (tables c).logRecords)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak)
    (coefficients : Fin (ramEndpoints keccak tables low outputs r).length → F128)
    (middle : inputValue keccak tables records ramAt r.middle =
      r.middleTarget + ∑ c, inputConstants keccak r.middle outputs.flags c)
    (input : inputValue keccak tables records ramAt r.inputs =
      r.inputTarget + ∑ c, inputConstants keccak r.inputs
        (fun c => if cornerPartition keccak c = .short then r.shortFlags else 0) c)
    (output : ∀ c, outputValue keccak tables records ramAt low r.output c =
      (outputEndpoint keccak tables low outputs r.output c).value) :
    ∀ g ∈ registerGathers (honestSources keccak records ramAt)
        (ramEndpoints keccak tables low outputs r) coefficients, g.residual logT data = 0 := by
  have named := honestSources_name (bundle := bundle) keccak tables records ramAt data
  refine registerGathers_each_closed logT _ _ coefficients data fun e he => ?_
  simp only [ramEndpoints, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_finRange, true_and] at he
  rcases he with rfl | rfl | ⟨c, rfl⟩
  · rw [inputEndpoint_residual keccak tables records ramAt _ data named live, middle, sub_self]
  · rw [inputEndpoint_residual keccak tables records ramAt _ data named live, input, sub_self]
  · rw [outputEndpoint_residual keccak tables records ramAt _ data named live, output c,
      sub_self]

end BinaryJoltQed.Piop.Keccak.Link
