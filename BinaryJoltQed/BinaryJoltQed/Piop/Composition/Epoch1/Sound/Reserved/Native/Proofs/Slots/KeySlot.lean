import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Store

/-!
# Key links at the slot point of a cycle source

The key test of the cycle batch compares, at every draw, the record side of each occupied family
with the trace side. Let it hold at every draw. Then the key link holds at every coefficient pair
and record point, at the word point that the slot return fixes. This is the unreserved argument of
`CrossingObligations` for any cycle source, including the reserved one.

## Main results

* `keys_at_slot`: key matching at every draw gives the key links at the slot point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.KeySlot

open Interactive Interaction Verifier Verifier.Transcript
open CrossingRegistration Router.Cycles Reduce.Ports Protocol
open Straddle (Family TableKeyLinkAt)
open NativeObligations (keyLink_of_empty)
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open Integer.Bridge (JoinHost)
open private CrossingObligations.key_draw from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Store
open private Configured.StraddlePlacement.trace_address from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Placement.Agreement

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

/-- **Key matching at every draw gives the key links at the slot point.** Take any cycle
source and any family. Let the key test of the cycle batch hold at every draw, and let the
trace chunks be one-hot. The cycle map `cycles` must agree with the placed key at every
in-range index (`agree`). Then the key link of the family holds at every coefficient pair and
record point, at the word point of the slot return. An empty family links trivially. -/
theorem keys_at_slot {a : Admitted} {o : ConfiguredOracles a}
    {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v} {host : JoinHost a o}
    (src : CycleSource host p) (stmt : host.Statement) (d : o.bundle.Data)
    (matchAll : ∀ draws, src.KeyMatching stmt d draws)
    (cycles : ℕ → Straddle.KeyCycle)
    (agree : ∀ j : Fin (2 ^ a.logT), (Placed.cycle p src.native d j.val).key = cycles j.val)
    (one : ChunksOneHot a.widths (Memory.Read.readFieldTable (src.trace d)))
    (f : Family) (α : Straddle.KeyCoefficients F128)
    (u : Fin (Placed.table p d f).logRecords → F128) :
    TableKeyLinkAt p.frame.logT (Placed.table p d f) cycles α
      (EvalContext.slice (host.native.view stmt).slotPoint 0 6) u := by
  by_cases absent : p.frame.ranks f = 0
  · exact keyLink_of_empty _ (Nat.le_zero.mp ((p.frame.census_live_le_ranks f).trans_eq absent))
      _ _ α _ u
  let g := portGeometry p.frame
  let b := EvalContext.slice (host.native.view stmt).slotPoint 0 6
  let t := Placed.table p d f
  have member : f ∈ occupiedFamilies g :=
    List.mem_filter.mpr ⟨by cases f <;> simp, bne_iff_ne.mpr absent⟩
  have phase : host.phase = keyPhase g :=
    (matchesGeometry_of_families host (geometry := .ofPlaced p.frame) src.families).phase
  obtain ⟨draws, coeff, point⟩ := CrossingObligations.key_draw phase member α u
  have matched := matchAll draws f member
  let vector := List.ofFn draws
  change Straddle.linkTableTarget t (keyCoefficients g vector f) b (keyPoint g vector f) =
    ∑ j : Fin (2 ^ a.logT), Straddle.pushWeight t.records (cubeWeight (keyPoint g vector f)) j.val *
      (keyCoefficients g vector f).combine
        (Tables.fetch a.widths (fieldTable (src.trace d))
          (Memory.Bytecode.straddleRowTable src.native) j)
        (addressValue a.widths b (src.trace d j)) at matched
  rw [coeff, point] at matched
  have valid : t.Valid := ⟨p.frame.census_live_le_ranks f, p.frame.ranks_le_pow f⟩
  unfold TableKeyLinkAt Straddle.KeyLinkAt Straddle.keyCycleSum
  rw [p.trace, ← Fin.sum_univ_eq_sum_range,
    Straddle.keyRecordSum_eq_linkTableTarget t (valid.1.trans valid.2)]
  refine Eq.trans ?_ matched.symm
  have hot : Machine.Run.Hot a.widths (src.trace d) :=
    Constraints.Run.hot_of_embed _ _ (fun _ _ => rfl) one
  have selected : BytecodeRowSelected a.widths (fieldTable (src.trace d)) := by
    intro j
    obtain ⟨bound, fetch⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) a.widths (src.trace d) j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    exact ⟨⟨_, bound⟩, fetch⟩
  have bound : a.logKRam ≤ 61 := by
    have := a.dims.ram.2
    show Tables.logKRam a.widths ≤ 61
    omega
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← agree j]
  unfold Placed.cycle
  simp only [dite_eq_left j.isLt]
  have code := variant_fetch src.native (src.trace d) selected j
    (Memory.Bytecode.straddleTag src.native.configuration)
  have addr := Configured.StraddlePlacement.trace_address (bundle := o.bundle) src.native
    src.trace (fun _ => []) d j b bound
  exact congrArg (Straddle.pushWeight t.records (cubeWeight u) j.val * ·)
    (congrArg₂ α.combine code.symm addr.symm)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.KeySlot
