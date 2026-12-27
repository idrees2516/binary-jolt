import BinaryJoltQed.Piop.Router.Cycles.Proofs.Join

/-!
# The slot batch's output language at a registration with binary products

The slot batch's output is in its output language when the five native folds are true and the
gather residual is $\alpha$ times the joint gather polynomial at $r_{\mathrm{bit}}$. The epoch-1
proof (`Epoch1.Native.output_of_sums`) reads the second part off the joined member's sum, for the
crossing-only registration. This file states the same step for any registration
(`Join.Registered`): M's coverage gathers, the binary products' gathers, Xbigint's prefix claims,
Keccak's RAM gathers, then the trace and RAM gather of each occupied crossing family, the order in
which Rust appends them
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`).

The epoch-1 proof has four steps: the native member sums give the five folds; the configured
output projects to the prefix output; every registered gather fits the exit shape; and the
joined claim is the residual claim (`Join.join_claim_iff`). Only the third used the crossing-only
registration. Here the crossings' part of it is proved for every registration
(`registered_crossings_fit`), and the gathers of the other providers and of Keccak are a premise
(`registered_fits`): `Join.Registered` does not fix their routes. The first step reads the five
folds from the native routers, which the providers do not change; it is a premise here.

## Main results

* `registered_gathers_eq`: the registered gathers are M's, the binary products', then the rest.
* `registered_fits`: every registered gather fits the families' exit shape once the providers'
  and Keccak's do.
* `registered_fits_of_products`: the same with the binary products' gathers a separate premise.
* `registered_output_of_sums`: true folds, a split into a joined claim equal to its sum, fitting
  gathers and honest port fields give the output language.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Cycles
open Router.Slots.Virtual (RoutedGather VirtualOutput honestPortFields)

variable {bundle : OracleBundle} {logT : ℕ} {families : Join.Families}

/-- **A crossing family's trace gather fits every exit**: its one product goes to the trace. -/
theorem crossingGather_fits (c : Join.CrossingGather bundle) (exit : ExitShape) :
    c.gather.Fits exit := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact True.intro

/-- **A crossing family's RAM gather fits an exit with the memory field**: both of its products
go to the memory target. -/
theorem crossingRam_fits (c : Join.CrossingGather bundle) {exit : ExitShape}
    (memory : exit.memory = true) : c.ram.Fits exit := by
  intro p hp
  simp only [Join.CrossingGather.ram, RoutedGather.ofRam, List.flatMap_cons,
    List.flatMap_nil, Router.Slots.Virtual.OffsetWeight.products, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact memory

/-- The scalar crossing provider's gathers are the occupied families' trace gathers, load first. -/
theorem crossingScalar_gathers (load store : Option (Join.CrossingGather bundle)) :
    (Join.crossingScalar (logT := logT) load store).toList.flatMap Join.Provider.gathers =
      (load.toList ++ store.toList).map Join.CrossingGather.gather := by
  cases load <;> cases store <;> rfl

/-- With an occupied crossing family the families' exit shape has the memory field. -/
theorem registered_memory (r : Join.Registered bundle logT families)
    (occupied : r.crossings ≠ []) :
    families.exitShape.memory = true := by
  have some : (families.load.isSome || families.store.isSome) = true := by
    rw [← r.load_records, ← r.store_records]
    unfold Join.Registered.crossings at occupied
    revert occupied
    cases r.load <;> cases r.store <;> simp
  simp only [Join.Families.exitShape, ExitShape.slots, some, Bool.or_true]

/-- **The crossings' gathers fit the families' exit shape**: each occupied family's trace gather
goes to the trace, and its RAM gather to the memory field, which the occupied family opens. -/
theorem registered_crossings_fit (r : Join.Registered bundle logT families) :
    ∀ g ∈ ((r.scalar.toList.flatMap Join.Provider.gathers).zip r.ram).flatMap
      (fun tm => [tm.1, tm.2]), g.Fits families.exitShape := by
  intro g hg
  obtain ⟨tm, htm, hg⟩ := List.mem_flatMap.mp hg
  have hmem := List.of_mem_zip htm
  have occupied : r.crossings ≠ [] := by
    intro h
    have hr : tm.2 ∈ r.crossings.map Join.CrossingGather.ram := hmem.2
    rw [h] at hr
    exact List.not_mem_nil hr
  rcases List.mem_pair.mp hg with rfl | rfl
  · have ht : tm.1 ∈ r.crossings.map Join.CrossingGather.gather := by
      have h1 := hmem.1
      rwa [Join.Registered.scalar, crossingScalar_gathers] at h1
    obtain ⟨c, -, hc⟩ := List.mem_map.mp ht
    rw [← hc]
    exact crossingGather_fits c _
  · obtain ⟨c, -, hc⟩ := List.mem_map.mp hmem.2
    rw [← hc]
    exact crossingRam_fits c (registered_memory r occupied)

/-- **The registered gathers in Rust's order**: M's coverage gathers, the binary products'
gathers, then Xbigint's, Keccak's and the crossings'.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem registered_gathers_eq (r : Join.Registered bundle logT families) :
    r.gathers = r.integer.toList.flatMap Join.Provider.gathers ++
      r.products.flatMap Join.Provider.gathers ++
      (r.bigint.toList.flatMap Join.Provider.gathers ++ r.hash ++
        ((r.scalar.toList.flatMap Join.Provider.gathers).zip r.ram).flatMap
          fun tm => [tm.1, tm.2]) := by
  simp only [Join.Registered.gathers, List.flatMap_append, List.append_assoc]

/-- **Every registered gather fits the families' exit shape** once the gathers of M, the binary
products, Xbigint and Keccak do: the crossings' gathers always fit
(`registered_crossings_fit`). -/
theorem registered_fits (r : Join.Registered bundle logT families)
    (providers : ∀ g ∈ (r.integer.toList ++ r.products ++ r.bigint.toList).flatMap
      Join.Provider.gathers ++ r.hash, g.Fits families.exitShape) :
    ∀ g ∈ r.gathers, g.Fits families.exitShape := by
  intro g hg
  unfold Join.Registered.gathers at hg
  rcases List.mem_append.mp hg with h | h
  · exact providers g h
  · exact registered_crossings_fit r g h

/-- **Every registered gather fits once the binary products' gathers and those of M, Xbigint
and Keccak do.** The binary products' gathers are split out of `registered_fits`'s premise, so a
registration whose binary products are known gives their fit separately. -/
theorem registered_fits_of_products (r : Join.Registered bundle logT families)
    (products : ∀ g ∈ r.products.flatMap Join.Provider.gathers, g.Fits families.exitShape)
    (others : ∀ g ∈ (r.integer.toList ++ r.bigint.toList).flatMap Join.Provider.gathers ++
      r.hash, g.Fits families.exitShape) :
    ∀ g ∈ r.gathers, g.Fits families.exitShape := by
  refine registered_fits r fun g hg => ?_
  simp only [List.flatMap_append, List.mem_append] at hg others
  rcases hg with (((h | h) | h) | h)
  · exact others g (Or.inl (Or.inl h))
  · exact products g h
  · exact others g (Or.inl (Or.inr h))
  · exact others g (Or.inr h)

/-- **The slot batch's output is true at a registration with binary products.** Let the native
folds of the output be true, let the registration split the output's pending claim into
`joined`, whose claim is its sum over the cycle cube, let every registered gather fit the exit
shape and let the port fields be honest at the prefix point. Then the output is in the slot
batch's output language at the registered gathers: in characteristic two the joined claim is
the gather residual claim (`Join.join_claim_iff`). This is `Epoch1.Native.output_of_sums` without
the crossing-only registration, with the folds and the fit as premises.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace` -/
theorem registered_output_of_sums {domain : Router.Slots.TraceDomain} {exit : ExitShape}
    (r : Join.Registered bundle domain.logT families)
    (routing : Router.Slots.NativeRouting domain bundle) (v : VirtualOutput domain exit)
    (data : bundle.Data) {joined : Join.Joined bundle domain.logT}
    (folds : (v.toOutput, data) ∈ Router.Slots.outputLanguage routing)
    (split : r.ofOutput v = some joined)
    (joint : Join.claimValue joined = Hosted.cubeSum (Join.joinSummand domain.logT joined data))
    (fits : ∀ g ∈ r.gathers, g.Fits exit)
    (ports : v.port = honestPortFields domain.logT r.gathers exit v.alpha v.prefixPoint data) :
    (v, data) ∈ Router.Slots.Virtual.outputLanguage routing r.gathers exit :=
  ⟨folds, (Join.join_claim_iff (fun x => CharTwo.add_self_eq_zero x) r v data split fits
    ports).mp joint⟩

end BinaryJoltQed.Piop.Composition.Full
