import BinaryJoltQed.Piop.Composition.Full.Interface.Proof

/-!
# Hosted claims and gathers read through a map of data

After the BitZ front commits the auxiliary payload
(`crates/binary-jolt-verifier/src/bitz/front.rs:439`), the later stages read the host's
committed oracles with the payload beside them. A hosted claim or a gather that the host
registered reads only the host's part. Read through the map that drops the payload, it is the
same claim: it holds on `(b, e)` exactly when it holds on `b`.

Each definition here reads the data through a map `f`; nothing else changes. The map is any
function of the data, such as the first projection of `B.sum E`.

## Main definitions

* `HostedMember.comap`, `HostedClaim.comap`: a hosted member and a hosted claim read through `f`.
* `Product.comap`, `RoutedGather.comap`: a routed product and a gather read through `f`.
* `Provider.comap`: a provider of the cycle join read through `f`.
* `SlotEntry.comap`, `GatherRegistrations.comap`: an add-on's registrations read through `f`.

## Main statements

* `hostedClaimHolds_comap`, `gatherHolds_comap`: the claim read through `f` holds on `d` exactly
  when the claim holds on `f d`.
* `hostedClaimHolds_comap_fst`, `gatherHolds_comap_fst`: the same at the first projection.
-/

namespace BinaryJoltQed.Piop

open Interactive

variable {O O' : OracleBundle}

namespace Hosted

/-- **A hosted member read through the map `f`.** Its summand and honest outputs read `f` of the
data; its shape and terminal check are unchanged. -/
def HostedMember.comap {shape : MemberShape} (f : O'.Data → O.Data)
    (m : HostedMember O shape) : HostedMember O' shape where
  summand d := m.summand (f d)
  degreeOf_summand_le d := m.degreeOf_summand_le (f d)
  outputs d := m.outputs (f d)
  expectedFinalClaim := m.expectedFinalClaim

end Hosted

namespace Reduce.Ports

/-- **A hosted claim read through the map `f`**, with the same shape and target. -/
def HostedClaim.comap (f : O'.Data → O.Data) (c : HostedClaim O) : HostedClaim O' :=
  ⟨c.shape, c.member.comap f, c.target⟩

end Reduce.Ports

namespace Router.Slots.Virtual

/-- **A routed product read through the map `f`.** Its source reads `f` of the data. -/
def Product.comap (f : O'.Data → O.Data) (p : Product O) : Product O' :=
  { p with source := fun d => p.source (f d) }

/-- **A gather read through the map `f`**, with the same share. -/
def RoutedGather.comap (f : O'.Data → O.Data) (g : RoutedGather O) : RoutedGather O' :=
  ⟨g.value, g.products.map (Product.comap f)⟩

/-- The residual of a gather read through `f` is the residual of the gather at `f` of the data. -/
theorem RoutedGather.residual_comap (logT : ℕ) (f : O'.Data → O.Data) (g : RoutedGather O)
    (d : O'.Data) : (g.comap f).residual logT d = g.residual logT (f d) := by
  rw [RoutedGather.residual, RoutedGather.residual, RoutedGather.comap, List.map_map]
  rfl

end Router.Slots.Virtual

namespace Router.Cycles.Join

open Slots.Virtual (Product RoutedGather)

/-- The trace products of a gather read through `f` are its trace products, read through `f`. -/
theorem traceProducts_comap (f : O'.Data → O.Data) (g : RoutedGather O) :
    traceProducts (g.comap f) = (traceProducts g).map (Product.comap f) := by
  rw [traceProducts, traceProducts, RoutedGather.comap, List.filter_map]
  rfl

/-- The trace products of gathers read through `f`, gather after gather. -/
theorem flatMap_traceProducts_comap (f : O'.Data → O.Data) :
    ∀ gs : List (RoutedGather O), (gs.map (RoutedGather.comap f)).flatMap traceProducts =
      (gs.flatMap traceProducts).map (Product.comap f)
  | [] => rfl
  | g :: gs => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      traceProducts_comap, flatMap_traceProducts_comap f gs]

/-- **A provider of the join read through the map `f`.** Its gathers and trailing values read `f`
of the data; its kind and the source values of its trace products are unchanged. -/
def Provider.comap {logT : ℕ} (f : O'.Data → O.Data) (pr : Provider O logT) :
    Provider O' logT where
  kind := pr.kind
  gathers := pr.gathers.map (RoutedGather.comap f)
  reads d := pr.reads (f d)
  sourceValue rbit opens trailing i := pr.sourceValue rbit opens trailing
    (Fin.cast (by rw [flatMap_traceProducts_comap, List.length_map]) i)
  onCycles p mem := by
    rw [flatMap_traceProducts_comap] at mem
    obtain ⟨p₀, mem₀, rfl⟩ := List.mem_map.1 mem
    exact pr.onCycles p₀ mem₀

end Router.Cycles.Join

namespace Composition.Full

open Reduce.Ports (HostedClaim)
open Router.Slots.Virtual (RoutedGather)
open Router.Cycles.Join (Provider)

/-- **A slot entry read through the map `f`**, with the same provider flag. -/
def SlotEntry.comap (f : O'.Data → O.Data) (s : SlotEntry O) : SlotEntry O' :=
  ⟨s.gather.comap f, s.provided⟩

/-- **An add-on's gather registrations read through the map `f`.** The slots and the providers
keep their order, so the provided gathers are still the providers' gathers. -/
def GatherRegistrations.comap {logT : ℕ} (f : O'.Data → O.Data)
    (r : GatherRegistrations O logT) : GatherRegistrations O' logT where
  slots := r.slots.map (SlotEntry.comap f)
  providers := r.providers.map (Provider.comap f)
  provided_eq := by
    have h := congrArg (List.map (RoutedGather.comap f)) r.provided_eq
    rw [List.map_map, List.map_flatMap] at h
    rw [List.filter_map, List.map_map, List.flatMap_map]
    exact h

/-- **A hosted claim read through `f` holds on `d` exactly when the claim holds on `f d`.**
`crates/binary-jolt-verifier/src/stages/engine.rs::Hosted` -/
theorem hostedClaimHolds_comap (f : O'.Data → O.Data) (c : HostedClaim O) (d : O'.Data) :
    HostedClaimHolds (c.comap f) d ↔ HostedClaimHolds c (f d) :=
  Iff.rfl

/-- **A gather read through `f` holds on `d` exactly when the gather holds on `f d`.**
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceGather` -/
theorem gatherHolds_comap (logT : ℕ) (f : O'.Data → O.Data) (g : RoutedGather O)
    (d : O'.Data) : GatherHolds logT (g.comap f) d ↔ GatherHolds logT g (f d) := by
  rw [GatherHolds, GatherHolds, RoutedGather.residual_comap]

/-- **A hosted claim of the host holds beside the payload exactly when it holds on the host.** -/
theorem hostedClaimHolds_comap_fst {E : OracleBundle} (c : HostedClaim O) (b : O.Data)
    (e : E.Data) : HostedClaimHolds (c.comap (O' := O.sum E) Prod.fst) (b, e) ↔
      HostedClaimHolds c b :=
  Iff.rfl

/-- **A gather of the host holds beside the payload exactly when it holds on the host.** -/
theorem gatherHolds_comap_fst {E : OracleBundle} (logT : ℕ) (g : RoutedGather O) (b : O.Data)
    (e : E.Data) : GatherHolds logT (g.comap (O' := O.sum E) Prod.fst) (b, e) ↔
      GatherHolds logT g b :=
  gatherHolds_comap (O' := O.sum E) logT Prod.fst g (b, e)

end Composition.Full

end BinaryJoltQed.Piop
