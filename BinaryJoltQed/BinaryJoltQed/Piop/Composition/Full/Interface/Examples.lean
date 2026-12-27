import BinaryJoltQed.Piop.Composition.Full.Interface.Proof
import BinaryJoltQed.Piop.Composition.Full.Sound.Proofs.BlockChain

/-!
# The add-on interface at work

This file shows the interface on three small cases.

* **The add-on that adds nothing.** Its identities are its own step obligation, and it fills
  no slot. Its replay and disabled obligations are immediate, and the ledger prices its empty
  exchanges. It is the simplest value of each structure.
* **A mixed configuration.** M, Zbc, Xbigint and Xkeccak register gathers once. Both stages
  read them from that one list, in its order.
* **A list of add-ons.** Their advice terms add up, and their members, gathers, providers,
  claims, port families and ledger rows are listed one add-on after another. Their soundness
  blocks extend a chain of core blocks. When each premise follows from the claims before it,
  one certificate covers the core claims and every add-on's identities. When the list covers
  every enabled add-on, those claims give a witness of the full relation.

## Main definitions

* `directSemantics`, `emptyContents`, `emptySlots`: the add-on that adds nothing.
* `ExchangeResults`: the results of one add-on's four exchanges.
* `combinedAdviceCount` and the `combined` lists: the contributions of a list of add-ons.
* `mixedOrder`: the gather registrations of a mixed configuration, in Rust's order.
* `crossingsOrder`: the gather registrations of two occupied crossings, interleaved.
* `EventsAssemble`: the add-ons' ledger rows are the rows the host reserves.
* `ProvedExtension`: an add-on with its proofs.
* `PremisesFollow`: each add-on's premise follows from the claims before it.

## Main results

* `emptyContents_empty`, `emptyContents_prices`, `honestAddonPasses_emptySlots`: the add-on that
  adds nothing fills nothing, is priced, and passes on an honest run when its identities hold.
* `mixed_registeredGathers`, `mixed_registeredProviders`, `mixed_freeGathers`,
  `mixed_gathers_ordered`, `mixed_gathers_perm`: in the mixed configuration both stages read
  one order, and no gather is read twice.
* `crossings_registeredGathers`, `crossings_providers`: with two occupied crossings, the slot
  list interleaves trace and RAM gathers, and one provider reads both trace gathers.
* `combinedAdviceCount_of_disabled`: disabled add-ons add nothing to the advice sum.
* `combinedAdviceCount_eq_coverage`: the advice sum is the sum of live-record evaluations.
* `chain_of_premisesFollow`: the add-ons' blocks extend a chain of core blocks.
* `certify_all`: one certificate covers the core claims and every add-on's identities.
* `extracts_of_identities`: the core identities and the identities of a list that covers every
  enabled add-on make the decoded witness a witness of the relation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Spec.Full.Epoch1 (Shape HaltingRun)
open Schedule (Addon)
open Reduce.Ports (HostedClaim)
open Router.Slots.Virtual (RoutedGather)
open Router.Cycles.Join (Provider)
open Verifier.Transcript (F128)

section Empty

variable (H : HostObjects)

/-- **The meaning of the add-on that adds nothing**, for the add-on `a`. Its identities are its
own step obligation where it is enabled. Replay is then immediate. A real add-on instead proves
replay from identities that its checks can test. -/
def directSemantics (a : Addon) : ExtensionSemantics H where
  addon := a
  Identities s i d :=
    a.enabled s.configuration = true →
      AddonStepValid H.sup a (H.semantic s i d) (H.decodeRun s i d)
  identities_of_disabled _ _ _ off on := absurd (off.symm.trans on) Bool.false_ne_true
  replay _ on _ _ _ h := h on

/-- **The contents of the add-on that adds nothing.** Every exchange has the empty spec and
returns `()` with the transcript it received. Every list is empty, and the advice term is
zero. -/
def emptyContents : SlotContents H where
  spec _ _ := OracleProtocolSpec.done
  specUniform _ _ := inferInstance
  Early _ := Unit
  beforeOuter _ _ t _ := .skip ((), t)
  outerMembers _ _ _ _ := []
  Registered _ := Unit
  beforeSlots _ _ _ t _ := .skip ((), t)
  closingDraw _ _ := none
  registrations _ _ _ _ := .nil
  adviceCount _ _ _ _ := 0
  portIds _ := []
  Certified _ := Unit
  afterCycles _ _ _ _ t _ := .skip ((), t)
  cycleExports _ _ := []
  Recorded _ := Unit
  beforeBytecode _ _ _ _ _ t _ := .skip ((), t)
  portAddresses _ _ := []
  bytecodeMembers _ _ _ _ _ _ _ := []
  cycleClaims _ _ _ _ _ _ _ := []
  events _ _ := []

/-- **The add-on that adds nothing fills nothing**, at every shape. -/
theorem emptyContents_empty (s : Shape) : EmptySlots (emptyContents H) s where
  spec _ := rfl
  beforeOuter _ t _ := StageExchange.skip_skipsAt () t
  outerMembers _ _ _ := rfl
  beforeSlots _ _ t _ := StageExchange.skip_skipsAt () t
  closingDraw _ := rfl
  registrations _ _ _ := rfl
  adviceCount _ _ _ := rfl
  portIds := rfl
  afterCycles _ _ _ t _ := StageExchange.skip_skipsAt () t
  cycleExports _ := rfl
  beforeBytecode _ _ _ _ t _ := StageExchange.skip_skipsAt () t
  portAddresses _ := rfl
  bytecodeMembers _ _ _ _ _ _ := rfl
  cycleClaims _ _ _ _ _ _ := rfl
  events _ := rfl

/-- **The add-on that adds nothing**, as the verifier sees it. -/
def emptySlots (a : Addon) : ExtensionSlots H where
  semantics := directSemantics H a
  contents := emptyContents H
  disabled_empty s _ := emptyContents_empty H s

end Empty

section EmptyProof

variable (H : Host)

/-- **The ledger prices the empty exchanges.** Each has no challenge and no rows, and each is
the empty one. -/
theorem emptyContents_prices (a : Addon) (s : Shape) :
    AddonPricesMatch H a (emptyContents H.toHostObjects) s :=
  fun p => ⟨⟨fun _ => ⟨pricedBy_done _, fun _ => rfl⟩,
    fun _ => (emptyContents_empty H.toHostObjects s).skips p⟩, fun _ _ => rfl⟩

/-- **The add-on that adds nothing passes on an honest run** when its identities hold on the
honest commitment. Every exchange is empty and every list is empty. -/
theorem honestAddonPasses_emptySlots (a : Addon) (s : Shape) (x : H.Input s)
    (w : H.Witness s) (h : (directSemantics H.toHostObjects a).Identities s x.1 (H.commit s x w)) :
    HonestAddonPasses H (emptySlots H.toHostObjects a) s x w := by
  -- The slice's add-on is `emptySlots` only up to the equation `same`, so generalize it first.
  have every : ∀ (e : ExtensionSlots H.toHostObjects), e = emptySlots H.toHostObjects a →
      ∀ y : AddonSlice H e s x w, y.Accepts ∧ y.ClaimsHold := by
    rintro e rfl y
    -- Rewriting `s.core.logT` to `s.logT` would change the type of the providers, so `simp`
    -- could no longer empty their list.
    exact ⟨by simp [AddonSlice.Accepts, emptySlots, emptyContents, StageExchange.skip_completes],
      by simp [AddonSlice.ClaimsHold, emptySlots, emptyContents, SlotContents.slotGathers,
        registeredGathers, GatherRegistrations.nil, -Spec.Full.Epoch1.Shape.core_logT]⟩
  exact ⟨h, fun exts _ g k same _ => every (exts k) same (g.slice k)⟩

end EmptyProof

section Assembly

variable {H : HostObjects} {s : Shape}

/-- **The results of one add-on's four exchanges** at the shape `s`. Later slots read them. -/
structure ExchangeResults (e : ExtensionSlots H) (s : Shape) where
  /-- The result of the exchange before `spartan.outer`. -/
  early : e.contents.Early s
  /-- The result of the exchange before `router.slots`. -/
  registered : e.contents.Registered s
  /-- The result of the exchange after `router.cycles`. -/
  certified : e.contents.Certified s
  /-- The result of the exchange before `memory.bytecode`. -/
  recorded : e.contents.Recorded s

/-- An add-on together with the results of its exchanges at the shape `s`. -/
abbrev AddonRun (H : HostObjects) (s : Shape) : Type 1 :=
  Σ e : ExtensionSlots H, ExchangeResults e s

/-- **The combined advice term**: the sum of every add-on's term at the cycle point `r`. The
coverage check of `router.cycles` compares it with the opening of `Advice` at `r`.
`stages/router/cycles/ports/coverage.rs::check_port_advice_coverage` -/
def combinedAdviceCount (exts : List (ExtensionSlots H)) (i : H.Instance s)
    (d : (H.Bundle s).Data) (r : Fin s.core.logT → F128) : F128 :=
  (exts.map fun e => e.contents.adviceCount s i d r).sum

/-- The combined port families, one add-on after another. -/
def combinedPortIds (exts : List (ExtensionSlots H)) (s : Shape) : List Ports.PortId :=
  exts.flatMap fun e => e.contents.portIds s

/-- The combined members of `spartan.outer`, one add-on after another. -/
def combinedOuterMembers (runs : List (AddonRun H s)) (i : H.Instance s) (v : H.Draws s .outer) :
    List (HostedClaim (H.Bundle s)) :=
  runs.flatMap fun x => x.1.contents.outerMembers s i x.2.early v

/-- The combined gathers of `router.slots`. Pass the add-ons in the order of `router.slots`. -/
def combinedSlotGathers (runs : List (AddonRun H s)) (i : H.Instance s) :
    List (RoutedGather (H.Bundle s)) :=
  runs.flatMap fun x => x.1.contents.slotGathers s i x.2.early x.2.registered

/-- The combined providers of `router.cycles`. Pass the add-ons in the order of
`router.slots`. Rust joins the providers in that same order. -/
def combinedProviders (runs : List (AddonRun H s)) (i : H.Instance s) :
    List (Provider (H.Bundle s) s.core.logT) :=
  runs.flatMap fun x => x.1.contents.cycleProviders s i x.2.early x.2.registered

/-- The combined members of `memory.bytecode`. -/
def combinedBytecodeMembers (runs : List (AddonRun H s)) (i : H.Instance s)
    (v : H.Draws s .bytecode) : List (HostedClaim (H.Bundle s)) :=
  runs.flatMap fun x => x.1.contents.bytecodeMembers s i x.2.early x.2.registered
    x.2.certified x.2.recorded v

/-- The combined tensor claims of `reduce.cycles`. -/
def combinedCycleClaims (runs : List (AddonRun H s)) (i : H.Instance s) (v : H.Draws s .reduce) :
    List (Reduce.Cycles.TensorClaim (H.table s)) :=
  runs.flatMap fun x => x.1.contents.cycleClaims s i x.2.early x.2.registered
    x.2.certified x.2.recorded v

/-- **Disabled add-ons add nothing to the advice sum.** If every add-on of the list is off at
`s`, the combined term is zero. -/
theorem combinedAdviceCount_of_disabled (exts : List (ExtensionSlots H))
    (off : ∀ e ∈ exts, e.semantics.enabled s.configuration = false) (i : H.Instance s)
    (d : (H.Bundle s).Data) (r : Fin s.core.logT → F128) :
    combinedAdviceCount exts i d r = 0 := by
  unfold combinedAdviceCount
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact (e.disabled_empty s (off e he)).adviceCount i d r

/-- **The add-ons close the relation.** Take a list of add-ons that covers every add-on enabled at
`s`. When the core identities and every listed add-on's identities hold on the statement `i`
and the data `d`, the decoded witness witnesses the relation. Its input is `i` with the input
oracle's data of `d`. Each add-on's replay gives its steps, and the host's `extracts` law does
the rest. -/
theorem extracts_of_identities (l : List (ExtensionSlots H)) (i : H.Instance s)
    (d : (H.Bundle s).Data)
    (covers : ∀ a : Addon, a.enabled s.configuration = true → ∃ e ∈ l, e.semantics.addon = a)
    (core : H.CoreIdentities s i d) (ids : ∀ e ∈ l, e.semantics.Identities s i d) :
    H.Holds s (i, H.inputData s d) (H.decodeWitness s i d) :=
  H.extracts s i d core fun a on => by
    obtain ⟨e, he, rfl⟩ := covers a on
    exact e.semantics.replay s on i d core (ids e he)

end Assembly

section Mixed

/-! ### A mixed configuration

M, Zbc, Xbigint and Xkeccak are on. M, Zbc and Xbigint each register one provider with its
gathers. Xkeccak registers two RAM gathers that no provider reads. Both stages read the
add-ons in one order: M, Zbc, Xbigint, then Xkeccak. `router.slots` reads every gather in that
order. `router.cycles` joins the three providers in the same order. Each gather is read exactly
once. -/

variable {O : OracleBundle} {logT : ℕ} (m zbc bigint : Provider O logT)
  (ram₁ ram₂ : RoutedGather O)

/-- **The registrations of the mixed configuration**, in the order Rust registers them. Both
stages read this one value. `router.slots` reads its gathers, and `router.cycles` its providers.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` and
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def mixedOrder : GatherRegistrations O logT :=
  .provider m ++ .provider zbc ++ .provider bigint ++ .free ram₁ ++ .free ram₂

/-- **`router.slots` reads every gather once, in Rust's order.** M's gathers come first, then
Zbc's, then Xbigint's, then the two Keccak gathers. -/
theorem mixed_registeredGathers :
    registeredGathers (mixedOrder m zbc bigint ram₁ ram₂) =
      m.gathers ++ (zbc.gathers ++ (bigint.gathers ++ [ram₁, ram₂])) := by
  simp [mixedOrder, registeredGathers, GatherRegistrations.provider, GatherRegistrations.free,
    Function.comp_def]

/-- **`router.cycles` joins the three providers in Rust's order**: M, Zbc, then Xbigint.
Xkeccak adds no provider. -/
theorem mixed_registeredProviders :
    registeredProviders (mixedOrder m zbc bigint ram₁ ram₂) = [m, zbc, bigint] := by
  simp [mixedOrder, registeredProviders, GatherRegistrations.provider, GatherRegistrations.free]

/-- **The Keccak gathers are the only free gathers.** -/
theorem mixed_freeGathers : freeGathers (mixedOrder m zbc bigint ram₁ ram₂) = [ram₁, ram₂] := by
  simp [mixedOrder, freeGathers, GatherRegistrations.provider, GatherRegistrations.free,
    List.filter_map, Function.comp_def]

/-- **The two stages agree in order.** The gathers of `router.slots` are the providers' gathers,
in the order `router.cycles` joins the providers, then the Keccak gathers. -/
theorem mixed_gathers_ordered :
    registeredGathers (mixedOrder m zbc bigint ram₁ ram₂) =
      (registeredProviders (mixedOrder m zbc bigint ram₁ ram₂)).flatMap (·.gathers) ++
        freeGathers (mixedOrder m zbc bigint ram₁ ram₂) := by
  rw [mixed_registeredGathers, mixed_registeredProviders, mixed_freeGathers]
  simp

/-- **No gather of the mixed configuration is read twice.** The gathers of `router.slots` are
the Keccak gathers and the gathers of the providers of `router.cycles`, each once. -/
theorem mixed_gathers_perm :
    (registeredGathers (mixedOrder m zbc bigint ram₁ ram₂)).Perm
      ([ram₁, ram₂] ++ (registeredProviders (mixedOrder m zbc bigint ram₁ ram₂)).flatMap
        (·.gathers)) := by
  rw [mixed_gathers_ordered, mixed_freeGathers]
  exact List.perm_append_comm

/-! ### Both crossings occupied

Zicclsm has a load and a store crossing. Rust registers, per crossing, its trace gather and then
its RAM gather. One scalar provider reads both trace gathers. So that provider's gathers are not
adjacent in the slot list. -/

variable (scalar : Provider O logT) (loadTrace loadRam storeTrace storeRam : RoutedGather O)

/-- **The registrations of two occupied crossings.** The slot list is the load trace gather, the
load RAM gather, the store trace gather, then the store RAM gather. The scalar provider reads
the two trace gathers, as its gathers say.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` and
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def crossingsOrder (traces : scalar.gathers = [loadTrace, storeTrace]) :
    GatherRegistrations O logT where
  slots := [⟨loadTrace, true⟩, ⟨loadRam, false⟩, ⟨storeTrace, true⟩, ⟨storeRam, false⟩]
  providers := [scalar]
  provided_eq := by simp [traces]

/-- **`router.slots` reads the two crossings' gathers interleaved**, as Rust registers them. -/
theorem crossings_registeredGathers (traces : scalar.gathers = [loadTrace, storeTrace]) :
    registeredGathers (crossingsOrder scalar loadTrace loadRam storeTrace storeRam traces) =
      [loadTrace, loadRam, storeTrace, storeRam] :=
  rfl

/-- **`router.cycles` reads the one scalar provider**, and the two RAM gathers are free. -/
theorem crossings_providers (traces : scalar.gathers = [loadTrace, storeTrace]) :
    registeredProviders (crossingsOrder scalar loadTrace loadRam storeTrace storeRam traces) =
        [scalar] ∧
      freeGathers (crossingsOrder scalar loadTrace loadRam storeTrace storeRam traces) =
        [loadRam, storeRam] :=
  ⟨rfl, rfl⟩

end Mixed

section Chain

variable {H : Host} {s : Shape}

/-- **The add-ons' ledger rows are the rows the host reserves.** At each exchange position, the
rows of the add-ons whose entry runs at the anchor, one add-on after another, are the host's
reserved rows. This places each such add-on's draws at its own positions of the ledger. The
entries of M and Zicclsm run in host stages (`Schedule.Addon.hostedAt`), so they are left out. -/
def EventsAssemble (exts : List (ExtensionSlots H.toHostObjects)) (s : Shape) : Prop :=
  ∀ p, (exts.filter fun e => !e.semantics.addon.hostedAt p).flatMap
    (fun e => e.contents.events s p) = H.slotEvents s p

/-- **An add-on with its proofs**, for the shapes that `support` covers. -/
structure ProvedExtension (H : Host) (support : SupportFlags) where
  /-- The add-on. -/
  slots : ExtensionSlots H.toHostObjects
  /-- Its soundness, completeness and ledger proofs. -/
  proof : ExtensionProof H slots support

variable {support : SupportFlags}

/-- **The advice sum is the sum of live-record evaluations.** Each add-on's term is its
live-record evaluation, by its `advice` law. -/
theorem combinedAdviceCount_eq_coverage (hs : SupportedShape support s)
    (l : List (ProvedExtension H support)) (i : H.Instance s) (d : (H.Bundle s).Data)
    (r : Fin s.core.logT → F128) :
    combinedAdviceCount (l.map (·.slots)) i d r =
      (l.map fun p => H.coverageTerm s i d p.slots.semantics.addon r).sum := by
  unfold combinedAdviceCount
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => p.proof.advice s hs i d r)

/-- The soundness blocks of a list of proved add-ons at a supported shape, in list order. -/
def blocksOf (bound : Integer.PublishedPrimeCountBound) (hs : SupportedShape support s)
    (l : List (ProvedExtension H support)) : List (H.Block s) :=
  l.map fun p => p.proof.block bound s hs

/-- **Each premise follows from the claims before it.** Split the list at any add-on `p`. The
claims of the core blocks `base` and the identities of the add-ons before `p` imply the premise
of `p`. -/
def PremisesFollow (s : Shape) (base : List (H.Block s)) (l : List (ProvedExtension H support)) :
    Prop :=
  ∀ pre p post, l = pre ++ p :: post → ∀ i d, AllHold base i d →
    (∀ q ∈ pre, q.slots.semantics.Identities s i d) → p.proof.premise s i d

/-- **Premises that follow from the lower identities follow from the claims before them.** It asks
two things. The core blocks certify the core identities. Each premise follows from the core
identities and the identities of the add-ons before it. -/
theorem premisesFollow_of_lower (base : List (H.Block s)) (l : List (ProvedExtension H support))
    (core : ∀ i d, AllHold base i d → H.CoreIdentities s i d)
    (lower : ∀ pre p post, l = pre ++ p :: post → ∀ i d,
      LowerTierIdentities H.toHostObjects (pre.map (·.slots)) s i d → p.proof.premise s i d) :
    PremisesFollow s base l := by
  intro pre p post split i d hbase hpre
  refine lower pre p post split i d ⟨core i d hbase, ?_⟩
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
  exact hpre q hq

/-- The claims of a concatenation hold when the claims of both parts hold. -/
private theorem allHold_append (a b : List (H.Block s)) (i : H.Instance s)
    (d : (H.Bundle s).Data) : AllHold (a ++ b) i d ↔ AllHold a i d ∧ AllHold b i d := by
  simp only [AllHold, List.mem_append, or_imp, forall_and]

/-- The claims of the add-ons' blocks are their identities. -/
private theorem allHold_blocksOf (bound : Integer.PublishedPrimeCountBound)
    (hs : SupportedShape support s) (l : List (ProvedExtension H support)) (i : H.Instance s)
    (d : (H.Bundle s).Data) :
    AllHold (blocksOf bound hs l) i d ↔ ∀ q ∈ l, q.slots.semantics.Identities s i d := by
  simp only [AllHold, blocksOf, List.forall_mem_map, ExtensionProof.block]

/-- **The add-ons' blocks extend a chain of core blocks.** Suppose the core blocks form a chain.
Suppose each premise follows from the claims before it. Then the add-ons' blocks continue the
chain. -/
theorem chain_of_premisesFollow (bound : Integer.PublishedPrimeCountBound)
    (hs : SupportedShape support s) (base : List (H.Block s)) (hbase : BlockChain base)
    (l : List (ProvedExtension H support)) (follow : PremisesFollow s base l) :
    BlockChain (base ++ blocksOf bound hs l) := by
  induction l using List.reverseRecOn with
  | nil => simpa [blocksOf] using hbase
  | append_singleton l p ih =>
    have earlier : PremisesFollow s base l := fun pre q post split =>
      follow pre q (post ++ [p]) (by simp [split])
    rw [blocksOf, List.map_append, ← blocksOf, List.map_singleton, ← List.append_assoc]
    refine BlockChain.snoc _ (ih earlier) fun i d h => ?_
    rw [allHold_append, allHold_blocksOf] at h
    exact follow l p [] rfl i d h.1 h.2

/-- **One certificate for the core claims and every add-on's identities.** Take data on which a core
claim or an add-on's identity fails. The verifier after the commitments rejects it, except
after a bad challenge. It uses `BlockChain.certify`. -/
theorem certify_all (bound : Integer.PublishedPrimeCountBound) (hs : SupportedShape support s)
    (base : List (H.Block s)) (hbase : BlockChain base) (l : List (ProvedExtension H support))
    (follow : PremisesFollow s base l) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => AllHold base i d ∧ ∀ q ∈ l, q.slots.semantics.Identities s i d :=
  (chain_of_premisesFollow bound hs base hbase l follow).certify fun i d h => by
    rw [allHold_append, allHold_blocksOf] at h
    exact h

end Chain

end BinaryJoltQed.Piop.Composition.Full
