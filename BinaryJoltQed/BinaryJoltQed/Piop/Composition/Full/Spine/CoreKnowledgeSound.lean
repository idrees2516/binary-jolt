import BinaryJoltQed.Piop.Composition.Full.Interface.CoreAddons
import BinaryJoltQed.Piop.Composition.Full.Spine.HostKnowledgeSound

/-!
# Knowledge soundness of the full verifier when the core checks M and Zicclsm

`fullHost_rbrKnowledgeSound_of_blocks` asks for an add-on slot of every add-on enabled at the
shape. M and Zicclsm have no slot: Rust checks M's steps in the integer front and its
registration, and Zicclsm's crossing accesses in the crossing value and weight stages, all host
stages of `read_body`. So at a shape with M or Zicclsm on, no list of proved add-ons meets that
premise.

This file asks for slots only of the other add-ons, Zbc, Xgf128, Xkeccak and Xbigint, and
asks instead that the core identities make the steps of M and of Zicclsm valid
(`CoreChecksAddon`). The extraction then goes through `extracts_of_core_addons`.

## Main results

* `fullHost_rbrKnowledgeSound_of_coreBlocks`: knowledge soundness at one supported shape from a
  chain of core blocks, the blocks of the add-ons with slots, and the core's check of M and
  Zicclsm.
* `fullRbrKnowledgeSound_of_coreBlocks`: `FullRbrKnowledgeSound` from such blocks at every
  supported shape that passes header admission and the plan checks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape slotSpanLogBits)
open Schedule (Addon)

variable (P : FullProtocolParts) (Q : HostParts)
  (slotEvents : Shape → ExchangePosition → List Ledger.Full.Event)
  (slotEvents_infix : ∀ s p, slotEvents s p <:+: (P.ledger s).schedule)
  (decode : (s : Shape) → PublicStatement s → List StageMoves → Q.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → Q.Draws s p)
  (batches_routeFree : ∀ s, (P.batches s).RouteFree)
  (extensions_routeFree : ∀ s st, (P.extensions s st).RouteFree)

local notation "H" => fullHost P Q slotEvents slotEvents_infix decode expose
  batches_routeFree extensions_routeFree

/-- **Knowledge soundness of the full verifier at a shape, with M and Zicclsm checked by the
core.** Take a chain of core blocks `base` whose claims give the core identities (`core`), and a
list `l` of proved add-ons whose premises follow from the claims before them (`follow`). The
list covers every add-on enabled at `s` other than M and Zicclsm (`covers`). For M and Zicclsm,
the core identities make their steps valid on the decoded run (`coreAddons`). Then the verifier
of the top statements is round-by-round knowledge sound for `FullRelation` at `s`, with the node
errors `P.nodeError s`.

`coreAddons` is a fact about the core stages that no module proves yet (`CoreChecksAddon`).
Rust checks M in the integer front
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_prepared_stream`
and its registration
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`, and
Zicclsm's crossing values
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:234-236`
(`ValuePoint::draw`), all inside `read_body`
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`).

The statement is at one shape, but the section arguments `slotEvents_infix`,
`batches_routeFree` and `extensions_routeFree` are asked at every shape, and `Q` carries the
unproved step-count law `decodeRun_length` and extraction law `extracts` at every shape, input
and data. -/
theorem fullHost_rbrKnowledgeSound_of_coreBlocks {support : SupportFlags}
    (bound : Integer.PublishedPrimeCountBound) {s : Shape} (hs : SupportedShape support s)
    (base : List ((H).Block s)) (hbase : BlockChain base)
    (core : ∀ i d, AllHold base i d → Q.CoreIdentities s i d)
    (l : List (ProvedExtension (H) support)) (follow : PremisesFollow s base l)
    (covers : ∀ a : Addon, a ∉ [Addon.m, .zicclsm] → a.enabled s.configuration = true →
      ∃ e ∈ l.map (·.slots), e.semantics.addon = a)
    (coreAddons : ∀ a ∈ [Addon.m, .zicclsm], CoreChecksAddon (H).toHostObjects a s) :
    (P.reduction s).verifier.rbrKnowledgeSoundness (FullRelation fullTyping s)
      (fun _ _ _ (_ : Unit) => True) (P.nodeError s) :=
  fullHost_rbrKnowledgeSound P Q slotEvents slotEvents_infix decode expose
    batches_routeFree extensions_routeFree s (certify_all bound hs base hbase l follow)
    fun i d h => extracts_of_core_addons (l.map (·.slots)) i d
      (fun a isM isZicclsm => covers a (by simp [isM, isZicclsm]))
      (coreAddons .m (by simp)) (coreAddons .zicclsm (by simp)) (core i d h.1)
      fun _ he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        exact h.2 q hq

/-- **`FullRbrKnowledgeSound` from blocks, with M and Zicclsm checked by the core.** Suppose that
at every supported shape that passes header admission and the plan checks there are core blocks
and proved add-ons as in `fullHost_rbrKnowledgeSound_of_coreBlocks`: the core blocks form a
chain whose claims give the core identities, the add-ons' premises follow from the claims before
them, and the add-ons cover every enabled add-on other than M and Zicclsm. Suppose also that the
core checks M and Zicclsm. Then the full protocol is round-by-round knowledge sound for
`FullRelation` at the node errors `P.nodeError`. The premise `bound` is the published lower
bound on the number of primes in each sampling interval, which the Xbigint blocks use.

The premises range over different sets of shapes:
* `blocks`: every supported shape that passes header admission and the plan checks
  (`PlanLayoutAdmitted`), including plan-admitted shapes that release admission rejects
  (`exists_planLayoutAdmitted_not_releaseSizes`). The premise `certified` of
  `fullRbrKnowledgeSound_of_certificates` has the same domain.
* `coreAddons`: every supported shape, with no admission guard, so also at shapes that fail the
  plan checks, such as an M shape that carries a plan while its empty capacities select none.
  A proof of the M and Zicclsm checks only at plan-admitted shapes
  does not supply it.
* The section arguments `slotEvents_infix`, `batches_routeFree` and `extensions_routeFree`:
  every shape and, for the extensions, every stage, with no support or admission guard.
* The `HostParts` laws `decodeRun_length` (the decoded run has the decoded step count) and
  `extracts`, carried by `Q`: both unproved, both at every shape, input and data. `extracts` is
  the semantic step, that the core identities give a halting run of the semantic instance
  (`Spine/Objects.lean`).

The release admission guard in the conclusion (`FullRbrKnowledgeSound`) narrows none of these
domains: the proof discards it.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem fullRbrKnowledgeSound_of_coreBlocks {support : SupportFlags}
    (bound : Integer.PublishedPrimeCountBound)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (blocks : ∀ s, SupportedShape support s → s.PlanLayoutAdmitted mirrors slotSpanLogBits →
      ∃ (base : List ((H).Block s)) (l : List (ProvedExtension (H) support)),
        BlockChain base ∧ (∀ i d, AllHold base i d → Q.CoreIdentities s i d) ∧
        PremisesFollow s base l ∧
        (∀ a : Addon, a ∉ [Addon.m, .zicclsm] → a.enabled s.configuration = true →
          ∃ e ∈ l.map (·.slots), e.semantics.addon = a))
    (coreAddons : ∀ s, SupportedShape support s →
      ∀ a ∈ [Addon.m, .zicclsm], CoreChecksAddon (H).toHostObjects a s) :
    FullRbrKnowledgeSound P mirrors support := fun s hs admitted _ =>
  let ⟨base, l, hbase, core, follow, covers⟩ := blocks s hs admitted
  fullHost_rbrKnowledgeSound_of_coreBlocks P Q slotEvents slotEvents_infix decode
    expose batches_routeFree extensions_routeFree bound hs base hbase core l follow covers
    (coreAddons s hs)

end BinaryJoltQed.Piop.Composition.Full.Spine
