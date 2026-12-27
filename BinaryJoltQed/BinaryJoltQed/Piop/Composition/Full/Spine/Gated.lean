import BinaryJoltQed.Piop.Composition.Full.Interface.Slots

/-!
# Slot contents that a configuration flag turns on

An add-on's slots must be empty when its flag is off (`ExtensionSlots.disabled_empty`). A
component such as a binary product defines its exchanges for the enabled case only. This file
turns such contents into contents that are empty wherever a flag is off.

The flag decides each type and spec by a match on a Boolean, so no cast is needed.

* `Gate on X` is `X` when `on` holds and `Unit` otherwise.
* `gateSpec on q` is `q` when `on` holds and the empty spec otherwise.
* `gateExchange` runs an exchange when `on` holds and skips otherwise.

## Main definitions

* `gatedContents`: the contents `c` where `on s` holds, and the empty contents elsewhere.

## Main results

* `gatedContents_empty`: where the flag is off, the gated contents fill nothing.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive
open Spec.Full.Epoch1 (Shape)

/-- **A type that a flag turns on.** It is `X` when `on` holds, and `Unit` otherwise. -/
def Gate (on : Bool) (X : Type) : Type :=
  match on with
  | true => X
  | false => Unit

/-- Read a gated value where the flag holds. -/
def Gate.get {X : Type} : (on : Bool) → on = true → Gate on X → X
  | true, _, x => x

/-- **A protocol spec that a flag turns on.** It is `q` when `on` holds, and empty otherwise. -/
def gateSpec (on : Bool) (q : OracleProtocolSpec) : OracleProtocolSpec :=
  match on with
  | true => q
  | false => OracleProtocolSpec.done

/-- The challenges of a gated spec are uniform when those of `q` are. -/
@[instance_reducible]
def gateSpec_uniform (q : OracleProtocolSpec) [u : Choreo.HasUniformChallenges q] :
    (on : Bool) → Choreo.HasUniformChallenges (gateSpec on q)
  | true => u
  | false => (inferInstance : Choreo.HasUniformChallenges OracleProtocolSpec.done)

/-- **An exchange that a flag turns on.** Where `on` holds it is `e`. Elsewhere it is the empty
exchange that hands on the transcript `t`. -/
def gateExchange {O : OracleBundle} {R X T : Type} {q : OracleProtocolSpec} :
    (on : Bool) → (on = true → StageExchange O R (X × T) q) → T →
      StageExchange O R (Gate on X × T) (gateSpec on q)
  | true, e, _ => e rfl
  | false, _, t => StageExchange.skip ((), t)

/-- Where the flag is off, a gated exchange skips at the transcript it hands on. -/
theorem gateExchange_skipsAt {O : OracleBundle} {R X T : Type} {q : OracleProtocolSpec} :
    (on : Bool) → on = false → ∀ (e : on = true → StageExchange O R (X × T) q) (t : T),
      (gateExchange on e t).SkipsAt t
  | false, _, _, t => StageExchange.skip_skipsAt () t

/-- Where the flag is off, a gated spec is empty. -/
theorem gateSpec_of_false {q : OracleProtocolSpec} : (on : Bool) → on = false →
    gateSpec on q = OracleProtocolSpec.done
  | false, _ => rfl

variable {H : HostObjects}

/-- **The contents `c` where the flag holds, and nothing elsewhere.** At a shape `s` with
`on s`, every exchange, list and term is that of `c`. Elsewhere every exchange skips, every list
is empty and the advice term is zero. Read `on` as an add-on's flag in the configuration. -/
def gatedContents (on : Shape → Bool) (c : SlotContents H) : SlotContents H where
  spec s p := gateSpec (on s) (c.spec s p)
  specUniform s p := @gateSpec_uniform _ (c.specUniform s p) (on s)
  Early s := Gate (on s) (c.Early s)
  beforeOuter s i t v := gateExchange (on s) (fun _ => c.beforeOuter s i t v) t
  outerMembers s i e v :=
    if h : on s = true then c.outerMembers s i (Gate.get _ h e) v else []
  Registered s := Gate (on s) (c.Registered s)
  beforeSlots s i e t v :=
    gateExchange (on s) (fun h => c.beforeSlots s i (Gate.get _ h e) t v) t
  closingDraw s r := if h : on s = true then c.closingDraw s (Gate.get _ h r) else none
  registrations s i e r :=
    if h : on s = true then c.registrations s i (Gate.get _ h e) (Gate.get _ h r) else .nil
  adviceCount s i d r := if on s = true then c.adviceCount s i d r else 0
  portIds s := if on s = true then c.portIds s else []
  Certified s := Gate (on s) (c.Certified s)
  afterCycles s i e r t v :=
    gateExchange (on s) (fun h => c.afterCycles s i (Gate.get _ h e) (Gate.get _ h r) t v) t
  cycleExports s x := if h : on s = true then c.cycleExports s (Gate.get _ h x) else []
  Recorded s := Gate (on s) (c.Recorded s)
  beforeBytecode s i e r x t v :=
    gateExchange (on s)
      (fun h => c.beforeBytecode s i (Gate.get _ h e) (Gate.get _ h r) (Gate.get _ h x) t v) t
  portAddresses s y := if h : on s = true then c.portAddresses s (Gate.get _ h y) else []
  bytecodeMembers s i e r x y v :=
    if h : on s = true then
      c.bytecodeMembers s i (Gate.get _ h e) (Gate.get _ h r) (Gate.get _ h x)
        (Gate.get _ h y) v
    else []
  cycleClaims s i e r x y v :=
    if h : on s = true then
      c.cycleClaims s i (Gate.get _ h e) (Gate.get _ h r) (Gate.get _ h x) (Gate.get _ h y) v
    else []
  events s p := if on s = true then c.events s p else []

/-- **Where the flag is off, the gated contents fill nothing.** Every exchange skips, every list
is empty and the advice term is zero. -/
theorem gatedContents_empty (on : Shape → Bool) (c : SlotContents H) (s : Shape)
    (off : on s = false) : EmptySlots (gatedContents on c) s where
  spec _ := gateSpec_of_false _ off
  beforeOuter _ t _ := gateExchange_skipsAt _ off _ t
  outerMembers _ _ _ := by simp [gatedContents, off]
  beforeSlots _ _ t _ := gateExchange_skipsAt _ off _ t
  closingDraw _ := by simp [gatedContents, off]
  registrations _ _ _ := by simp [gatedContents, off]
  adviceCount _ _ _ := by simp [gatedContents, off]
  portIds := by simp [gatedContents, off]
  afterCycles _ _ _ t _ := gateExchange_skipsAt _ off _ t
  cycleExports _ := by simp [gatedContents, off]
  beforeBytecode _ _ _ _ t _ := gateExchange_skipsAt _ off _ t
  portAddresses _ := by simp [gatedContents, off]
  bytecodeMembers _ _ _ _ _ _ := by simp [gatedContents, off]
  cycleClaims _ _ _ _ _ _ := by simp [gatedContents, off]
  events _ := by simp [gatedContents, off]

end BinaryJoltQed.Piop.Composition.Full.Spine
