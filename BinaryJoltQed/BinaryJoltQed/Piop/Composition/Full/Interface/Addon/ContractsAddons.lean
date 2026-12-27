import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.InventoryLaws
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Records

/-!
# The add-ons' claims that Lean defines, and their members

The port batch's add-on law (`AddonHostsInventory`) asks that each add-on's claims have the
members that the full shape lists for it. This file builds add-on claims from the record members
that Lean defines today and proves that law for each of them.

* The M add-on hosts the integer bridge's record member (`Integer.Bridge.recordMember`) when the
  shape reserves an M table, and nothing otherwise (`MRecordMember`).
* A binary product hosts its record member: the binary segment's record member when the product
  holds the record slot (`Schedule.RecordSlot.alone`), and a second product's record member,
  built from that product's own view, otherwise (`ProductRecordMember`).

Each member has the masked record degree $\max(d + 1, 3)$ in each of its $m$ rounds, for $d$
pointer digits. It has the ledger's degrees exactly when its record dimension and digit count
are the ledger's. These two numbers are fields of the view and the pointer that the batch takes
as parameters, so they stay premises here: the record dimension (`BinaryView.logRecords`,
`Integer.Bridge.BridgeView.logRecords`) and the digit count (`DigitLayout.digitCount`,
`PointerCertificateView.digitCount`).

`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::degrees`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RecordReduction::planned_degrees`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the host inputs)

## Main definitions

* `AddonPart`, `Schedule.AddonClaims.ofParts`: add-on claims from one part per add-on.
* `MRecordMember`, `ProductRecordMember`: the M and product record members as parts.
* `Schedule.RecordSlot.alone`: the record slot of a product that hosts only its record member.

## Main results

* `recordShape_degrees`: the binary record member has a product's masked record degrees.
* `ofParts_hostsInventory`, `ofParts_hostsInventory_slot`: the add-on law for the parts and for
  the record slot's product.
* `MRecordMember.hostsInventory`, `ProductRecordMember.hostsInventory_gf`,
  `ProductRecordMember.hostsInventory_cl`, `hostsInventory_alone_gf`, `hostsInventory_alone_cl`:
  the add-on law for each add-on whose claims Lean defines.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open Ledger.Full (FullShape)
open Ledger.Epoch1 (ProductShape)
open Ledger (BridgePlan)
open Hosted (MemberShape)
open Reduce.Ports (HostedClaim claimShapes)
open Binary (BinaryView DigitPointer BinaryHost)
open Schedule (Addon AddonClaims BytecodeStatement RecordSlot)

variable {O : OracleBundle} {S : Type}

/-! ### Add-on claims from parts -/

/-- **One add-on's claims** at each statement, with shapes fixed before any draw. -/
structure AddonPart (O : OracleBundle) (S : Type) where
  /-- The shapes of the claims. -/
  shapes : List MemberShape
  /-- The claims at each statement. -/
  claims : S → List (HostedClaim O)
  /-- The claims have the fixed shapes. -/
  claims_shapes : ∀ st, claimShapes (claims st) = shapes

/-- The part of an add-on that hosts no claim. -/
def AddonPart.none : AddonPart O S := ⟨[], fun _ => [], fun _ => rfl⟩

/-- A part with no shape hosts no claim. -/
theorem AddonPart.claims_eq_nil (p : AddonPart O S) (h : p.shapes = []) (st : S) :
    p.claims st = [] := by
  have shapes := p.claims_shapes st
  rw [h, claimShapes, List.map_eq_nil_iff] at shapes
  exact shapes

/-- **The add-on claims of one part per add-on**, with the record member placed by `record`.
A disabled add-on's part has no shape (`off`), so it hosts no claim. -/
def Schedule.AddonClaims.ofParts {cfg : Bytecode.Configuration} (parts : Addon → AddonPart O S)
    (off : ∀ a, a.enabled cfg = false → (parts a).shapes = [])
    (record : Option (RecordSlot (O := O) cfg S)) : AddonClaims (O := O) cfg S where
  shapes a := (parts a).shapes
  claims st a := (parts a).claims st
  claims_shapes st a := (parts a).claims_shapes st
  off st a h := (parts a).claims_eq_nil (off a h) st
  record := record

/-- **The record slot of a product that hosts only its record member**: no claim before or after
it. -/
def Schedule.RecordSlot.alone {cfg : Bytecode.Configuration} (product : Addon)
    (binary : product = .zbc ∨ product = .xgf128) (on : product.enabled cfg = true) :
    RecordSlot (O := O) cfg S :=
  ⟨product, binary, on, [], [], fun _ => [], fun _ => [], fun _ => rfl, fun _ => rfl⟩

/-! ### The add-on law -/

section Law

variable {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (full : FullShape) (parts : Addon → AddonPart O (BytecodeStatement host))
  (off : ∀ a, a.enabled cfg = false → (parts a).shapes = [])

/-- **An add-on that does not hold the record slot hosts the shape's members when its part has
them.** -/
theorem ofParts_hostsInventory
    (record : Option (RecordSlot (O := O) cfg (BytecodeStatement host))) (a : Addon)
    (other : ∀ r ∈ record, a ≠ r.product)
    (degrees : memberDegrees (parts a).shapes = addonInventory full a) :
    AddonHostsInventory full (AddonClaims.ofParts parts off record) a := by
  rw [AddonHostsInventory, AddonClaims.addonShapes]
  cases record with
  | none => exact degrees
  | some r => exact (congrArg memberDegrees (ite_eq_right (other r rfl))).trans degrees

/-- **The binary record member has a product's masked record degrees** when the view's record
dimension is the product's $m_P$ and the pointer has the product's $d$ digits: $m_P$ rounds of
degree $\max(d + 1, 3)$.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::degrees` -/
theorem recordShape_degrees (g : ProductShape) (records : view.logRecords = g.recordBits)
    (digitCount : digits.layout.digitCount = g.digits) :
    memberDegrees [Schedule.recordShape view digits writes] = g.bytecodeMembers := by
  simp only [memberDegrees, List.map_cons, List.map_nil, ProductShape.bytecodeMembers]
  change [List.ofFn fun _ : Fin view.logRecords => max (digits.layout.digitCount + 1) 3] = _
  rw [List.ofFn_const, records, digitCount]

/-- **The product that holds the record slot alone hosts the shape's members** when the binary
view and its pointer have the product's dimensions. -/
theorem ofParts_hostsInventory_slot (product : Addon)
    (binary : product = .zbc ∨ product = .xgf128) (on : product.enabled cfg = true)
    (g : ProductShape) (inventory : addonInventory full product = g.bytecodeMembers)
    (records : view.logRecords = g.recordBits)
    (digitCount : digits.layout.digitCount = g.digits) :
    AddonHostsInventory full
      (AddonClaims.ofParts parts off (some (RecordSlot.alone product binary on))) product := by
  rw [AddonHostsInventory, AddonClaims.addonShapes, inventory]
  exact (congrArg memberDegrees (ite_eq_left rfl)).trans (recordShape_degrees g records digitCount)

/-- **The GF product in the record slot hosts the shape's members.** -/
theorem hostsInventory_alone_gf (on : Addon.xgf128.enabled cfg = true) {g : ProductShape}
    (hg : full.base.gf = some g) (records : view.logRecords = g.recordBits)
    (digitCount : digits.layout.digitCount = g.digits) :
    AddonHostsInventory full
      (AddonClaims.ofParts parts off (some (RecordSlot.alone .xgf128 (.inr rfl) on))) .xgf128 :=
  ofParts_hostsInventory_slot full parts off _ _ on g (addonInventory_xgf128 hg) records
    digitCount

/-- **The CL product in the record slot hosts the shape's members.** -/
theorem hostsInventory_alone_cl (on : Addon.zbc.enabled cfg = true) {c : ProductShape}
    (hc : full.base.cl = some c) (records : view.logRecords = c.recordBits)
    (digitCount : digits.layout.digitCount = c.digits) :
    AddonHostsInventory full
      (AddonClaims.ofParts parts off (some (RecordSlot.alone .zbc (.inl rfl) on))) .zbc :=
  ofParts_hostsInventory_slot full parts off _ _ on c (addonInventory_zbc hc) records digitCount

end Law

/-! ### The M record member -/

/-- **The M record member at a reserved table**, read from the batch's statement.

How to read it: `view` and `certificate` are the M table's bridge view and pointer certificate.
`records` and `digitCount` say that they have the ledger bridge's record dimension and digit
count. The other fields are what the earlier stages hand the batch: the gather weights, the word
bit point, the cycle point, the pointer draws and the target.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RecordReduction`,
`crates/binary-jolt-verifier/src/hosting.rs::Hosting::before_bigint_records` -/
structure MRecordMember (O : OracleBundle) (S : Type) (bridge : BridgePlan) where
  /-- The M table's bridge view. -/
  view : Integer.Bridge.BridgeView O
  /-- The M pointer's certificate. -/
  certificate : Integer.Bridge.PointerCertificateView view
  /-- The view has the bridge's record dimension. -/
  records : view.logRecords = bridge.logRecords
  /-- The pointer has the bridge's digits. -/
  digitCount : certificate.digitCount = bridge.widths.length
  /-- The gather weight of each source, by record and word bit. -/
  weights : S → Fin view.sourceCount → Fin (2 ^ view.logRecords) →
    Fin (2 ^ Integer.Bridge.wordBits) → F128
  /-- The word bit point. -/
  bitPoint : S → Fin Integer.Bridge.wordBits → F128
  /-- The cycle point. -/
  cyclePoint : S → Fin view.logT → F128
  /-- The pointer draws. -/
  draws : S → Fin (Integer.Bridge.pointerDrawCount view certificate) → F128
  /-- The member's target. -/
  target : S → F128

namespace MRecordMember

variable {bridge : BridgePlan} (m : MRecordMember O S bridge)

/-- **The M add-on's part**: the record member alone. -/
def part : AddonPart O S where
  shapes := [Integer.Bridge.recordShape m.view m.certificate]
  claims st := [⟨_, Integer.Bridge.recordMember m.view m.certificate (m.weights st)
    (m.bitPoint st) (m.cyclePoint st) (m.draws st), m.target st⟩]
  claims_shapes _ := rfl

/-- **The M record member has the bridge's degrees**: $m$ rounds of degree $\max(d + 1, 3)$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RecordReduction::planned_degrees` -/
theorem part_degrees : memberDegrees m.part.shapes = [bridge.degrees] := by
  simp only [memberDegrees, part, List.map_cons, List.map_nil, BridgePlan.degrees]
  change [List.ofFn fun _ : Fin m.view.logRecords => max (m.certificate.digitCount + 1) 3] = _
  rw [List.ofFn_const, m.records, m.digitCount]

/-- **The M add-on hosts the shape's members** when its part is the record member of the
shape's reserved table. -/
theorem hostsInventory {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
    {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
    {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
    {full : FullShape} (m : MRecordMember O (BytecodeStatement host) bridge)
    (reserved : full.base.reserved = some bridge)
    (parts : Addon → AddonPart O (BytecodeStatement host))
    (off : ∀ a, a.enabled cfg = false → (parts a).shapes = []) (hm : parts .m = m.part)
    (record : Option (RecordSlot (O := O) cfg (BytecodeStatement host)))
    (binary : ∀ r ∈ record, r.product = .zbc ∨ r.product = .xgf128) :
    AddonHostsInventory full (AddonClaims.ofParts parts off record) .m := by
  refine ofParts_hostsInventory full parts off record .m (fun r mem same => ?_) ?_
  · rcases binary r mem with h | h <;> rw [h] at same <;> exact Addon.noConfusion same
  · rw [hm, m.part_degrees, addonInventory, reserved]
    rfl

end MRecordMember

/-! ### A second product's record member -/

/-- **A product's record member built from its own view**, read from the batch's statement.
With both binary products occupied, the product that does not hold the record slot hosts this
member among its add-on's claims.

How to read it: `view`, `digits` and `writes` are the product's binary view, its committed
pointer and its write term. `records` and `digitCount` say that they have the ledger product's
record dimension and digit count. The other fields are what the earlier stages hand the batch:
the gather draw, the points of the product's join, its record draw and the target.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordCheck`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (one host input per product) -/
structure ProductRecordMember (O : OracleBundle) (S : Type) (g : ProductShape) where
  /-- The product's binary view. -/
  view : BinaryView O
  /-- The product's committed pointer. -/
  digits : DigitPointer O view.logT
  /-- Whether the product has the write term. -/
  writes : Bool
  /-- The view has the product's record dimension. -/
  records : view.logRecords = g.recordBits
  /-- The pointer has the product's digits. -/
  digitCount : digits.layout.digitCount = g.digits
  /-- The endpoint $\rho$ of the product's outer batch. -/
  rho : S → Fin view.logRecords → F128
  /-- The gather draw $\sigma$. -/
  sigma : S → Fin view.logRecords → F128
  /-- The gather draw $\lambda$. -/
  lambdas : S → Fin 5 → F128
  /-- The word bit point of the product's join. -/
  bitPoint : S → Fin Integer.Bridge.wordBits → F128
  /-- The cycle point of the product's join. -/
  cyclePoint : S → Fin view.logT → F128
  /-- The write point of the product's join. -/
  writePoint : S → Fin view.logT → F128
  /-- The record draw. -/
  draws : S → Fin (view.recordDrawCount digits writes) → F128
  /-- The member's target. -/
  target : S → F128

namespace ProductRecordMember

variable {g : ProductShape} (p : ProductRecordMember O S g)

/-- **The product add-on's part**: the record member alone. -/
def part : AddonPart O S where
  shapes := [Schedule.recordShape p.view p.digits p.writes]
  claims st := [⟨_, (p.view.records p.digits p.writes (p.rho st) (p.sigma st)
    (p.lambdas st)).member (p.bitPoint st) (p.cyclePoint st) (p.writePoint st) (p.draws st),
    p.target st⟩]
  claims_shapes _ :=
    congrArg (fun shape => [shape]) (Schedule.records_shape _ _ 0 0 _ 0)

/-- The product's record member has the product's masked record degrees. -/
theorem part_degrees : memberDegrees p.part.shapes = g.bytecodeMembers :=
  recordShape_degrees g p.records p.digitCount

variable {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  {full : FullShape} (parts : Addon → AddonPart O (BytecodeStatement host))
  (off : ∀ a, a.enabled cfg = false → (parts a).shapes = [])

/-- **With the record slot on the GF product, the CL product hosts the shape's members** when its
part is its own record member. -/
theorem hostsInventory_cl {c : ProductShape} (p : ProductRecordMember O (BytecodeStatement host) c)
    (hc : full.base.cl = some c) (on : Addon.xgf128.enabled cfg = true) (hp : parts .zbc = p.part) :
    AddonHostsInventory full
      (AddonClaims.ofParts parts off (some (RecordSlot.alone .xgf128 (.inr rfl) on))) .zbc := by
  refine ofParts_hostsInventory full parts off _ .zbc (fun r mem => ?_) ?_
  · cases mem
    exact Addon.noConfusion
  · rw [hp, p.part_degrees, addonInventory_zbc hc]

/-- **With the record slot on the CL product, the GF product hosts the shape's members** when its
part is its own record member. -/
theorem hostsInventory_gf {g' : ProductShape}
    (p : ProductRecordMember O (BytecodeStatement host) g') (hg : full.base.gf = some g')
    (on : Addon.zbc.enabled cfg = true) (hp : parts .xgf128 = p.part) :
    AddonHostsInventory full
      (AddonClaims.ofParts parts off (some (RecordSlot.alone .zbc (.inl rfl) on))) .xgf128 := by
  refine ofParts_hostsInventory full parts off _ .xgf128 (fun r mem => ?_) ?_
  · cases mem
    exact Addon.noConfusion
  · rw [hp, p.part_degrees, addonInventory_xgf128 hg]

end ProductRecordMember

end BinaryJoltQed.Piop.Composition.Full
