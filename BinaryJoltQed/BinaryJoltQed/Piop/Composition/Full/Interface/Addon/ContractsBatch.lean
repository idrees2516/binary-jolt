import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ContractsAddons
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.CrossingTerms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.DigitLayout

/-!
# The crossing contracts have the ledger's rows

The port batch's family law (`ContractHasRow`) asks that each family's contract draw as many
parameters as the ledger's row has group elements, and host members with the row's degree lists.
This file proves it for the crossing families' contract (`Ported.crossingContract`, the
straddle family's contract with its input read from the batch's statement), against the ledger's
degree table (`crossingParameters`, `Ledger.Epoch1.crossingMembers`).

The contract's sizes come from its geometry: the trace and RAM exponents and each family's
record dimension. The law holds whenever these are the ledger's (`crossingContract_hasRow`), and
the shape's own crossing geometry (`Shape.crossingGeometry`) has them for every occupied crossing
family (`crossingContract_hasRow_shape`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`,
`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees`

## Main results

* `crossingContract_hasRow`: a crossing contract has the ledger's row when its geometry has the
  ledger's exponents and record dimension.
* `crossingContract_hasRow_shape`: the crossing contracts of a shape's geometry have the rows of
  the shape's occupied crossing families.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open Ledger.Full (FullShape)
open Binary (BinaryView DigitPointer BinaryHost)
open Schedule (BytecodeStatement)
open Reduce.Ports (pointerChunks pointerWidths digitWidth mirrorDrawCount widths_length)
open Reduce.Ports.Epoch1 (Geometry Input Tables MemberKind kinds)
open Reduce.Ports.Ported (crossingContract)
open Spec.Full.Epoch1 (Shape LedgerInputParts)

/-- The ledger's mirror draws of a straddle pointer are the crossing geometry's: one padding
draw per digit and a mirror draw per digit wider than one bit.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::affine_draws` -/
theorem mirrorDraws_straddleWidths (n : ℕ) :
    Ledger.mirrorDraws (Spec.straddleWidths n) =
      mirrorDrawCount fun i : Fin (pointerChunks n) => digitWidth n i != 1 := by
  let v := pointerWidths n
  have h : v.length = pointerChunks n := widths_length n
  change mirrorDrawCount (fun i : Fin v.length => v.get i != 1) = _
  unfold mirrorDrawCount
  refine Fintype.sum_equiv (finCongr h) _ _ (fun i => ?_)
  simp [digitWidth, ← show v = pointerWidths n from rfl]

/-- **The degree list of a crossing member**: the lane round first for a member with a lane,
then one degree per record round. -/
theorem ofFn_memberDegrees (geometry : Geometry) (family : Reduce.Ports.StraddleFamily)
    (kind : MemberKind) :
    List.ofFn (kind.degrees geometry family) =
      (if kind.hasLane then [kind.degreeAt geometry family true] else []) ++
        List.replicate (geometry.recordBits family) (kind.degreeAt geometry family false) := by
  have lane (n : ℕ) (f : Bool → ℕ) :
      List.ofFn (fun r : Fin (n + 1) => f (r.val == 0)) = f true :: List.replicate n (f false) := by
    simp [List.ofFn_succ, List.ofFn_const]
  cases kind
  · exact lane _ (MemberKind.degreeAt geometry family .linkWeights)
  · exact List.ofFn_const _ _
  · exact List.ofFn_const _ _
  · exact List.ofFn_const _ _
  · exact lane _ (MemberKind.degreeAt geometry family .portAccess)
  · exact lane _ (MemberKind.degreeAt geometry family .portWrite)
  · exact List.ofFn_const _ _
  · exact List.ofFn_const _ _

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}

/-- **A crossing contract has the ledger's row** when its geometry has the ledger's trace and RAM
exponents and the family's record dimension: it draws the cycle mirrors, the store's protection
weight, the record point, $\eta$ and the base mirrors, and it hosts the family's members with
the degree table's lists.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups`,
`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees` -/
theorem crossingContract_hasRow (geometry : Geometry) (family : Spec.StraddleFamily)
    (tables : O.Data → Tables geometry) (input : BytecodeStatement host → Input geometry)
    (full : FullShape) (records : ℕ) (cycles : geometry.ports.logCycles = full.base.logT)
    (ram : geometry.ports.logRamWords = full.base.logKRam)
    (bits : geometry.recordBits family.port = records) :
    ContractHasRow (crossingContract geometry family.port tables input)
      (crossingParameters full family records,
        Ledger.Epoch1.crossingMembers full.base.cycleDigits full.base.baseDigits family
          records) := by
  have cycleDigits : geometry.cycleChunks family.port = full.base.cycleDigits := by
    change pointerChunks _ = _
    rw [cycles]
    exact (widths_length _).symm
  have baseDigits : geometry.baseChunks family.port = full.base.baseDigits := by
    change pointerChunks geometry.ports.logRamWords = _
    rw [ram]
    exact (widths_length _).symm
  refine ⟨?_, ?_⟩
  · change Reduce.Ports.General.groupDrawCount
      (Reduce.Ports.Epoch1.parameterGroups geometry family.port) = _
    have cycleMirrors : geometry.ports.cycleDrawCount family.port = full.base.cycleMirrors := by
      rw [Ledger.Epoch1.ReplayShape.cycleMirrors, ← cycles, mirrorDraws_straddleWidths]
      rfl
    have baseMirrors : geometry.ports.baseDrawCount family.port = full.base.baseMirrors := by
      rw [Ledger.Epoch1.ReplayShape.baseMirrors, ← ram, mirrorDraws_straddleWidths]
      rfl
    simp only [Reduce.Ports.General.groupDrawCount, Reduce.Ports.Epoch1.parameterGroups,
      crossingParameters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      cycleMirrors, baseMirrors, bits]
    cases family <;> rfl
  · change memberDegrees ((kinds family.port).map fun kind => kind.shape geometry family.port) = _
    subst bits
    cases family <;>
      simp only [memberDegrees, kinds, List.map_cons, List.map_nil, MemberKind.shape,
        ofFn_memberDegrees, MemberKind.hasLane, MemberKind.degreeAt, cycleDigits, baseDigits,
        Ledger.Epoch1.crossingMembers, Spec.StraddleFamily.port, ite_true, ite_false,
        Bool.false_eq_true, reduceCtorEq, List.cons_append, List.nil_append, List.append_nil]

/-- **An occupied crossing family of a shape has the record dimension of the shape's crossing
geometry**: the logarithm of its reserved ranks, rounded up. -/
theorem crossingGeometry_recordBits (s : Shape) {family : Spec.StraddleFamily} {records : ℕ}
    (mem : (family, records) ∈ s.ledgerBase.crossings) :
    s.crossingGeometry.recordBits family.port = records := by
  simp only [Ledger.Epoch1.ReplayShape.crossings, Spec.Full.Epoch1.Shape.ledgerBase,
    Spec.Full.Epoch1.Shape.crossingDimension, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff] at mem
  rcases mem with ⟨r, hr, same⟩ | ⟨r, hr, same⟩ <;> cases same <;>
    · split at hr
      · cases hr
        rfl
      · cases hr

/-- **The crossing contracts of a shape have the rows of its occupied crossing families**, at the
shape's crossing geometry, whatever the ledger's other inputs. -/
theorem crossingContract_hasRow_shape (s : Shape) (parts : LedgerInputParts)
    (tables : O.Data → Tables s.crossingGeometry)
    (input : BytecodeStatement host → Input s.crossingGeometry)
    {family : Spec.StraddleFamily} {records : ℕ}
    (mem : (family, records) ∈ (s.ledgerShape (s.ledgerInputs parts)).base.crossings) :
    ContractHasRow (crossingContract s.crossingGeometry family.port tables input)
      (crossingParameters (s.ledgerShape (s.ledgerInputs parts)) family records,
        Ledger.Epoch1.crossingMembers (s.ledgerShape (s.ledgerInputs parts)).base.cycleDigits
          (s.ledgerShape (s.ledgerInputs parts)).base.baseDigits family records) :=
  crossingContract_hasRow _ family tables input _ records rfl rfl
    (crossingGeometry_recordBits s mem)

/-! ### The port families at a shape with no Keccak and no Xbigint -/

/-- **The contracts of a batch whose port families are the crossing families**: each crossing
family's contract at its name, and an idle contract at every other name.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
def crossingContracts (geometry : Geometry) (tables : O.Data → Tables geometry)
    (input : BytecodeStatement host → Input geometry) (id : Ports.PortId) :
    Reduce.Ports.General.PortFamilyContract O (BytecodeStatement host) :=
  match id.straddle? with
  | some family => crossingContract geometry family tables input
  | none => Reduce.Ports.General.idleContract

/-- A crossing family's name selects its contract. -/
theorem crossingContracts_port (geometry : Geometry) (tables : O.Data → Tables geometry)
    (input : BytecodeStatement host → Input geometry) (family : Spec.StraddleFamily) :
    crossingContracts geometry tables input (crossingPortId family) =
      crossingContract geometry family.port tables input := by
  cases family <;> rfl

/-- **At a shape with no Keccak and no Xbigint records, the crossing contracts are the shape's
port families**, listed in key order: load, then store. The premises say that the header lists
no Keccak and no Xbigint record type; then the shape's port families are its crossing families.
`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::PortLinks::new`,
`crates/binary-jolt-verifier/src/hosting.rs::Hosting::with_straddle_draws` -/
theorem portFamiliesOf_crossings (s : Shape) (parts : LedgerInputParts)
    (keccak : Schedule.familyOccupied s .keccak = false)
    (bigint : Schedule.familyOccupied s .bigint = false)
    (tables : O.Data → Tables s.crossingGeometry)
    (input : BytecodeStatement host → Input s.crossingGeometry) :
    PortFamiliesOf (s.ledgerShape (s.ledgerInputs parts))
      (crossingContracts s.crossingGeometry tables input)
      ((shapePortFamilies s parts).map Prod.fst) := by
  refine portFamiliesOf_shape s parts _ fun e he => ?_
  rw [shapePortFamilies, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · simp only [keccakFamilies, FullShape.keccakPartitions, Shape.ledgerShape, keccak,
      Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none, List.map_nil,
      List.not_mem_nil] at he
  · simp only [bigint, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.not_mem_nil] at he
  · obtain ⟨⟨family, records⟩, mem, rfl⟩ := List.mem_map.1 he
    rw [crossingContracts_port]
    exact crossingContract_hasRow_shape s parts tables input mem

/-! ### The add-on members at a shape with no Keccak and no Xbigint -/

/-- **The M add-on's record member when the shape reserves an M table**, and nothing otherwise. -/
def MTableMember (O : OracleBundle) (S : Type) : Option Ledger.BridgePlan → Type
  | none => PUnit
  | some bridge => MRecordMember O S bridge

/-- The M add-on's part: the record member of a reserved table, and no claim otherwise. -/
def MTableMember.part {S : Type} : {reserved : Option Ledger.BridgePlan} →
    MTableMember O S reserved → AddonPart O S
  | none, _ => AddonPart.none
  | some _, m => MRecordMember.part m

/-- The M add-on's part has the reserved table's record degrees. -/
theorem MTableMember.part_degrees {S : Type} : ∀ {reserved : Option Ledger.BridgePlan}
    (m : MTableMember O S reserved),
    memberDegrees m.part.shapes = reserved.toList.map Ledger.BridgePlan.degrees
  | none, _ => rfl
  | some _, m => MRecordMember.part_degrees m

section Members

variable {cfg : Bytecode.Configuration} {full : FullShape}
  (parts : Schedule.Addon → AddonPart O (BytecodeStatement host))
  (off : ∀ a, a.enabled cfg = false → (parts a).shapes = [])

/-- **With no Keccak partition and no Xbigint class, the add-on claims host the shape's members**
when the Keccak and Xbigint parts host no claim, the M part is the reserved table's record
member, and each binary product hosts its members. -/
theorem addonMembersOf_ofParts
    (record : Option (Schedule.RecordSlot (O := O) cfg (BytecodeStatement host)))
    (binary : ∀ r ∈ record, r.product = .zbc ∨ r.product = .xgf128)
    (keccak : full.keccak = none) (bigint : full.bigint = none)
    (hk : (parts .xkeccak).shapes = []) (hb : (parts .xbigint).shapes = [])
    (m : MTableMember O (BytecodeStatement host) full.base.reserved) (hm : parts .m = m.part)
    (gf : AddonHostsInventory full (Schedule.AddonClaims.ofParts parts off record) .xgf128)
    (cl : AddonHostsInventory full (Schedule.AddonClaims.ofParts parts off record) .zbc) :
    AddonMembersOf full (Schedule.AddonClaims.ofParts parts off record) := by
  have other (a : Schedule.Addon) (h : a ≠ .zbc ∧ a ≠ .xgf128) :
      ∀ r ∈ record, a ≠ r.product :=
    fun r mem same => by
      rcases binary r mem with e | e <;> rw [e] at same <;> simp_all
  refine addonMembersOf_of_inventory full _ fun a ha => ?_
  simp only [Schedule.bytecodeAddons, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · refine ofParts_hostsInventory full parts off record _ (other _ (by decide)) ?_
    rw [hk, addonInventory, FullShape.keccakPartitions, keccak]
    rfl
  · refine ofParts_hostsInventory full parts off record _ (other _ (by decide)) ?_
    rw [hm, m.part_degrees]
    rfl
  · exact gf
  · exact cl
  · refine ofParts_hostsInventory full parts off record _ (other _ (by decide)) ?_
    rw [hb, addonInventory, FullShape.bigintClasses, bigint]
    rfl

/-- **With no binary product, no Keccak partition and no Xbigint class, the add-on claims host
the shape's members** when only the M part hosts claims, and it hosts the reserved table's
record member. -/
theorem addonMembersOf_noProducts (keccak : full.keccak = none) (bigint : full.bigint = none)
    (noGf : full.base.gf = none) (noCl : full.base.cl = none)
    (hk : (parts .xkeccak).shapes = []) (hb : (parts .xbigint).shapes = [])
    (hg : (parts .xgf128).shapes = []) (hc : (parts .zbc).shapes = [])
    (m : MTableMember O (BytecodeStatement host) full.base.reserved) (hm : parts .m = m.part) :
    AddonMembersOf full (Schedule.AddonClaims.ofParts parts off none) := by
  refine addonMembersOf_ofParts parts off none (fun _ h => nomatch h) keccak bigint hk hb m hm
    (ofParts_hostsInventory full parts off none _ (fun _ h => nomatch h) ?_)
    (ofParts_hostsInventory full parts off none _ (fun _ h => nomatch h) ?_)
  · rw [hg, addonInventory, noGf]
    rfl
  · rw [hc, addonInventory, noCl]
    rfl

/-- **With both binary products, no Keccak partition and no Xbigint class, the add-on claims host
the shape's members** when the GF product holds the record slot alone, the binary view and its
pointer have the GF product's dimensions, the CL part is the CL product's own record member,
and the M part is the reserved table's record member. -/
theorem addonMembersOf_bothProducts (keccak : full.keccak = none) (bigint : full.bigint = none)
    {g c : Ledger.Epoch1.ProductShape} (hgf : full.base.gf = some g) (hcl : full.base.cl = some c)
    (on : Schedule.Addon.xgf128.enabled cfg = true) (records : view.logRecords = g.recordBits)
    (digitCount : digits.layout.digitCount = g.digits)
    (p : ProductRecordMember O (BytecodeStatement host) c) (hp : parts .zbc = p.part)
    (hk : (parts .xkeccak).shapes = []) (hb : (parts .xbigint).shapes = [])
    (m : MTableMember O (BytecodeStatement host) full.base.reserved) (hm : parts .m = m.part) :
    AddonMembersOf full (Schedule.AddonClaims.ofParts parts off
      (some (Schedule.RecordSlot.alone .xgf128 (.inr rfl) on))) :=
  addonMembersOf_ofParts parts off _ (fun _ h => by cases h; exact .inr rfl) keccak bigint hk hb m
    hm (hostsInventory_alone_gf full parts off on hgf records digitCount)
    (ProductRecordMember.hostsInventory_cl parts off p hcl on hp)

/-- **With only the GF product, no Keccak partition and no Xbigint class, the add-on claims host
the shape's members** when the GF product holds the record slot alone, the binary view and its
pointer have the GF product's dimensions, the CL part hosts no claim, and the M part is the
reserved table's record member. -/
theorem addonMembersOf_gfOnly (keccak : full.keccak = none) (bigint : full.bigint = none)
    {g : Ledger.Epoch1.ProductShape} (hgf : full.base.gf = some g) (noCl : full.base.cl = none)
    (on : Schedule.Addon.xgf128.enabled cfg = true) (records : view.logRecords = g.recordBits)
    (digitCount : digits.layout.digitCount = g.digits)
    (hk : (parts .xkeccak).shapes = []) (hb : (parts .xbigint).shapes = [])
    (hc : (parts .zbc).shapes = [])
    (m : MTableMember O (BytecodeStatement host) full.base.reserved) (hm : parts .m = m.part) :
    AddonMembersOf full (Schedule.AddonClaims.ofParts parts off
      (some (Schedule.RecordSlot.alone .xgf128 (.inr rfl) on))) := by
  refine addonMembersOf_ofParts parts off _ (fun _ h => by cases h; exact .inr rfl) keccak bigint
    hk hb m hm (hostsInventory_alone_gf full parts off on hgf records digitCount)
    (ofParts_hostsInventory full parts off _ .zbc
      (fun _ h => by cases h; exact Schedule.Addon.noConfusion) ?_)
  rw [hc, addonInventory, noCl]
  rfl

/-- **With only the CL product, no Keccak partition and no Xbigint class, the add-on claims host
the shape's members** when the CL product holds the record slot alone, the binary view and its
pointer have the CL product's dimensions, the GF part hosts no claim, and the M part is the
reserved table's record member. -/
theorem addonMembersOf_clOnly (keccak : full.keccak = none) (bigint : full.bigint = none)
    {c : Ledger.Epoch1.ProductShape} (noGf : full.base.gf = none) (hcl : full.base.cl = some c)
    (on : Schedule.Addon.zbc.enabled cfg = true) (records : view.logRecords = c.recordBits)
    (digitCount : digits.layout.digitCount = c.digits)
    (hk : (parts .xkeccak).shapes = []) (hb : (parts .xbigint).shapes = [])
    (hg : (parts .xgf128).shapes = [])
    (m : MTableMember O (BytecodeStatement host) full.base.reserved) (hm : parts .m = m.part) :
    AddonMembersOf full (Schedule.AddonClaims.ofParts parts off
      (some (Schedule.RecordSlot.alone .zbc (.inl rfl) on))) := by
  refine addonMembersOf_ofParts parts off _ (fun _ h => by cases h; exact .inl rfl) keccak bigint
    hk hb m hm
    (ofParts_hostsInventory full parts off _ .xgf128
      (fun _ h => by cases h; exact Schedule.Addon.noConfusion) ?_)
    (hostsInventory_alone_cl full parts off on hcl records digitCount)
  rw [hg, addonInventory, noGf]
  rfl

end Members

end BinaryJoltQed.Piop.Composition.Full
