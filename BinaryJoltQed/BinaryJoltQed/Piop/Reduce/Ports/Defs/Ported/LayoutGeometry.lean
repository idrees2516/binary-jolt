import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.EndpointReads

/-!
# The geometry of a ported family from its pointer layouts

This file joins the derivations of `Layouts.lean` into one `PortedGeometry`: the generic
constructor `PortedGeometry.ofLayouts`, which a Keccak partition and an Xbigint class both use.

The members read their columns at the family's endpoint. The first member sends one field per
group of the endpoint plan (`EndpointPlan.lean`): the linear part of the group's first key. A
reader takes its key's field and adds the key's public constant (`readerValue`). A key in no
group reads its constant alone. That is right for a candidate the plan skips as constant, under
the law `AliasesShareLinearParts`. For a key that is not a candidate, it is only a fallback. A
selector is a flag field or a public tile. A digit whose direct read is a head entry reads that
entry's field.

The committed indicator columns are an input, and need not be one-hot. Each field is a linear
part on those columns. Each summand column is the value of the same read on them, its linear part
plus its constant (`PortedLayouts.digitValue`). The claims of the earlier stages, the round
degrees, the digit shapes of the plan and Rust's symbolic support and alias tests are inputs.

The honest pointers of the records (`PortedRecords`) do not enter the geometry. They give the
honest indicator columns (`PortedRecords.indicator`). The law `PortedRecords.Encodes` says the
committed columns are those, which the record check must prove.

## Main definitions

* `PortedRecords`, `PortedClaims`, `PortedDegrees`: the honest pointers, the earlier claims and
  the round degrees.
* `PortedRecords.indicator`: the honest indicator columns of the records' pointers.
* `PortedRecords.Encodes`: the committed indicator columns encode the records' pointers.
* `PortedPlan`, `PortedPlan.groups`: the inputs of the endpoint plan, and its sent fields.
* `PortedEnd.tail`, `PortedPlan.read`: the endpoint's point, and a reader's value.
* `PortedLayouts.paddingRead`, `weighedPadding`: a digit's padding read, and the weighed sum.
* `PortedGeometry.ofLayouts`: the geometry of a family from its layouts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- The carry entering digit `k` of a head path: zero into the first digit. -/
def pathCarryIn (path : List Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => path.getD k false

/-- **The honest pointers of a family's records**: the cycle $\sigma(g)$ and the base
$A_\pi(g)$ of each record, as numbers.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortFamily` -/
structure PortedRecords (O : OracleBundle) (recordBits ports : ℕ) where
  /-- The cycle pointer of each record. -/
  cycle : O.Data → Vertex recordBits → ℕ
  /-- The base of port `π` of each record, a RAM word index. -/
  base : O.Data → Fin ports → Vertex recordBits → ℕ

/-- **The claims of the earlier stages** that the members' targets read.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::members` -/
structure PortedClaims (S : Type) where
  /-- The fold $\gamma_{0,P}$ of the virtual read view. -/
  virtualFold : S → F128
  /-- The access target $RA_P(a_{\rm ram}, r_4)$. -/
  accessClaim : S → F128
  /-- The written share $WA_P(a_{\rm ram}, b, r_5)$. -/
  writtenShare : S → F128
  /-- The protected share $WA_P(a_{\rm ram}, b, r_4)$. -/
  protectedShare : S → F128
  /-- The increment claim $c_{\Delta,P}$ that the bridge sent. -/
  residualClaim : S → F128

/-- **The round degrees of the four members**, derived elsewhere from the column scopes.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::MemberPlan::degrees_for` -/
structure PortedDegrees (laneBits recordBits : ℕ) where
  /-- The access member's degrees. -/
  access : Fin (laneBits + recordBits) → ℕ
  /-- The write member's degrees. -/
  write : Fin (laneBits + recordBits) → ℕ
  /-- The bounds member's degrees. -/
  bounds : Fin recordBits → ℕ
  /-- The one-hot member's degrees. -/
  oneHot : Fin recordBits → ℕ

namespace PortedLayouts

variable {O : OracleBundle} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports)

/-- The carry paths of the head of port `π`. -/
def paths (π : Fin ports) : List (List Bool) :=
  headPaths (layouts.portLaneBits π) (layouts.baseWidths π)

/-- The generating digits of the bound on port `π` with `words` words. -/
def generators (π : Fin ports) (words : ℕ) : List ℕ :=
  boundGenerators (layouts.baseWidths π) words

/-- **The unweighted padding read of digit `u` of a base value**: $1 + e_u(0)$, which is one
when the digit is nonzero and zero otherwise. Rust weighs it by the digit's padding draw.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding` -/
def paddingRead (widths : List ℕ) (base u : ℕ) : F128 :=
  if digitOf widths base u = 0 then 0 else 1

/-- **The padding read $G_\pi$ of a base value**: $\sum_u \beta''_u\,(1 + e_u(0))$, each digit's
padding read weighed by its padding draw among the family's mirror draws `draws`.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables` -/
def weighedPadding (draws : Fin layouts.mirrorDraws → F128) (π : Fin ports) (base : ℕ) :
    F128 :=
  ∑ u, draws (layouts.paddingSlotOf π u) * paddingRead (layouts.baseWidths π) base u

end PortedLayouts

/-- **The honest indicator columns of the records' pointers**: on record `g`, the column of
value `v` of digit `u` is one when the pointer's digit `u` is `v`, and zero otherwise.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def PortedRecords.indicator {O : OracleBundle} {recordBits ports : ℕ}
    (records : PortedRecords O recordBits ports) (layouts : PortedLayouts ports) (data : O.Data)
    (pointer : PointerOf) (u : ℕ) (g : Vertex recordBits) (v : ℕ) : F128 :=
  let value := match pointer with
    | .cycle => records.cycle data g
    | .base π => if h : π < ports then records.base data ⟨π, h⟩ g else 0
  if digitOf (layouts.pointerWidths pointer) value u = v then 1 else 0

/-- **The committed indicator columns encode the records' pointers**: on every record, digit
and data, the columns are one at the pointer's digit and zero elsewhere.

How to read it. This is one-hot plus digit consistency. Each digit's columns are one-hot, and
the hot value is the digit of the record's pointer. It covers the cycle pointer and every base.

What Rust checks. The family's `PortOneHot` member checks the mirror certificate of each base
against the committed digit columns. It walks the bases only, so it covers no digit of the cycle
pointer. Another stage certifies the cycle pointer, and which one depends on the family.
* A Keccak partition: the Keccak link stage builds the cycle pointer's certificate at the link
  point $r_3$ (`link/members.rs::KeccakPortShape::members`, `:178-202`). Its `OneHot` record
  member reads the certified digits of the cycle layout, each with its mirror column. It also
  reads the cycle's padding blocks, which enter with the record's two flag columns
  (`link/pointer.rs::mirror_terms`).
  It is weighted at the record point with target zero, so it binds every record row.
* An Xbigint class: the family's cycle layout is the class's record pointer. The bigint record
  reduction certifies that pointer at $r_3$ with `PointerCertificate::bigint`, over the class's
  record rectangles and its live count
  (`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare`,
  `:141-167`). The record reduction's terminal reads that certificate
  (`bigint_record.rs::BigintRecordReduction::terminal`, `:289-301`). In Lean this is
  `Bigint.RecordReduction.certificateSound`.
* A straddle family: the straddle members certify the cycle pointer.

`RecordCheck::one_hot` is the same certificate for one pointer; only tests call it. This
development does not yet state these checks for a ported family, so the law is a premise of the
honest specialization only.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::one_hot`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_certificate`,
`stages/link/keccak_port/link/members.rs::KeccakPortShape::members`, `:136` (its use),
`:178-202` (the `OneHot` member),
`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::port_family`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare`,
`:141-167`,
`bigint_record.rs::BigintRecordReduction::terminal`, `:289-301`,
`bigint_record/terminal.rs::PointerCertificate::bigint`,
`stages/reduce/ports/straddle/members.rs::PortFamily::plan_straddle`, `:108` (the cycle
certificate of a straddle family),
`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::one_hot`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def PortedRecords.Encodes {O : OracleBundle} {recordBits ports : ℕ}
    (records : PortedRecords O recordBits ports) (layouts : PortedLayouts ports)
    (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128) : Prop :=
  ∀ data, indicator data = records.indicator layouts data

/-- **The inputs of a family's endpoint plan** that this file does not derive.

How to read it. `shape` lists the reads of each base digit, the cycle endpoints read and the
padded ports. `constantRead` and `aliasClass` are Rust's symbolic support and alias tests; the
law `AliasesShareLinearParts` says what they mean. `source f` is the selector of flavour `f`.
`origin` is the RAM's lowest address divided by eight. `linked` is the batch's link flag: some
router link carries a class weight. Rust computes it once per batch and passes it to every
family's read plan.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`batch/geometry.rs::port_schedule_with_links_cached` -/
structure PortedPlan (recordBits flavours ports : ℕ) where
  /-- The reads of each base digit, the cycle endpoints and the padded ports. -/
  shape : EndpointShape ports
  /-- Whether a key's linear part has empty support. -/
  constantRead : EndpointKey → Bool
  /-- A key's alias class within its digit. -/
  aliasClass : EndpointKey → Option ℕ
  /-- The selector of each flavour: its flag field or a public tile. -/
  source : Fin flavours → SelectorSource recordBits
  /-- The RAM's word origin. -/
  origin : ℕ
  /-- Whether the batch has a class link, so families read the link cycle $r_3$. -/
  linked : Bool

/-- Whether a selector is a public tile. -/
def SelectorSource.isTile {recordBits : ℕ} : SelectorSource recordBits → Bool
  | .flag => false
  | .tile _ => true

namespace PortedPlan

variable {recordBits flavours ports : ℕ} (plan : PortedPlan recordBits flavours ports)

/-- **Whether the family's selector is a live tile**: every flavour's selector is a public
tile. Rust's selector is one choice for the whole family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::Selector` -/
def tiled : Bool :=
  decide (∀ f, (plan.source f).isTile = true)

/-- **The cycle endpoints the family reads**: `EndpointShape.places` at the batch's link flag
and the family's selector. -/
def cyclePlaces : List CyclePlace :=
  plan.shape.places plan.linked plan.tiled

/-- **The sent fields of the family**: the groups of the candidate reads, in Rust's order. The
word forms and the sent flags come from the lowering, and the cycle digits from the layouts.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
def groups (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) : List EndpointGroup :=
  groupCandidates plan.constantRead plan.aliasClass
    (plan.shape.candidates plan.cyclePlaces (wordForms words routes).length
      (sentFlags plan.source words)
      layouts.cycleWidths.length)

/-- The head entry that is the direct read of digit `u` of port `π`, if the plan says one is. -/
def directHead (π : ℕ) (u : ℕ) : Option (Bool × Bool) :=
  if h : π < ports then ((plan.shape.chunks ⟨π, h⟩)[u]?).bind (·.directHead) else none

end PortedPlan

/-- **The last `n` coordinates of the endpoint's host point**, zero where the point is short. -/
def PortedEnd.tail (endpoint : PortedEnd) (n : ℕ) : Fin n → F128 :=
  fun i => endpoint.hostPoint.getD (endpoint.hostPoint.length - n + i) 0

namespace PortedPlan

variable {laneBits recordBits flavours ports : ℕ} (plan : PortedPlan recordBits flavours ports)
  (layouts : PortedLayouts ports) (points : PortedPoints) (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)

/-- **A key's public constant at the endpoint**: its constant table over the lanes, extended to
the grid and evaluated at the member's point. -/
def endpointConstant (endpoint : PortedEnd) (key : EndpointKey) : F128 :=
  MvPolynomial.eval (endpoint.tail (laneBits + recordBits))
    (gridColumn (records := recordBits) fun lane _ =>
      layouts.keyConstant points plan.origin key lane)

/-- **A reader's value at the endpoint**: the field of the key's group plus the key's constant.

`ports/endpoint.rs::endpoint_values_for_verifier` -/
def read (endpoint : PortedEnd) (key : EndpointKey) : F128 :=
  readerValue (plan.groups layouts words routes)
    (plan.endpointConstant (laneBits := laneBits) layouts points endpoint) endpoint.fields key

end PortedPlan

/-- **The geometry of a ported family from its pointer layouts.**

How to read it. `layouts` is what `PortFamily::new` takes, and `points` the points drawn before
the reduction. `indicator` gives the committed indicator columns of the pointers' digits, on any
data, one-hot or not. `words`, `selector` and `increment` are the lowering's, which the
endpoint also carries. `routes` says which ports have an output view: only those have a word
form, and an unrouted port's word value is zero. `plan` holds the inputs of the endpoint plan, and
`pointBits` the trailing host coordinates. `claims` and `degrees` come from elsewhere. The
fields are the linear parts of the plan's groups on the committed indicator columns. Each summand
column is the value of the same read on those columns (`digitValue`). On columns that encode
pointers, the columns are those of `Layouts.lean` (`ofLayouts_cycle_of_encodes` and its
siblings).

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortFamily::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new` -/
def PortedGeometry.ofLayouts {O : OracleBundle} {S : Type}
    {laneBits recordBits flavours ports : ℕ} (layouts : PortedLayouts ports)
    (points : PortedPoints) (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (selector : O.Data → Fin flavours → Vertex recordBits → F128)
    (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
    (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
    (degrees : PortedDegrees laneBits recordBits) :
    PortedGeometry O S laneBits recordBits flavours ports where
  protects := layouts.protects
  mirrorDraws := layouts.mirrorDraws
  pointBits := pointBits
  fieldCount := (plan.groups layouts words routes).length
  fieldValues data draws point i := MvPolynomial.eval point
    (gridColumn (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
      (indicator data) draws ((plan.groups layouts words routes).get i).first))
  virtualFold := claims.virtualFold
  accessClaim := claims.accessClaim
  writtenShare := claims.writtenShare
  protectedShare := claims.protectedShare
  residualClaim := claims.residualClaim
  cycleChunks := layouts.cycleWidths.length
  cycle data e u g := layouts.digitValue points plan.origin 0 (indicator data) (.cycle e.place u) g
  headTerms π := (layouts.paths π).length
  headFactors π _ := (layouts.baseWidths π).length
  head data π t k lane g :=
    let path := (layouts.paths π).get t
    layouts.digitValue points plan.origin (vertexIndex lane) (indicator data)
      (.head π k (pathCarryIn path k) (path.getD k false)) g
  boundProducts f π := (layouts.generators π (words f π)).length
  boundFactors f π j := (layouts.baseWidths π).length - (layouts.generators π (words f π)).get j
  carry data f π j k g :=
    let u := (layouts.generators π (words f π)).get j + k
    layouts.digitValue points plan.origin 0 (indicator data)
      (.carry π u (k.val == 0) (boundAddend (layouts.baseWidths π) (words f π) u)) g
  baseChunks π := (layouts.baseWidths π).length
  baseMirrored π u := (layouts.baseWidths π).get u != 1
  baseDirect data π u g := layouts.digitValue points plan.origin 0 (indicator data) (.direct π u) g
  baseMirror data π u g := layouts.digitValue points plan.origin 0 (indicator data) (.mirror π u) g
  basePadded π := plan.shape.padded π
  basePadding data π u g :=
    (layouts.digitReadOf (.base π) u paddingWeight).value (indicator data (.base π) u g)
  mirrorSlot := layouts.mirrorSlotOf
  paddingSlot := layouts.paddingSlotOf
  mirrorTarget _ π u := Protocol.mirrorTarget fun i : Fin (digitWidth (layouts.baseWidths π) u) =>
    points.address (digitStart (layouts.baseWidths π) u + i)
  paddingFlavours π := Finset.univ.filter fun f => 0 < words f π
  selectorValue e f := match plan.source f with
    | .flag => plan.read (laneBits := laneBits) layouts points words routes e (.flag f)
    | .tile table => MvPolynomial.eval (e.tail recordBits) (recordColumn table)
  wordValue e f π := if routes f π then
      plan.read (laneBits := laneBits) layouts points words routes e
        (.word ((wordForms words routes).idxOf (π.val, words f π)))
    else 0
  cycleValue e p u := plan.read (laneBits := laneBits) layouts points words routes e (.cycle p.place u)
  headValue e π t k :=
    let path := (layouts.paths π).get t
    plan.read (laneBits := laneBits) layouts points words routes e
      (.head π k (pathCarryIn path k) (path.getD k false))
  carryValue e f π j k :=
    let u := (layouts.generators π (words f π)).get j + k
    plan.read (laneBits := laneBits) layouts points words routes e
      (.carry π u (k.val == 0) (boundAddend (layouts.baseWidths π) (words f π) u))
  directValue e π u := match plan.directHead π u with
    | some (cin, cout) => plan.read (laneBits := laneBits) layouts points words routes e
      (.head π u cin cout)
    | none => plan.read (laneBits := laneBits) layouts points words routes e (.direct π u)
  mirrorValue e π u := plan.read (laneBits := laneBits) layouts points words routes e (.mirror π u)
  paddingValue e π := plan.read (laneBits := laneBits) layouts points words routes e (.padding π)
  accessDegrees := degrees.access
  writeDegrees := degrees.write
  boundsDegrees := degrees.bounds
  oneHotDegrees := degrees.oneHot

end BinaryJoltQed.Piop.Reduce.Ports.Ported
