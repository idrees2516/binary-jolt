import BinaryJoltQed.Piop.Integer.Defs.Catalogue
import BinaryJoltQed.Piop.Integer.Defs.ProtocolSpec
import BinaryJoltQed.Piop.Integer.Records.Defs.Layout

/-!
# The front's arithmetic check over catalogue classes

The front checks the rank-one equations of every record slot modulo a prime $q$. Rust runs one
check over the M blocks and, in the Xbigint version, the ten Xbigint classes too. This file
states that check over any list of catalogue classes. The M layout is its default instance.

## Which M definitions fix the class list

Each row names an M-only definition of the front, where it lives, and what this file does.

| Definition | File | Decision |
|---|---|---|
| `IntegerSystem`, `modularFront`, `bitzFront`, `integerLanguage`, `bitQueryLanguage` | `Defs/Records`, `Defs/Protocol` | Already class-free. Reused unchanged. |
| `modularFrontRoundError`, `bitzFrontRoundError`, `IntegerSystem.jointDrawCount` | `Defs/ProtocolSpec` | Class-free. Their inputs equal the version's dimensions here. |
| `Block.opcode`, `MLayout.equationCount`, `MLayout.logBound` | `Records/Defs/Layout` | Generalized: `ClassLayout.equationCount`, `ClassLayout.logBound`. |
| `MLayout.slotForm`, `MLayout.ResidualBounded`, `MLayout.toIntegerSystem` | `Records/Defs/Layout` | Generalized over `CatalogueClass`. `MLayout.toClassLayout` is the M instance. |
| `IntegerClass.bitCoefficient`, `IntegerClass.formConstant`, `defectBits` | `Records/Defs/Class` | Generalized: `CatalogueClass.bitCoefficient`, `.formConstant`, `.defectBits`. |
| `MLayout.projectBit`, `decodedViews` | `Records/Defs/Layout`, `Records/Proofs/Layout/Forms` | Generalized: `ClassLayout.projectBit`, `CatalogueClass.decodedViews`. |
| `MLayout.Admitted`, `Placement`, `Rectangle`, `SharedTile`, `slotRecord`, `bitPosition` | `Records/Defs/Layout` | M-only. They model Rust's spans for M capacities. `ClassLayout` takes slot classes and bit positions as data. |
| `recordAt`, `MLayout.logicalVector`, `MRecord.logicalBit` | `Records/Defs/Layout`, `Records/Defs/Class` | M-only. Each family writes its own records. |
| `blockWeight`, `classBitWeight`, `perClassCoefficientAt`, `sharedCoefficientAt` | `Records/Defs/Layout` | M-only. They are Rust's fast weight evaluation. The check here uses `IntegerSystem.queryWeight`. |
| `Planner.constantForms` | `Defs/Planner` | M-only. It prices the planner and does not enter the check. |
| `SparseFront`, `Comparison`, `SignExtended` | `Records/Defs/Protocol`, `Records/Defs/Class` | M-only. Xbigint classes have no sparse checks. |
| `Spec.BitzPlan.toMLayout`, `Ledger.Epoch1.FrontShape` | `Spec/Defs/Plan`, `Ledger/Defs/Epoch1/Front` | M-only. `Ledger/Defs/Full/Arithmetic` already reads the version's dimensions. |
| `MOpcode.all`, `BitzVersion.catalogue` | `Records/Defs/Record`, `Defs/Catalogue` | Already version-aware. `ClassLayout.Admits` reads the version. |

Rust's front reads the layout's blocks and never their family, except in one check: the default
version rejects a layout with an Xbigint block.
`crates/binary-jolt-verifier/src/bitz/front.rs:366-413` (`verify_arithmetic_stream`),
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs:266-364` (`run`),
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426-473` (`IntegerLayout::from_bigint_plan`)

## Main definitions

* `CatalogueClass.bitCoefficient`, `.formConstant`, `.defectBits`, `.decodedViews`: what the
  check reads from a class.
* `CatalogueClass.EquationsHoldOn`, `CatalogueClass.FormsDecode`: the class's equations on view
  values, and the reading of its forms as those equations on decoded bits.
* `ClassLayout`: record slots of catalogue classes placed in a bit vector.
* `ClassLayout.toIntegerSystem`: the integer equations that the front checks.
* `BigintFormsDecode`: the Xbigint counterpart, proved as `bigintFormsDecode`
  (`Piop/Integer/Proofs/Bigint/Forms.lean`).
* `ClassLayout.Admits`, `ClassLayout.frontClasses`: the version check and the summary that
  prices the front.
* `classFrontError`: the front's soundness error, added up, in the front's dimensions.
* `Records.MLayout.toClassLayout`: an M layout as a class layout.

## Main statements

The statements are proved in `Piop/Integer/Proofs/Bigint/Front.lean`.
-/

namespace BinaryJoltQed.Piop.Integer

open scoped BigOperators ENNReal
open Records (MOpcode MLayout RankOneEquation ViewKind)
open Ext.Bigint (Call)

namespace CatalogueClass

/-- Whether the class is an M class. -/
def isM : CatalogueClass → Bool
  | .m _ => true
  | .bigint _ => false

/-- Whether the class is an Xbigint `MULMOD` class. -/
def isMulmod : CatalogueClass → Bool
  | .bigint (.mulmod _) => true
  | _ => false

/-- Whether the class is an Xbigint `INVMOD` class. -/
def isInvmod : CatalogueClass → Bool
  | .bigint (.invmod _) => true
  | _ => false

/-- **The coefficient of logical bit `bit`** in side `side` of equation `equation` of the
class. It is zero past the class's last equation.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::visit_bits` -/
def bitCoefficient : CatalogueClass → ℕ → FormSide → ℕ → ℤ
  | .m op => op.integerClass.bitCoefficient
  | .bigint call => Bigint.bitCoefficient call

/-- **The constant** of side `side` of equation `equation` of the class. It is zero past the
class's last equation.
`crates/binary-jolt-verifier/src/bitz/piop/claims.rs::block_constant` -/
def formConstant : CatalogueClass → ℕ → FormSide → ℤ
  | .m op => op.integerClass.formConstant
  | .bigint call => Bigint.formConstant call

/-- **The defect bound $D_c$ of the class**, in bits: twice the word width for M, 513 for
`MULMOD` and 512 for `INVMOD`.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` -/
def defectBits : CatalogueClass → ℕ
  | .m op => Records.defectBits op
  | .bigint (.mulmod _) => bigintDefectBits false
  | .bigint (.invmod _) => bigintDefectBits true

/-- The bit width of the view at position `view`, zero past the last view. -/
def viewWidthAt : CatalogueClass → ℕ → ℕ
  | .m op, view =>
      (op.integerClass.views[view]?.map (ViewKind.bitWidth op.integerClass.width)).getD 0
  | .bigint call, view => ((Bigint.viewKinds call)[view]?.map (Bigint.viewWidth call)).getD 0

/-- The logical offset of the view at position `view`. -/
def viewOffsetAt : CatalogueClass → ℕ → ℕ
  | .m op => op.integerClass.viewOffset
  | .bigint call => Bigint.viewOffset call

/-- **The views read back from logical bits.** View `view` is the number whose bit $i$ is
logical bit `offset + i`, for $i$ below the view's width. The bits need not come from a record. -/
def decodedViews (cls : CatalogueClass) (bits : ℕ → Bool) (view : ℕ) : ℕ :=
  ((List.range (cls.viewWidthAt view)).map fun i =>
    if bits (cls.viewOffsetAt view + i) then 2 ^ i else 0).sum

/-- **The class's equations hold on view values** `values`, over $\mathbb{Z}$. -/
def EquationsHoldOn (cls : CatalogueClass) (values : ℕ → ℕ) : Prop :=
  ∀ equation ∈ cls.equations,
    equation.left.eval values * equation.right.eval values = equation.output.eval values

/-- **The class's forms read its equations on decoded bits.** Read it as: the constant plus the
bit coefficients times the bits equals the side's form on the decoded views. The integer check
sees a class only through its constants and bit coefficients. This property turns that view back
into the class's equations. -/
def FormsDecode (cls : CatalogueClass) : Prop :=
  ∀ (equation : ℕ) (eqn : RankOneEquation) (side : FormSide) (bits : ℕ → Bool),
    cls.equations[equation]? = some eqn →
    cls.formConstant equation side + ∑ bit ∈ Finset.range cls.logicalBits,
      cls.bitCoefficient equation side bit * (if bits bit then 1 else 0) =
        (eqn.side side).eval (cls.decodedViews bits)

end CatalogueClass

/-- **Every Xbigint class reads its forms on decoded bits.** This is the Xbigint counterpart of
`Records.class_form_eval` for M classes. `bigintFormsDecode` proves it. -/
def BigintFormsDecode : Prop :=
  ∀ call : Call, (CatalogueClass.bigint call).FormsDecode

/-- **Record slots of catalogue classes placed in a bit vector.** There are $2^m$ slots and
$2^n$ bits. `blocks` lists the class of each block of slots, in block order. `slotClass` gives
the class of a slot, or nothing for an unused slot. `bitPosition slot bit` is the position of
logical bit `bit` of slot `slot`, if it has one.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout` -/
structure ClassLayout where
  /-- The base-two logarithm $m$ of the number of slots. -/
  logSlots : ℕ
  /-- The base-two logarithm $n$ of the number of bits. -/
  logBits : ℕ
  /-- The class of each block, in block order. -/
  blocks : List CatalogueClass
  /-- The class of each slot, nothing for an unused slot. -/
  slotClass : ℕ → Option CatalogueClass
  /-- The position of each logical bit of each slot. -/
  bitPosition : ℕ → ℕ → Option ℕ

namespace ClassLayout

variable (layout : ClassLayout)

/-- **The number $E$ of equation slots**: the most equations of a block's class, at least one.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`
(`equation_slots`) -/
def equationCount : ℕ :=
  max 1 ((layout.blocks.map fun cls => cls.equations.length).foldr max 0)

/-- Every layout has at least one equation slot. -/
theorem equationCount_pos : 0 < layout.equationCount :=
  Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- **The integer bound $D$**: the largest defect bound of a block's class.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`defect_bits`) -/
def logBound : ℕ :=
  (layout.blocks.map CatalogueClass.defectBits).foldr max 0

/-- **The form of one side of one equation of a slot**: the class's form with each logical bit
moved to its position. An unused slot carries the zero form. -/
def slotForm (equation : ℕ) (side : FormSide) (slot : ℕ) :
    AffineForm (Fin (2 ^ layout.logBits)) :=
  match layout.slotClass slot with
  | none => ⟨0, fun _ => 0⟩
  | some cls =>
      { constant := cls.formConstant equation side
        coefficient := fun position =>
          ∑ bit ∈ Finset.range cls.logicalBits,
            if layout.bitPosition slot bit = some position.val then
              cls.bitCoefficient equation side bit
            else 0 }

/-- **The residual bound of a layout**: on every assignment of the bits, every residual of every
slot is below $2^D$ in absolute value. -/
def ResidualBounded : Prop :=
  ∀ (bits : Fin (2 ^ layout.logBits) → Bool) (equation : Fin layout.equationCount)
    (slot : Fin (2 ^ layout.logSlots)),
    |(layout.slotForm equation .left slot).eval bits *
        (layout.slotForm equation .right slot).eval bits -
      (layout.slotForm equation .output slot).eval bits| < 2 ^ layout.logBound

/-- **The integer equations that the front checks** on a layout with the residual bound. -/
def toIntegerSystem (hBound : layout.ResidualBounded) : IntegerSystem where
  logRecords := layout.logSlots
  logBits := layout.logBits
  equationCount := layout.equationCount
  equationCount_pos := layout.equationCount_pos
  form equation side slot := layout.slotForm equation side slot
  logBound := layout.logBound
  residual_lt := hBound

/-- **Logical bit `bit` of slot `slot`** read from a bit vector at its position. It is false
when the bit has no position. -/
def projectBit (bits : Fin (2 ^ layout.logBits) → Bool) (slot bit : ℕ) : Bool :=
  match layout.bitPosition slot bit with
  | some position => if h : position < 2 ^ layout.logBits then bits ⟨position, h⟩ else false
  | none => false

/-- **Every used slot's class is a block's class.** Rust builds the slots from the blocks. -/
def SlotsInBlocks : Prop :=
  ∀ (slot : ℕ) (cls : CatalogueClass), layout.slotClass slot = some cls → cls ∈ layout.blocks

/-- **The version admits the layout**: a version without Xbigint classes sees only M blocks.
Rust rejects any other layout before the prime phase.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def Admits (version : BitzVersion) : Prop :=
  version.admitsXbigintClasses = false → ∀ cls ∈ layout.blocks, cls.isM = true

/-- **The summary of the blocks that prices the front**: the most equations and the largest
defect bound of the M blocks, and whether a `MULMOD` or `INVMOD` block is present. -/
def frontClasses : FrontClasses where
  mEquations := (layout.blocks.map fun cls => if cls.isM then cls.equations.length else 0).foldr
    max 0
  mDefectBits := (layout.blocks.map fun cls => if cls.isM then cls.defectBits else 0).foldr max 0
  mulmod := layout.blocks.any CatalogueClass.isMulmod
  invmod := layout.blocks.any CatalogueClass.isInvmod

end ClassLayout

/-- **The prime's share of the soundness error** at defect bound $D$: zero for a fixed prime,
and $k / P_{\mathrm{lower}} + 2^{-128}$ for a sampled one, with $k$ = `primeFactorCap` $L$ $D$.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites` -/
noncomputable def primeShare (source : PrimeSource) (logBound : ℕ) : ℝ≥0∞ :=
  match source with
  | .fixed .. => 0
  | .sampled interval _ =>
      (primeFactorCap interval.low logBound : ℝ≥0∞) / interval.primeCountLower +
        ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- **The front's soundness error, added up**, in the front's dimensions: the prime's share at
the defect bound, then `wideDrawAtom` per atom. The atoms are the joint draw's degree, two per
slot round, one for $\lambda$ and two per bit round. These are the charges of
`bitzFrontRoundError`, summed over the front's challenges.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::new` -/
noncomputable def classFrontError (version : BitzVersion) (classes : FrontClasses)
    (logSlots logBits : ℕ) (source : PrimeSource) : ℝ≥0∞ :=
  primeShare source (version.frontDefectBits classes) +
    ((version.jointDrawDegree classes logSlots + 2 * logSlots + 1 + 2 * logBits : ℕ) : ℝ≥0∞) *
      wideDrawAtom source.primeLow

/-- **An M layout as a class layout**: each block and each used slot gets its opcode's class.
The slots and bit positions are the M layout's. -/
def Records.MLayout.toClassLayout (layout : MLayout) : ClassLayout where
  logSlots := layout.logSlots
  logBits := layout.logBits
  blocks := layout.blocks.map fun block => .m block.opcode
  slotClass slot := (layout.slotRecord slot).map fun record => .m record.1
  bitPosition := layout.bitPosition

end BinaryJoltQed.Piop.Integer
