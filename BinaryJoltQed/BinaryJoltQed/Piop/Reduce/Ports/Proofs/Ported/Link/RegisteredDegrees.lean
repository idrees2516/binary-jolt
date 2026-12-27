import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.BlockReads
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.EarlyProducts

/-!
# The early members' registered degrees do not depend on the draws

Rust registers the five early members' round degrees from a template. It builds the members with
zero draws, a zero lane, a zero mirror constant and a zero cycle point $r_3$. The degrees it
registers must be those of the members the verifier later checks. This file proves that the
model's factor lists, and so the registered degrees, depend only on the shape and the record
bits. It also gives `OneHot`'s degree in closed form.

## Why $r_3$ does not matter in Rust

The model's cycle paths are a field of `KeccakEarlyShape`, so they take no point. In Rust they
are `pointer.factor.products()`
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members`).
That method reads the factor's plan only
(`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactor::products`;
`shifted.rs::PointerFactorPlan::products`). The plan is built from the cycle layout alone
(`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new`).
Binding it at $r_3$ copies it unchanged
(`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::bind_with_tables`).
The point only sets the reads' weights. `OneHot`'s columns come from the layout's certified
chunks and the block count. Rust's call degree counts factors and ignores coefficients
(`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::degrees`).

## Main statements

* `memberBuilds_factors`: the five members' columns and factor lists ignore draws and inputs.
* `registeredDegrees_keccakEarlyPartition`: so do the degrees Rust registers.
* `earlyDegree_oneHotTerms`: `OneHot` has degree 3, or 1 with nothing certified and no blocks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial

variable {O : OracleBundle}

/-! ### Degrees from the zero-draw template -/

/-- **The five members' columns and factor lists ignore the draws and the inputs.** Two Keccak
partitions with the same shape build the same column orders and factor lists. Only the
coefficients differ.

So the template Rust builds with zero draws and a zero lane has the factors of the real members.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::link_template` -/
theorem memberBuilds_factors (shape : KeccakEarlyShape) (draws draws' : KeccakEarlyDraws shape)
    {rows cols rows' cols' : ℕ} (link : KeccakEarlyLink O shape.wire rows cols)
    (link' : KeccakEarlyLink O shape.wire rows' cols') (columns : List (EarlyColumn shape.wire)) :
    (memberBuilds (keccakEarlyPartition shape draws link) columns).map
        (fun build => (build.1, build.2.map EarlyTerm.factors)) =
      (memberBuilds (keccakEarlyPartition shape draws' link') columns).map
        (fun build => (build.1, build.2.map EarlyTerm.factors)) := by
  simp [memberBuilds, keccakEarlyPartition, EarlyPartition.weightsTerms,
    EarlyPartition.countTerms, EarlyPartition.tableTerms, EarlyPartition.groupFlagsTerms,
    KeccakEarlyShape.oneHotTerms, List.map_flatMap, Function.comp_def]

/-- The registered degrees read only the record bits and each member's factor lists. -/
theorem registeredDegrees_eq_factors (P : EarlyPartition O)
    (columns : List (EarlyColumn P.wire)) :
    registeredDegrees P columns =
      ((memberBuilds P columns).map fun build => (build.1, build.2.map EarlyTerm.factors)).map
        fun build => List.replicate P.recordBits ((build.2.map List.length).foldr max 1) := by
  simp only [registeredDegrees, List.map_map]
  refine List.map_congr_left fun build _ => ?_
  simp only [Function.comp_apply, recordCallDegree_registerTerms, earlyDegree, List.map_map]
  rfl

/-- **The degrees Rust registers ignore the draws and the inputs.** Two Keccak partitions with
the same shape and the same record bits register the same round degrees.

Rust registers the degrees of the members built with zero draws, a zero lane and a zero cycle
point. This theorem says those are the degrees of the members built with the real draws.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_checks`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Group::records` -/
theorem registeredDegrees_keccakEarlyPartition (shape : KeccakEarlyShape)
    (draws draws' : KeccakEarlyDraws shape) {rows cols rows' cols' : ℕ}
    (link : KeccakEarlyLink O shape.wire rows cols)
    (link' : KeccakEarlyLink O shape.wire rows' cols')
    (bits : link.recordBits = link'.recordBits) (columns : List (EarlyColumn shape.wire)) :
    registeredDegrees (keccakEarlyPartition shape draws link) columns =
      registeredDegrees (keccakEarlyPartition shape draws' link') columns := by
  have sameBits : (keccakEarlyPartition shape draws link).recordBits =
      (keccakEarlyPartition shape draws' link').recordBits := bits
  rw [registeredDegrees_eq_factors (keccakEarlyPartition shape draws link) columns,
    registeredDegrees_eq_factors (keccakEarlyPartition shape draws' link') columns,
    memberBuilds_factors shape draws draws' link link', sameBits]
  -- The two sides differ only in how the column type names the wire count.
  rfl

/-! ### `OneHot` in closed form -/

/-- `OneHot`'s factor counts: three per certified chunk, one for the constant, and two, three and
three per padding piece. -/
theorem oneHotTerms_factorCounts (shape : KeccakEarlyShape)
    (mirror : Fin shape.cycleChunks → F128) (constant : F128) :
    (shape.oneHotTerms mirror constant).map (fun t => t.factors.length) =
      (List.finRange shape.certified.length).map (fun _ => 3) ++
        1 :: (List.finRange shape.blocks).flatMap fun _ => [2, 3, 3] := by
  simp [KeccakEarlyShape.oneHotTerms, List.map_flatMap, Function.comp_def]

/-- A fold of `max` over threes from `a ≤ 3` is `a` on no entries and three otherwise. -/
theorem foldr_max_map_three {α : Type} (entries : List α) (a : ℕ) (small : a ≤ 3) :
    (entries.map fun _ => 3).foldr max a = if entries = [] then a else 3 := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.foldr_cons, ih, List.cons_ne_nil, ↓reduceIte]
    split <;> omega

/-- A fold of `max` over the padding counts from `a ≤ 3` is `a` on no pieces and three
otherwise. -/
theorem foldr_max_padding {α : Type} (entries : List α) (a : ℕ) (small : a ≤ 3) :
    (entries.flatMap fun _ => [2, 3, 3]).foldr max a = if entries = [] then a else 3 := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, ih,
      List.cons_ne_nil, ↓reduceIte]
    split <;> omega

/-- `List.finRange n` is empty exactly when `n` is zero. -/
theorem finRange_eq_nil_iff (n : ℕ) : List.finRange n = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, List.length_finRange]

/-- **`OneHot` has degree three**, or one when nothing is certified and there are no padding
pieces. A certified chunk gives $\beta_i \cdot \mathrm{eq} \cdot A_i \cdot \bar A_i$, and a
padding piece gives $\mathrm{eq} \cdot G_b \cdot Fl_f$. With neither, only the constant
$c \cdot \mathrm{eq}$ is left.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirror_terms` -/
theorem earlyDegree_oneHotTerms (shape : KeccakEarlyShape)
    (mirror : Fin shape.cycleChunks → F128) (constant : F128) :
    earlyDegree (shape.oneHotTerms mirror constant) =
      if shape.certified = [] ∧ shape.blocks = 0 then 1 else 3 := by
  rw [earlyDegree, oneHotTerms_factorCounts, List.foldr_append, List.foldr_cons,
    foldr_max_padding _ 1 (by omega)]
  rw [foldr_max_map_three _ _ (by split <;> omega)]
  simp only [finRange_eq_nil_iff, List.length_eq_zero_iff]
  by_cases certified : shape.certified = [] <;> by_cases blocks : shape.blocks = 0 <;>
    simp [certified, blocks]

/-- **The degree Rust registers for `OneHot`** is three, or one when nothing is certified and
there are no padding pieces, on every record round.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_checks` -/
theorem recordCallDegree_oneHot (shape : KeccakEarlyShape)
    (mirror : Fin shape.cycleChunks → F128) (constant : F128)
    (columns : List (EarlyColumn shape.wire)) :
    recordCallDegree (registerTerms columns (shape.oneHotTerms mirror constant)).2 =
      if shape.certified = [] ∧ shape.blocks = 0 then 1 else 3 := by
  rw [recordCallDegree_registerTerms, earlyDegree_oneHotTerms]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
