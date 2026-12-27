import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.EarlyProducts

/-!
# The early members' positional columns and registered degrees

Rust stores each early member with a deduplicated column list and positional products. The Lean
members name their columns directly. This file proves the two readings agree, on values and on
round degrees.

## Main statements

* `positionalValue_registerTerms`: a member's value through positions is its terminal value.
* `memberBuilds_positionalValue`: the same for each of the five early members.
* `recordCallDegree_registerTerms`: Rust's call degree is `earlyDegree`.
* `claims_degrees`: the five hosted claims carry the degrees Rust registers.
* `earlyDegree_weightsTerms`, `earlyDegree_countTerms`, `earlyDegree_tableTerms`,
  `earlyDegree_groupFlagsTerms`: closed forms of four members' degrees.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial

variable {O : OracleBundle}

/-! ### Values through positions -/

/-- **A lookup survives appending.** If position `i` of `xs` holds `x`, so does position `i` of
`xs ++ extra`. -/
theorem getElem?_append_of_getElem?_eq {α : Type} {xs : List α} {i : ℕ} {x : α}
    (found : xs[i]? = some x) (extra : List α) : (xs ++ extra)[i]? = some x := by
  obtain ⟨bound, -⟩ := List.getElem?_eq_some_iff.1 found
  rw [List.getElem?_append_left bound]
  exact found

/-- **Registering a column** only appends to the list, and the returned position holds the
column. -/
theorem registerColumn_spec {wire : ℕ} (columns : List (EarlyColumn wire))
    (column : EarlyColumn wire) :
    (∃ extra, (registerColumn columns column).1 = columns ++ extra) ∧
      (registerColumn columns column).1[(registerColumn columns column).2]? = some column := by
  unfold registerColumn
  split
  · rename_i listed
    have bound := List.idxOf_lt_length_of_mem listed
    exact ⟨⟨[], (List.append_nil _).symm⟩,
      List.getElem?_eq_some_iff.2 ⟨bound, List.getElem_idxOf bound⟩⟩
  · exact ⟨⟨[column], rfl⟩, List.getElem?_concat_length⟩

/-- **Registering factors** only appends to the list. Reading the returned positions, in any
extension of the final list, gives back the factors' values. -/
theorem registerFactors_values {wire : ℕ} (value : EarlyColumn wire → F128)
    (columns factors : List (EarlyColumn wire)) :
    (∃ extra, (registerFactors columns factors).1 = columns ++ extra) ∧
      ∀ more, (registerFactors columns factors).2.map
          (fun i => (((registerFactors columns factors).1 ++ more).map value)[i]?.getD 0) =
        factors.map value := by
  induction factors generalizing columns with
  | nil => exact ⟨⟨[], (List.append_nil _).symm⟩, fun _ => rfl⟩
  | cons column rest ih =>
    obtain ⟨⟨first, firstEq⟩, looked⟩ := registerColumn_spec columns column
    obtain ⟨⟨later, laterEq⟩, values⟩ := ih (registerColumn columns column).1
    refine ⟨⟨first ++ later, ?_⟩, fun more => ?_⟩
    · simp only [registerFactors]
      rw [laterEq, firstEq, List.append_assoc]
    · simp only [registerFactors, List.map_cons, List.cons.injEq]
      refine ⟨?_, values more⟩
      rw [laterEq, List.append_assoc, List.getElem?_map,
        getElem?_append_of_getElem?_eq looked]
      rfl

/-- **Registering products** only appends to the list. Reading the positional products, in any
extension of the final list, gives back each product's value. -/
theorem registerTerms_values {wire : ℕ} (value : EarlyColumn wire → F128)
    (columns : List (EarlyColumn wire)) (terms : List (EarlyTerm wire)) :
    (∃ extra, (registerTerms columns terms).1 = columns ++ extra) ∧
      ∀ more, (registerTerms columns terms).2.map (fun t => t.coefficient *
          (t.factors.map fun i =>
            (((registerTerms columns terms).1 ++ more).map value)[i]?.getD 0).prod) =
        terms.map fun t => t.coefficient * (t.factors.map value).prod := by
  induction terms generalizing columns with
  | nil => exact ⟨⟨[], (List.append_nil _).symm⟩, fun _ => rfl⟩
  | cons term rest ih =>
    obtain ⟨⟨first, firstEq⟩, looked⟩ := registerFactors_values value columns term.factors
    obtain ⟨⟨later, laterEq⟩, values⟩ := ih (registerFactors columns term.factors).1
    refine ⟨⟨first ++ later, ?_⟩, fun more => ?_⟩
    · simp only [registerTerms]
      rw [laterEq, firstEq, List.append_assoc]
    · simp only [registerTerms, List.map_cons, List.cons.injEq]
      refine ⟨?_, values more⟩
      rw [laterEq, List.append_assoc, looked (later ++ more)]

/-- **A member's value through positions is its terminal value.**

Register the products `terms` from the column list `columns`, as Rust does. Read each column's
value into the resulting list. Then the positional products sum to `termsValue`, which reads the
named columns. This holds for any starting list, so for every early member.

`LinkCheck::terminal`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:326` -/
theorem positionalValue_registerTerms (P : EarlyPartition O) (columns : List (EarlyColumn P.wire))
    (terms : List (EarlyTerm P.wire)) (read : Fin P.wire → F128)
    (point : Fin P.recordBits → F128) :
    positionalValue ((registerTerms columns terms).1.map (P.columnValue read point))
        (registerTerms columns terms).2 =
      P.termsValue terms read point := by
  have values := (registerTerms_values (P.columnValue read point) columns terms).2 []
  rw [List.append_nil] at values
  exact congrArg List.sum values

/-- **Each early member's value through positions is its terminal value**, for the five members
in host order. For a Keccak partition, take `keccakEarlyPartition` and its `oneHotColumns`. -/
theorem memberBuilds_positionalValue (P : EarlyPartition O)
    (oneHotColumns : List (EarlyColumn P.wire)) (read : Fin P.wire → F128)
    (point : Fin P.recordBits → F128) :
    ∀ build ∈ memberBuilds P oneHotColumns,
      positionalValue ((registerTerms build.1 build.2).1.map (P.columnValue read point))
          (registerTerms build.1 build.2).2 =
        P.termsValue build.2 read point :=
  fun build _ => positionalValue_registerTerms P build.1 build.2 read point

/-! ### Degrees -/

/-- Registering factors keeps their number. -/
theorem length_registerFactors {wire : ℕ} (columns factors : List (EarlyColumn wire)) :
    (registerFactors columns factors).2.length = factors.length := by
  induction factors generalizing columns with
  | nil => rfl
  | cons column rest ih => simp only [registerFactors, List.length_cons, ih]

/-- Registering products keeps each product's factor count. -/
theorem map_length_registerTerms {wire : ℕ} (columns : List (EarlyColumn wire))
    (terms : List (EarlyTerm wire)) :
    (registerTerms columns terms).2.map (fun t => t.factors.length) =
      terms.map (fun t => t.factors.length) := by
  induction terms generalizing columns with
  | nil => rfl
  | cons term rest ih =>
    simp only [registerTerms, List.map_cons, length_registerFactors, ih]

/-- A right fold of `max` from `b` is `b` or the largest entry. -/
theorem foldr_max_eq (degrees : List ℕ) (b : ℕ) :
    degrees.foldr max b = max b (degrees.foldr max 0) := by
  induction degrees with
  | nil => exact (Nat.max_zero b).symm
  | cons x rest ih => rw [List.foldr_cons, List.foldr_cons, ih, Nat.max_left_comm]

/-- A left fold of `max` from `b` is `b` or the largest entry. -/
theorem foldl_max_eq (degrees : List ℕ) :
    ∀ b : ℕ, degrees.foldl max b = max b (degrees.foldr max 0) := by
  induction degrees with
  | nil => exact fun b => (Nat.max_zero b).symm
  | cons x rest ih =>
    intro b
    rw [List.foldl_cons, ih, List.foldr_cons, Nat.max_assoc]

/-- A fold of `max` over two lists is the larger of the two folds. -/
theorem foldr_max_append (first second : List ℕ) (b : ℕ) :
    (first ++ second).foldr max b = max (first.foldr max b) (second.foldr max b) := by
  rw [List.foldr_append, foldr_max_eq first (second.foldr max b), foldr_max_eq first b,
    foldr_max_eq second b]
  omega

/-- **Rust's call degree is `earlyDegree`.** Registering a member's products keeps every factor
count, and Rust folds the counts with `max` from one.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::degrees` -/
theorem recordCallDegree_registerTerms {wire : ℕ} (columns : List (EarlyColumn wire))
    (terms : List (EarlyTerm wire)) :
    recordCallDegree (registerTerms columns terms).2 = earlyDegree terms := by
  unfold recordCallDegree earlyDegree
  rw [map_length_registerTerms, foldl_max_eq, foldr_max_eq _ 1]

/-- A member shape's degrees, as a list: `earlyDegree` on every record round. -/
theorem ofFn_termsShape_degrees (P : EarlyPartition O) (terms : List (EarlyTerm P.wire))
    (outputCount : ℕ) :
    List.ofFn (P.termsShape terms outputCount).degrees =
      List.replicate P.recordBits (earlyDegree terms) :=
  List.ofFn_const P.recordBits (earlyDegree terms)

/-- **The five early claims carry the degrees Rust registers.** Each claim's round degrees, as a
list, are the call degree Rust computes for that member, on every record round.

For a Keccak partition, take `keccakEarlyPartition` and its `oneHotColumns`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_checks` -/
theorem claims_degrees (P : EarlyPartition O) (oneHotColumns : List (EarlyColumn P.wire))
    (start : ℕ) :
    (P.claims start).map (fun claim => List.ofFn claim.shape.degrees) =
      registeredDegrees P oneHotColumns := by
  show [List.ofFn (P.termsShape P.weightsTerms 0).degrees,
      List.ofFn (P.termsShape P.countTerms 0).degrees,
      List.ofFn (P.termsShape P.tableTerms 0).degrees,
      List.ofFn (P.termsShape P.oneHotTerms 0).degrees,
      List.ofFn (P.termsShape P.groupFlagsTerms P.wire).degrees] =
    [List.replicate P.recordBits (recordCallDegree (registerTerms [] P.weightsTerms).2),
      List.replicate P.recordBits (recordCallDegree (registerTerms [] P.countTerms).2),
      List.replicate P.recordBits (recordCallDegree (registerTerms [] P.tableTerms).2),
      List.replicate P.recordBits (recordCallDegree (registerTerms oneHotColumns P.oneHotTerms).2),
      List.replicate P.recordBits (recordCallDegree (registerTerms [] P.groupFlagsTerms).2)]
  simp only [ofFn_termsShape_degrees, recordCallDegree_registerTerms]

/-! ### Closed forms -/

/-- **`LinkTable` has degree two**: the equality column times one flag. -/
theorem earlyDegree_tableTerms (P : EarlyPartition O) : earlyDegree P.tableTerms = 2 := rfl

/-- **`GroupFlags` has degree three**: the equality column times both flags. -/
theorem earlyDegree_groupFlagsTerms (P : EarlyPartition O) :
    earlyDegree P.groupFlagsTerms = 3 := rfl

/-- **`LinkWeights` has the longest path's read count plus two**, and at least one. The two are
the equality column and a flag. -/
theorem earlyDegree_weightsTerms (P : EarlyPartition O) :
    earlyDegree P.weightsTerms = max 1 ((P.paths.map fun path => path.length + 2).foldr max 0) := by
  have lengths : P.weightsTerms.map (fun t => t.factors.length) =
      P.paths.map (fun path => path.length + 2) ++ P.paths.map (fun path => path.length + 2) := by
    simp only [EarlyPartition.weightsTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_map]
    congr 1 <;> exact List.map_congr_left fun path _ => by
      simp only [Function.comp_apply, List.length_cons, List.length_map]
  rw [earlyDegree, lengths, foldr_max_append, foldr_max_eq _ 1, Nat.max_self]

/-- **`LinkCount` has the longest path's read count plus one**, and at least one. The one is a
flag; `LinkCount` has no equality column. -/
theorem earlyDegree_countTerms (P : EarlyPartition O) :
    earlyDegree P.countTerms = max 1 ((P.paths.map fun path => path.length + 1).foldr max 0) := by
  have lengths : P.countTerms.map (fun t => t.factors.length) =
      P.paths.map (fun path => path.length + 1) ++ P.paths.map (fun path => path.length + 1) := by
    simp only [EarlyPartition.countTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_map]
    congr 1 <;> exact List.map_congr_left fun path _ => by
      simp only [Function.comp_apply, List.length_cons, List.length_map]
  rw [earlyDegree, lengths, foldr_max_append, foldr_max_eq _ 1, Nat.max_self]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
