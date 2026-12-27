import BinaryJoltQed.Spec.Full.Epoch1.BaseAdmission

/-!
# The default native layout exists on admitted exponents

`Mirrors.choosePlacement` first asks for the default native layout, `NativeLayout.default`. Rust
selects it in `Layout::new` and rejects the header with `NoChunkLayout` when no chunk counts fit.
This module proves that the selection never fails once the exponents pass the domain checks. The
most chunks per address, twelve or one per bit, always fit one sheet. Today's instance passes the
domain checks, so its default native layout exists. No admission field is needed for it.

## Main results

* `Full.leastBy_isSome`: a nonempty list has a least item.
* `Full.NativeLayout.default_isSome`: admitted exponents have a default native layout.
* `defaultLayout_of_instance`: today's instance has a default native layout.
-/

namespace BinaryJoltQed.Full

/-- A left fold whose step keeps a value present keeps it present to the end. -/
private theorem foldl_isSome {α β : Type} (f : Option α → β → Option α)
    (step : ∀ a x, (f (some a) x).isSome = true) :
    ∀ (items : List β) (start : Option α), start.isSome = true →
      (items.foldl f start).isSome = true
  | [], _, present => present
  | x :: items, start, present => by
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp present
    exact foldl_isSome f step items _ (step a x)

/-- **A nonempty list has a least item.** `leastBy` returns `none` only on the empty list.

Read `leastBy_isSome key nonempty`. `nonempty` says the list has an item. -/
theorem leastBy_isSome {α : Type} (key : α → List ℕ) {items : List α} (nonempty : items ≠ []) :
    (leastBy key items).isSome = true := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  unfold leastBy
  rw [List.foldl_cons]
  exact foldl_isSome _
    (fun a x => by
      dsimp only
      split <;> rfl)
    rest _ (by rfl)

/-- Balanced digits at the most chunks exist for an address of 1 to 32 bits. The count is the
bit count up to twelve, then twelve. They need at most 68 indicator columns. -/
private theorem defaultColumns_most (bits : ℕ) (positive : 0 < bits) (small : bits ≤ 32) :
    ∃ columns, defaultColumns bits (min maxChunks bits) = some columns ∧ columns ≤ 68 := by
  have table : ∀ b < 33, 0 < b →
      ((defaultColumns b (min maxChunks b)).isSome = true ∧
        (defaultColumns b (min maxChunks b)).getD 0 ≤ 68) := by
    decide
  obtain ⟨found, bound⟩ := table bits (by omega) positive
  obtain ⟨columns, chosen⟩ := Option.isSome_iff_exists.mp found
  rw [chosen] at bound
  exact ⟨columns, chosen, by simpa using bound⟩

/-- **Admitted exponents have a default native layout.** Rust's chunk-count selection finds a
pair once the exponents pass `Layout::check_domain`. The pair of most chunks always qualifies.

Read `NativeLayout.default_isSome admitted`. `admitted` says the program-table exponent is in
`[1, 28]` and the RAM exponent in `[1, 32]`. At most twelve chunks per address then need at most
68 indicator columns each. Beside the 81 fixed columns they fit the 256 columns of one sheet.

`crates/binary-jolt-arith/src/layout.rs::chunk_counts`,
`crates/binary-jolt-arith/src/layout.rs::Layout::new_with_configuration` -/
theorem NativeLayout.default_isSome {logKBytecode logKRam : ℕ}
    (admitted : layoutExponentsAdmitted logKBytecode logKRam = true) :
    (NativeLayout.default logKBytecode logKRam).isSome = true := by
  have checks := admitted
  simp only [layoutExponentsAdmitted, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨bytecodeLow, bytecodeHigh⟩, ramLow⟩, ramHigh⟩ := checks
  have bytecodePositive : 0 < logKBytecode := of_decide_eq_true bytecodeLow
  have ramPositive : 0 < logKRam := of_decide_eq_true ramLow
  have bytecodeSmall : logKBytecode ≤ 28 := of_decide_eq_true bytecodeHigh
  have ramSmall : logKRam ≤ 32 := of_decide_eq_true ramHigh
  obtain ⟨bytecode, bytecodeColumns, bytecodeFew⟩ :=
    defaultColumns_most logKBytecode bytecodePositive (by omega)
  obtain ⟨ram, ramColumns, ramFew⟩ := defaultColumns_most logKRam ramPositive ramSmall
  have bytecodeCount : 1 ≤ min maxChunks logKBytecode :=
    Nat.le_min.mpr ⟨by decide, bytecodePositive⟩
  have ramCount : 1 ≤ min maxChunks logKRam := Nat.le_min.mpr ⟨by decide, ramPositive⟩
  have fits : Protocol.Layout.fixedColumns + bytecode + ram ≤ Protocol.Layout.width := by
    simp only [Protocol.Layout.fixedColumns, Protocol.Layout.width]
    omega
  unfold NativeLayout.default
  rw [admitted]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
  apply leastBy_isSome
  intro empty
  rw [List.flatMap_eq_nil_iff] at empty
  have row := empty (min maxChunks logKBytecode - 1) (List.mem_range.mpr (by omega))
  rw [List.filterMap_eq_nil_iff] at row
  have cell := row (min maxChunks logKRam - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_one_add_one_eq_of_pos bytecodeCount, Nat.sub_one_add_one_eq_of_pos ramCount,
    bytecodeColumns, ramColumns] at cell
  simp [fits] at cell

end BinaryJoltQed.Full

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **Today's instance has a default native layout.** Base admission checks the exponents, and
admitted exponents have one.

Read `defaultLayout_of_instance i`. This discharges the default-layout guard of
`Mirrors.choosePlacement` for today's instance.

`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain`,
`crates/binary-jolt-arith/src/layout.rs::chunk_counts` -/
theorem defaultLayout_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    (Full.NativeLayout.default core.logKBytecode core.logKRam.toNat).isSome = true :=
  Full.NativeLayout.default_isSome (layout_of_instance i).2

end BinaryJoltQed.Spec.Full.Epoch1
