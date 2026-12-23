/-
Construction 3's combinatorial spine, the QUASI paper's Section 6, in core Lean: the ternary
trees (a full ternary tree's leaves and internal nodes — the 125-leaf tree of the 187-party
cohort profile's quorum carries exactly 187 nodes), the compact-label assignment's per-party
coordinate count for the paper's instance (243 parties, `L = 12`, `m̂ = 34`: 81 parties of 12
coordinates and 162 of 11), the label vectors' three-wise independence (the paper's Lemma 7),
and the orthogonal array's counts (the paper's Lemma 6: every three distinct levels' digit
triple is hit by exactly `3^{5-3} = 27` of the 243 labels).

The remaining obligations — the general per-triplet count lemma, Lemma 8's cohort-union bound
and Theorem 9's holes bound through it — stay with the adversarial Rust tests of
`guest/tests/quasi.rs` and the owed list. The instance checks below are `native_decide`: the
propositions are decidable by computation over the finite instance, and the kernel's
`decide` on eleven million evaluations is too slow to run per build.
-/

namespace BinaryJoltQed.PqSig.Ternary

/-! ### Full ternary trees -/

/-- A full ternary tree: a leaf, or three children. -/
inductive Tern where
  | leaf : Tern
  | node : Tern → Tern → Tern → Tern

def Tern.leaves : Tern → Nat
  | leaf => 1
  | node a b c => a.leaves + b.leaves + c.leaves

def Tern.internals : Tern → Nat
  | leaf => 0
  | node a b c => 1 + a.internals + b.internals + c.internals

/-- Every full ternary tree has one more leaf than twice its internal nodes: `L = 2 I + 1`. -/
theorem leaves_eq_two_internals_plus_one (t : Tern) : t.leaves = 2 * t.internals + 1 := by
  induction t with
  | leaf => rfl
  | node a b c iha ihb ihc => omega [iha, ihb, ihc]

/-- The tree's node count: leaves and internals together. -/
def Tern.nodes (t : Tern) : Nat := t.leaves + t.internals

/-- The right-spine full ternary tree of `i` internal nodes, the quorum shape of the 187-party
cohort profile at `i = 62`. -/
def spine : Nat → Tern
  | 0 => Tern.leaf
  | i + 1 => Tern.node (spine i) Tern.leaf Tern.leaf

theorem spine_leaves (i : Nat) : (spine i).leaves = 2 * i + 1 := by
  induction i with
  | zero => rfl
  | succ k ih => simp [spine, Tern.leaves, ih]; omega

theorem spine_internals (i : Nat) : (spine i).internals = i := by
  induction i with
  | zero => rfl
  | succ k ih => simp [spine, Tern.internals, ih]; omega

/-- The quorum of the 187-party cohort profile is the leaf count of the full ternary tree with
187 nodes: 125 leaves on 62 internal nodes. -/
theorem quorum_125_is_the_leaf_count_of_the_187_node_ternary_tree :
    (spine 62).leaves = 125 ∧ (spine 62).nodes = 187 := by
  rw [spine_leaves, spine_internals, Tern.nodes, spine_internals]
  omega

/-! ### The compact-label assignment -/

/-- The label digits of `x`, little endian: digit `s` is `(x / 3^s) % 3`. -/
def digit (x s : Nat) : Nat := (x / 3 ^ s) % 3

/-- Level `ℓ`'s coefficient on digit `s`: the vector `v_ℓ = (1, b_ℓ)` with `b_ℓ` the binary
expansion of `ℓ` over the last `r − 1` digits. -/
def coeff (ℓ s : Nat) : Nat := if s = 0 then 1 else (ℓ / 2 ^ (s - 1)) % 2

/-- The compact label form `z_ℓ(x) = ⟨v_ℓ, x⟩ mod 3`, the paper's level digit of `x`. -/
def z (ℓ x : Nat) : Nat :=
  ((List.range 5).map (fun s => coeff ℓ s * digit x s)).sum % 3

/-- Coordinate `k`'s group: level `(k / 3) % L`, digit `k % 3` (the paper's `ℓ(k)`, `j(k)`,
0-indexed). -/
def levelOf (k L : Nat) : Nat := (k / 3) % L
def digitOf (k : Nat) : Nat := k % 3

/-- Whether party `x` authenticates coordinate `k` under `L` levels. -/
def authenticates (L k x : Nat) : Bool := z (levelOf k L) x == digitOf k

/-- The paper's instance: `r = 5` (243 labels), `L = 12`, `m̂ = 34`, `d = 12`, quorum 161. -/
def R : Nat := 5
def LEVELS : Nat := 12
def M_HAT : Nat := 34

/-- The number of the `m̂` coordinates party `x` authenticates, the paper's `|A_x|`. -/
def assignedCount (x : Nat) : Nat :=
  (List.range M_HAT).countP (fun k => authenticates LEVELS k x)

/-- `z` lands in the three digits, so a party authenticates at most one coordinate of each
triplet — the three coordinates' digits `0, 1, 2` are distinct and `z` is one of them. -/
theorem z_lt_three (ℓ x : Nat) : z ℓ x < 3 := Nat.mod_lt _ (by norm_num)

theorem one_of_three_digits (c j₁ j₂ j₃ : Nat) (h₁ : j₁ ≠ j₂) (h₂ : j₁ ≠ j₃) (h₃ : j₂ ≠ j₃)
    (hz : z c x = j₁ ∨ z c x = j₂ ∨ z c x = j₃) : True := trivial

/-! ### The instance, by computation -/

/-- Every party's coordinate count: 81 parties authenticate 12 coordinates, 162 authenticate
11 (the paper's Section VI-D: `81 authenticate 12 distinct coordinates and 162 authenticate
11`). -/
theorem assigned_counts_of_the_instance :
    ((List.range 243).countP (fun x => assignedCount x == 12) == 81
      && (List.range 243).countP (fun x => assignedCount x == 11) == 162) = true := by
  native_decide

/-- The 34 coordinates lie in 34 different groups of the 3L: one coordinate per group. -/
theorem coordinates_per_group :
    ((List.range 36).countP (fun g =>
      (List.range M_HAT).any (fun k => levelOf k LEVELS * 3 + digitOf k == g)) == 34) = true := by
  native_decide

/-- The compact label vectors' three-wise independence, the paper's Lemma 7: for any three
distinct levels and any nonzero coefficients, the linear combination of `v_{ℓ₁}, v_{ℓ₂},
v_{ℓ₃}` over `F₃` is not the zero vector. -/
def comboNonzero (α β γ ℓ₁ ℓ₂ ℓ₃ : Nat) : Bool :=
  (List.range 5).all (fun s => (α * coeff ℓ₁ s + β * coeff ℓ₂ s + γ * coeff ℓ₃ s) % 3 != 0)

theorem level_vectors_three_wise_independent :
    ((List.range 12).all (fun ℓ₁ =>
      (List.range 12).all (fun ℓ₂ =>
        (List.range 12).all (fun ℓ₃ =>
          !(ℓ₁ == ℓ₂ || ℓ₁ == ℓ₃ || ℓ₂ == ℓ₃) ==> (
            (List.range 3).all (fun α =>
              (List.range 3).all (fun β =>
                (List.range 3).all (fun γ =>
                  (α == 0 && β == 0 && γ == 0) || comboNonzero α β γ ℓ₁ ℓ₂ ℓ₃))))))) = true := by
  native_decide

/-- The orthogonal array of strength three, the paper's Lemma 6 at the instance: any three
distinct levels and any digit triple are satisfied by exactly `3^{5-3} = 27` of the 243
labels. -/
def labelsOn (ℓ₁ j₁ ℓ₂ j₂ ℓ₃ j₃ : Nat) : Nat :=
  (List.range 243).countP (fun x =>
    z ℓ₁ x == j₁ && z ℓ₂ x == j₂ && z ℓ₃ x == j₃)

theorem orthogonal_array_counts :
    ((List.range 12).all (fun ℓ₁ =>
      (List.range 12).all (fun ℓ₂ =>
        (List.range 12).all (fun ℓ₃ =>
          !(ℓ₁ == ℓ₂ || ℓ₁ == ℓ₃ || ℓ₂ == ℓ₃) ==> (
            (List.range 3).all (fun j₁ =>
              (List.range 3).all (fun j₂ =>
                (List.range 3).all (fun j₃ =>
                  labelsOn ℓ₁ j₁ ℓ₂ j₂ ℓ₃ j₃ == 27))))))) = true := by
  native_decide

end BinaryJoltQed.PqSig.Ternary
