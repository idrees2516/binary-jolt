import BinaryJoltQed.Piop.Stages.Tail

/-!
# The claims that the stages of the RV64I tail pass to each other

Each stage of the tail leaves claims that a later stage reads, at the points of the earlier
output. This file proves that the claims agree, in both directions: completeness needs that true
openings of an earlier stage make the input claims of a later stage true, and soundness needs
the converse.

* `memory.bytecode` reads `Rs1Ra`, `Rs2Ra`, `RdWa` at `r₄` from `memory.read` and `RdWa`, `Store`
  at `r₅` from `memory.value`. Its true value of such a term, `∑_k ρ_t(k) R_e[k]` with
  `R_e[k] = ∑_j E_e(j) BcRa[k, j]`, is the opening of the fetched table
  `∑_k BcRa[k, j] ρ_t(k)` at the same point: the two sums swap (`termTrueValue_rs1Ra` and the
  four lemmas after it).
* `reduce.cycles` reads `RamRa` at `(a_ram, r₄)`, `RamRa` and `Inc` at `r₅`, the address claim
  of `memory.bytecode` and the mirror identities. It reads them from the table `Bits₀` of the
  trace view, and the memory stages from the committed bit table. When the two readings agree
  (`TableAgrees`) these input claims are the output claims of the memory stages, together with
  the claims that no stage of the tail leaves (`cycleInputClaims_iff`).
* The claims before the tail that range over the outputs of the memory stages hold at every
  output once they hold at one (`bytecodeTerm_transport`, `routerCycleClaims_transport`); the
  untested mirror identities read only `x_s` and `r₃` (`untestedMirror_transport`).

## Main definitions

* `TableAgrees`: the trace view and the bit table read the same committed data.
* `CycleClaimsOfMemory`: the input claims of `reduce.cycles`, sorted by the stage that leaves
  each.

## Main statements

* `termTrueValue_rs1Ra`, `termTrueValue_rs2Ra`, `termTrueValue_rdWaRead`,
  `termTrueValue_rdWaWrite`, `termTrueValue_store`: the true value of a read or value term of
  `memory.bytecode` is the opening of the fetched table that the earlier stage leaves.
* `cycleInputClaims_iff`: the input claims of `reduce.cycles` are the claims that the memory
  stages leave and the claims that no stage of the tail leaves.
* `bytecodeTerm_transport`, `routerCycleClaims_transport`: these claims before the tail hold at
  every output of the memory stages once they hold at one.
* `untestedMirror_transport`: a mirror identity of a chunk that neither memory stage tests reads
  only `x_s` and `r₃`.

## Implementation notes

A chunk of the mirror set outside the tested RAM and bytecode chunks is a `Pos` chunk, whose digit
point is a slice of `x_s` (`digitPoint_eq_of_pos`), or a bytecode or RAM chunk with a one-bit digit
(`digitWidth_eq_one_of_untested`). For the second kind the mirror sum at the digit point `u` is
`∑_j eq(r₃, j) s_j (1 + s_j) + u (1 + u)`, with `s_j` the stored digit at cycle `j`, because
`(1 + s + u)(s + u) = s (1 + s) + u (1 + u)` in characteristic two and `∑_j eq(r₃, j) = 1`
(`sum_mul_oneBit`). So the identity at one digit point holds at every other.

## References

* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
  (lines 124-146) reads the claims of `memory.read` and `memory.value`.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 171-279) reads the claims of the memory stages.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
  (lines 50-95) takes the digit points from `a_bc`, `a_ram` and `x_s`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## Swapping the sums of a fetched table -/

/-- `∑_k ρ̃_k(a) ∑_j eq(r, j) B(k, j)` is the two-part extension at `(a, r)` of the fetched table
`(u, j) ↦ ∑_k B(k, j) ρ_k(u)`. -/
theorem sum_mle_mul_weighted {m n : ℕ} {ι : Type} [Fintype ι] (a : Fin m → F128)
    (r : Fin n → F128) (g : ι → Fin (2 ^ m) → F128) (B : ι → Fin (2 ^ n) → F128) :
    ∑ k, mleAt a (g k) * ∑ j, eq r (bits j) * B k j =
      twoPartValue a r fun u j => ∑ k, B k j * g k u := by
  unfold mleAt twoPartValue
  calc ∑ k, (∑ u, eq a (bits u) * g k u) * ∑ j, eq r (bits j) * B k j
      = ∑ k, ∑ u, ∑ j, eq a (bits u) * g k u * (eq r (bits j) * B k j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_mul_sum _ _ _ _
    _ = ∑ u, ∑ j, ∑ k, eq a (bits u) * g k u * (eq r (bits j) * B k j) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- `∑_k ρ_k ∑_j eq(r, j) B(k, j)` is the extension at `r` of `j ↦ ∑_k B(k, j) ρ_k`. -/
theorem sum_mul_weighted {n : ℕ} {ι : Type} [Fintype ι] (r : Fin n → F128) (g : ι → F128)
    (B : ι → Fin (2 ^ n) → F128) :
    ∑ k, g k * ∑ j, eq r (bits j) * B k j = mleAt r fun j => ∑ k, B k j * g k := by
  simp only [mleAt, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Reading a two-part table at `a` and then at `r` is its two-part extension at `(a, r)`. -/
theorem mleAt_mleAt_eq_twoPartValue {m n : ℕ} (r : Fin n → F128) (a : Fin m → F128)
    (F : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    (mleAt r fun j => mleAt a fun u => F u j) = twoPartValue a r F := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

variable {admitted : Admitted}

/-! ## The read and value terms of `memory.bytecode` -/

/-- **The true `Rs1Ra` term of `memory.bytecode` is the opening of `memory.read`**: at the
register point of `a_ram` and `r₄`, `∑_k ρ_{rs1}(k) R_read[k]` is `Rs1Ra(a_reg, r₄)`, the
opening that `memory.read` leaves (`trueValues`). -/
theorem termTrueValue_rs1Ra (x : BytecodeInput admitted) (bits : BitTable admitted)
    (p : Fin 6 → F128) (γp : F128) :
    termTrueValue x bits .rs1Ra = (trueValues bits p γp x.aRam x.r₄).rs1Ra :=
  sum_mle_mul_weighted (registerPoint x.aRam) x.r₄
    (fun k u => Tables.ofBool (admitted.pub.rs1Ra k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

/-- **The true `Rs2Ra` term is the opening of `memory.read`**, as `termTrueValue_rs1Ra`. -/
theorem termTrueValue_rs2Ra (x : BytecodeInput admitted) (bits : BitTable admitted)
    (p : Fin 6 → F128) (γp : F128) :
    termTrueValue x bits .rs2Ra = (trueValues bits p γp x.aRam x.r₄).rs2Ra :=
  sum_mle_mul_weighted (registerPoint x.aRam) x.r₄
    (fun k u => Tables.ofBool (admitted.pub.rs2Ra k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

/-- **The true `RdWa` term at `r₄` is the opening of `memory.read`**, as
`termTrueValue_rs1Ra`. -/
theorem termTrueValue_rdWaRead (x : BytecodeInput admitted) (bits : BitTable admitted)
    (p : Fin 6 → F128) (γp : F128) :
    termTrueValue x bits .rdWaRead = (trueValues bits p γp x.aRam x.r₄).rdWa :=
  sum_mle_mul_weighted (registerPoint x.aRam) x.r₄
    (fun k u => Tables.ofBool (admitted.pub.rdWa k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

/-- **The true `RdWa` term at `r₅` is the opening of `memory.value`**: `∑_k ρ_{rd}(k)
R_value[k]` is `RdWa(a_reg, r₅)` (`valueOpenings`). -/
theorem termTrueValue_rdWaWrite (x : BytecodeInput admitted) (bits : BitTable admitted)
    (p : Fin 6 → F128) :
    termTrueValue x bits .rdWaWrite = (valueOpenings bits x.aRam p x.r₅).rdWa :=
  (sum_mle_mul_weighted (registerPoint x.aRam) x.r₅
    (fun k u => Tables.ofBool (admitted.pub.rdWa k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)).trans
    (mleAt_mleAt_eq_twoPartValue _ _ _).symm

/-- **The true `Store` term is the opening of `memory.value`**: `∑_k Store_k R_value[k]` is
`Store(r₅)` (`valueOpenings`). -/
theorem termTrueValue_store (x : BytecodeInput admitted) (bits : BitTable admitted)
    (p : Fin 6 → F128) :
    termTrueValue x bits .store = (valueOpenings bits x.aRam p x.r₅).store :=
  sum_mul_weighted x.r₅ (fun k => Tables.ofBool (admitted.pub.store k))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

variable {O : OracleBundle} {view : TableView admitted O} {shape : CycleBatchShape admitted}

/-- The router weight `eq(r₃, j)` reads only `r₃`. -/
theorem bytecodeCycleWeight_router {n : ℕ} (r₃ r₄ r₅ : Fin n → F128) :
    Tables.bytecodeCycleWeight r₃ r₄ r₅ .router = fun j => eq r₃ (bits j) :=
  rfl

/-- The entry weight `eq(0, j)` reads no point. -/
theorem bytecodeCycleWeight_entry {n : ℕ} (r₃ r₄ r₅ : Fin n → F128) :
    Tables.bytecodeCycleWeight r₃ r₄ r₅ .entry = fun j => eq (fun _ => 0) (bits j) :=
  rfl

/-- The next weight `next(r₃, j)` reads only `r₃`. -/
theorem bytecodeCycleWeight_next {n : ℕ} (r₃ r₄ r₅ : Fin n → F128) :
    Tables.bytecodeCycleWeight r₃ r₄ r₅ .next = fun j => Protocol.next r₃ (bits j) :=
  rfl

/-- **The terms of `memory.bytecode` outside the read and value groups do not depend on the
memory stages**: their claimed and true values read only the slot point, `r₃` and the fetched
claims of the tail input, so a term that holds at the input built from one pair of outputs
`(y, z)` holds at the input built from any other. -/
theorem bytecodeTerm_transport {x : TailInput view shape} {bits : BitTable admitted}
    {y y' : ReadStageOutput admitted} {z z' : ValueOutput admitted} (t : BytecodeTerm)
    (h₁ : t.group ≠ some .read) (h₂ : t.group ≠ some .value)
    (h : claimedValue (bytecodeInputOf x y z) t = termTrueValue (bytecodeInputOf x y z) bits t) :
    claimedValue (bytecodeInputOf x y' z') t = termTrueValue (bytecodeInputOf x y' z') bits t := by
  cases t <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
    simpa only [claimedValue, termTrueValue, termTable, termRow, BytecodeTerm.group,
      bytecodeReadTable, bytecodeCycleWeight_router, bytecodeCycleWeight_entry,
      bytecodeCycleWeight_next, bytecodeInputOf] using h

/-! ## The claims of `reduce.cycles` -/

variable (view) in
/-- **The two readings of the committed data agree**: for every committed data `d`, the table
`Bits₀` that `reduce.cycles` reads from sheet 0 of the trace view (`tableBits`) is the bit table
`bitsOf d` that the memory stages read, each bit as a field element. This is a statement about
how the commitment lays out the trace, not about a run: the full verifier supplies it from the
layout of the committed columns, where sheet 0 holds the 256 bit columns of each cycle
(`crates/binary-jolt-arith/src/layout.rs::Layout`). -/
def TableAgrees (bitsOf : O.Data → BitTable admitted) : Prop :=
  ∀ d, tableBits view d = fieldTable (bitsOf d)

/-! ## The mirror identities outside the tested chunks -/

/-- Entry `c` of `A ++ B ++ C` past `A` and `B` reads only `C`. -/
private theorem getD_append_append_of_le {α : Type} {A A' B B' C : List α} {c : ℕ} {d : α}
    (hA : A.length = A'.length) (hB : B.length = B'.length) (hc : A.length + B.length ≤ c) :
    (A ++ B ++ C).getD c d = (A' ++ B' ++ C).getD c d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_append]; exact hc),
    List.getElem?_append_right (by rw [List.length_append, ← hA, ← hB]; exact hc),
    List.length_append, List.length_append, hA, hB]

/-- **The digit point of a `Pos` chunk reads only `x_s`**: `digitPoints` lists the slices of
`a_bc`, then of `a_ram`, then `x_{6:9}` and `x_{9:12}`, so a chunk past the bytecode and RAM
chunks has a slice of `x_s` as its digit point
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs:67-77`). -/
theorem digitPoint_eq_of_pos (r r' : CycleRecord admitted)
    (c : Fin (Layout.constraintChunks admitted.widths).length)
    (hc : admitted.widths.bytecode.length + admitted.widths.ram.length ≤ c.val) (hx : r.x = r'.x) :
    digitPoint r c = digitPoint r' c := by
  have len (u : Array F128) (ws : List ℕ) (o : ℕ) :
      (Exec.chunkPointsAt u ws o).length = ws.length := by
    simpa only [List.length_map] using
      congrArg List.length (Verifier.Stages.Reduce.map_length_chunkPointsAt u ws o)
  funext h
  simp only [digitPoint, CycleRecord.digitPoints,
    Verifier.Stages.Reduce.digitPoints, hx]
  congr 1
  exact getD_append_append_of_le ((len _ _ _).trans (len _ _ _).symm)
    ((len _ _ _).trans (len _ _ _).symm) (by rw [len, len]; exact hc)

/-- **A bytecode or RAM chunk outside the tested lists has a one-bit digit**: the tested lists
hold every bytecode and RAM chunk whose digit is not one bit (`Protocol.certifiedIndices`). -/
theorem digitWidth_eq_one_of_untested (c : Fin (Layout.constraintChunks admitted.widths).length)
    (hc : c.val < admitted.widths.bytecode.length + admitted.widths.ram.length)
    (hr : c ∉ ramMirrorChunks admitted) (hb : c ∉ bytecodeMirrorChunks admitted) :
    digitWidth admitted.widths c = 1 := by
  by_contra hw
  have hmem : c ∈ certifiedIndices (Layout.constraintChunks admitted.widths) :=
    List.mem_filter.mpr ⟨List.mem_finRange c, bne_iff_ne.mpr hw⟩
  by_cases hbc : c.val < admitted.widths.bytecode.length
  · exact hb (List.mem_filter.mpr ⟨hmem, decide_eq_true hbc⟩)
  · exact hr (List.mem_filter.mpr
      ⟨hmem, decide_eq_true (show IsRamChunk admitted c from ⟨Nat.le_of_not_lt hbc, hc⟩)⟩)

/-- The restored digit `0` of a one-bit chunk is one plus its stored digit `1`. -/
private theorem restoredEntry_oneBit {T : ℕ} (b : Fin T → Fin 256 → F128) (col : ℕ → ℕ) {k : ℕ}
    (hk : k = 1) (j : Fin T) :
    Tables.restoredEntry b col k 0 j = 1 + Tables.restoredEntry b col k 1 j := by
  subst hk
  simp only [Tables.restoredEntry, ↓reduceIte, one_ne_zero,
    show Finset.Ico 1 (2 ^ 1) = {1} by decide, Finset.sum_singleton]

/-- **The mirror product of a one-bit chunk**: with digit `0` restored as `E₀ = 1 + E₁`, the
chunk and its flip at the digit point `u` are `1 + E₁ + u` and `E₁ + u`, whose product is
`E₁ (1 + E₁) + u (1 + u)` over a field of characteristic two. -/
theorem oneBit_mul_flip {k : ℕ} (hk : k = 1) (u : Fin k → F128) (E : ℕ → F128)
    (hE : E 0 = 1 + E 1) :
    (∑ v : Fin (2 ^ k), eq u (bits v) * E v) * (∑ v : Fin (2 ^ k), eq u (bits v) * E v.rev) =
      E 1 * (1 + E 1) + ∏ p, u p * (1 + u p) := by
  subst hk
  have two : (2 : F128) = 0 := CharTwo.two_eq_zero
  have sum (f : Fin (2 ^ 1) → F128) :
      ∑ v, f v = f ⟨0, Nat.two_pow_pos 1⟩ + f ⟨1, Nat.lt_succ_self 1⟩ :=
    Fin.sum_univ_two f
  have r₀ : ((⟨0, by decide⟩ : Fin (2 ^ 1)).rev : ℕ) = 1 := rfl
  have r₁ : ((⟨1, by decide⟩ : Fin (2 ^ 1)).rev : ℕ) = 0 := rfl
  have e₀ : eq u (bits (⟨0, by decide⟩ : Fin (2 ^ 1))) = 1 + u 0 := by
    simp [eq, bits]
  have e₁ : eq u (bits (⟨1, by decide⟩ : Fin (2 ^ 1))) = u 0 := by
    have h : eq u (bits (⟨1, by decide⟩ : Fin (2 ^ 1))) = 1 + u 0 + 1 := by
      simp [eq, bits]
    linear_combination h + two
  simp only [sum, r₀, r₁, e₀, e₁, Fin.prod_univ_one]
  rw [hE]
  linear_combination (2 * u 0 * E 1 + 2 * u 0 * E 1 * (E 1 + u 0) + 2 * u 0 ^ 2 * E 1 ^ 2) * two

/-- **The mirror sum of a one-bit chunk** is `∑_j eq(r, j) E₁(j) (1 + E₁(j)) + u (1 + u)`,
since `∑_j eq(r, j) = 1`; the first term does not read the digit point `u`. -/
theorem sum_mul_oneBit {n k : ℕ} (hk : k = 1) (r : Fin n → F128) (u : Fin k → F128)
    (E : Fin (2 ^ n) → ℕ → F128) (hE : ∀ j, E j 0 = 1 + E j 1) :
    ∑ j, eq r (bits j) * (∑ v : Fin (2 ^ k), eq u (bits v) * E j v) *
        (∑ v : Fin (2 ^ k), eq u (bits v) * E j v.rev) =
      (∑ j, eq r (bits j) * (E j 1 * (1 + E j 1))) + ∏ p, u p * (1 + u p) := by
  have one : ∑ j, eq r (bits j) = (1 : F128) := by
    simpa only [mleAt, mul_one] using Verifier.Stages.Reduce.mleAt_one r
  calc _ = ∑ j, (eq r (bits j) * (E j 1 * (1 + E j 1)) +
          eq r (bits j) * ∏ p, u p * (1 + u p)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [mul_assoc, oneBit_mul_flip hk u (E j) (hE j), mul_add]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul]

/-- **The mirror identity of a one-bit chunk reads only `r₃`**: the identity
`∑_j eq(r₃, j) Chunk(u, j) Flip(u, j) = u (1 + u)` states `∑_j eq(r₃, j) E₁(j) (1 + E₁(j)) = 0`
(`sum_mul_oneBit`), which does not read the digit point `u`. -/
theorem mirrorSum_transport_oneBit (x x' : CycleInput view shape) (d : O.Data)
    (k : Fin shape.mirror.chunks.card)
    (hw : digitWidth admitted.widths (mirrorIndex shape.mirror k) = 1)
    (hr : x.base.r₃ = x'.base.r₃)
    (h : mirrorSum view shape x d k = ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)) :
    mirrorSum view shape x' d k = ∏ p, digitPoint x'.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint x'.base (mirrorIndex shape.mirror k) p) := by
  have key (y : CycleInput view shape) := sum_mul_oneBit hw (pointOf y.base.r₃)
    (digitPoint y.base (mirrorIndex shape.mirror k))
    (fun j v => Tables.restoredEntry (fun _ : Fin 1 => tableBits view d j)
      (fun w => ((Layout.constraintChunks admitted.widths)[mirrorIndex shape.mirror k]).1 + w - 1)
      ((Layout.constraintChunks admitted.widths)[mirrorIndex shape.mirror k]).2 v 0)
    (fun _ => restoredEntry_oneBit _ _ hw 0)
  have hx := (key x).symm.trans h
  rw [hr] at hx
  exact (key x').trans (by rw [add_eq_right.mp hx, zero_add])

/-- **The mirror identities outside the tested chunks read only `x_s` and `r₃`**: a chunk of the
mirror set that is neither a tested RAM chunk nor a tested bytecode chunk is a `Pos` chunk, whose
digit point is a slice of `x_s` (`digitPoint_eq_of_pos`), or a bytecode or RAM chunk with a
one-bit digit (`digitWidth_eq_one_of_untested`), whose identity reads only `r₃`
(`mirrorSum_transport_oneBit`). So the identity holds at a cycle input once it holds at one
with the same `x_s` and `r₃`; the points `a_ram`, `a_bc` that the memory stages draw do not
matter. -/
theorem untestedMirror_transport (x x' : CycleInput view shape) (d : O.Data)
    (k : Fin shape.mirror.chunks.card) (hx : x.base.x = x'.base.x) (hr : x.base.r₃ = x'.base.r₃)
    (h₁ : mirrorIndex shape.mirror k ∉ ramMirrorChunks admitted)
    (h₂ : mirrorIndex shape.mirror k ∉ bytecodeMirrorChunks admitted)
    (h : mirrorSum view shape x d k = ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)) :
    mirrorSum view shape x' d k = ∏ p, digitPoint x'.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint x'.base (mirrorIndex shape.mirror k) p) := by
  by_cases hpos : admitted.widths.bytecode.length + admitted.widths.ram.length ≤
      (mirrorIndex shape.mirror k).val
  · have hp := digitPoint_eq_of_pos x.base x'.base _ hpos hx
    have same : mirrorSum view shape x' d k = mirrorSum view shape x d k := by
      unfold mirrorSum
      rw [← hp, ← hr]
    rw [same, h, hp]
  · exact mirrorSum_transport_oneBit x x' d k
      (digitWidth_eq_one_of_untested _ (Nat.lt_of_not_le hpos) h₁ h₂) hr h

/-- **The claims of `reduce.cycles` that no stage of the tail leaves do not depend on the memory
stages**: they read the slot point, `r₃`, the router claims, the added column claims and the
tensor claims of the tail input, and the untested mirror identities, which read only `x_s` and
`r₃` (`untestedMirror_transport`). So they hold at the cycle input built from any outputs once
they hold at the one built from some outputs. -/
theorem routerCycleClaims_transport {x : TailInput view shape}
    {d : O.Data} {y y' : ReadStageOutput admitted} {z z' : ValueOutput admitted}
    {b b' : BytecodeOutput admitted} (h : RouterCycleClaims view shape (cycleInputOf x y z b) d) :
    RouterCycleClaims view shape (cycleInputOf x y' z' b') d := by
  have px (y z b) : (cycleInputOf x y z b).base.x = Vector.ofFn x.x := rfl
  have pr (y z b) : (cycleInputOf x y z b).base.r₃ = Vector.ofFn x.r₃ := rfl
  have cv (y z b) : (cycleInputOf x y z b).base.claims.variantBits = x.variantBits := rfl
  have c₀ (y z b) : (cycleInputOf x y z b).base.claims.posRa0 = x.posRa0 := rfl
  have c₁ (y z b) : (cycleInputOf x y z b).base.claims.posRa1 = x.posRa1 := rfl
  have cs (y z b) : (cycleInputOf x y z b).base.claims.shouldBranch = x.shouldBranch := rfl
  have ca (y z b) : (cycleInputOf x y z b).added = x.added := rfl
  have cf (y z b) : (cycleInputOf x y z b).family = x.family := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k h₁ h₂ => untestedMirror_transport _ _ d k
    ((px y z b).trans (px y' z' b').symm) ((pr y z b).trans (pr y' z' b').symm) h₁ h₂
    (h.mirror k h₁ h₂)⟩
  · simpa only [px, pr, cv] using h.variantBits
  · simpa only [px, pr, c₀] using h.pos₀
  · simpa only [px, pr, c₁] using h.pos₁
  · simpa only [pr, cs] using h.shouldBranch
  · simpa only [pr, ca] using h.added
  · simpa only [cf] using h.family

variable (view shape) in
/-- **The input claims of `reduce.cycles`, sorted by the stage that leaves each**, at the cycle
input built from the tail input `x` and the outputs `y`, `z`, `b` of the memory stages, about the
bit table `bits`: the claims that no stage of the tail leaves (`RouterCycleClaims`), the address
claim and bytecode mirror claim of `memory.bytecode` (`BytecodePost`, `BytecodeMirrorPending`),
`RamRa` at `(a_ram, r₄)` and the RAM mirror claim of `memory.read`, and `RamRa`, `Inc` at `r₅` of
`memory.value`. -/
structure CycleClaimsOfMemory (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeOutput admitted) (d : O.Data)
    (bits : BitTable admitted) : Prop where
  /-- The claims of `reduce.cycles` that no stage of the tail leaves: the router claims, the
  added column and tensor claims, and the untested mirror identities. -/
  router : RouterCycleClaims view shape (cycleInputOf x y z b) d
  /-- The address claim of `memory.bytecode`. -/
  address : BytecodePost b bits
  /-- The bytecode mirror claim at `r₃` and `a_bc`. -/
  bytecodeMirror : BytecodeMirrorPending admitted x.r₃ b.aBc bits
  /-- `RamRa(a_ram, r₄)`, from `memory.read`. -/
  ramRaRead : y.openings.values.ramRa =
    twoPartValue y.openings.aRam y.openings.r₄ (Tables.ramRa admitted.widths (fieldTable bits))
  /-- The RAM mirror claim at `r₃` and `a_ram`, from `memory.read`. -/
  ramMirror : RamMirrorPending admitted x.r₃ y.openings.aRam bits
  /-- `RamRa(a_ram, r₅)`, from `memory.value`. -/
  ramRaVal : z.values.ramRa = (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).ramRa
  /-- `Inc(p, r₅)`, from `memory.value`. -/
  inc : z.values.inc = (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).inc

/-- **The address sum of `reduce.cycles` does not read the address claim `z_bc`**. -/
theorem bytecodeAddressSum_zBc (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeOutput admitted) (d : O.Data) (t : F128) :
    bytecodeAddressSum view shape (cycleInputOf x y z { b with zBc := t }) d =
      bytecodeAddressSum view shape (cycleInputOf x y z b) d := by
  cases b
  rfl

/-- **The address claim of `reduce.cycles` is the true address claim of `memory.bytecode`**, in
both directions, when the record carries the output `b` and the two readings of the data agree:
`addressClaim_of_bytecodePost` at the output whose `z_bc` is the true address claim gives
`bytecodeAddressSum = trueAddressClaim`, and `bytecodeAddressSum` does not read `z_bc`. -/
theorem addressClaim_iff_bytecodePost {x : TailInput view shape} {y : ReadStageOutput admitted}
    {z : ValueOutput admitted} {b : BytecodeOutput admitted} {d : O.Data}
    {bits : BitTable admitted} (agrees : tableBits view d = fieldTable bits)
    (keep : b.input = bytecodeInputOf x y z) :
    (cycleInputOf x y z b).base.claims.addressClaim =
        bytecodeAddressSum view shape (cycleInputOf x y z b) d ↔ BytecodePost b bits := by
  have honest := addressClaim_of_bytecodePost view shape
    (cycleInputOf x y z { b with zBc := trueAddressClaim b.input b.γ b.aBc bits }) d bits agrees
    { b with zBc := trueAddressClaim b.input b.γ b.aBc bits }
    (recordMatchesBytecode_cycleRecordOf x y z _ keep) rfl
  rw [bytecodeAddressSum_zBc] at honest
  change b.zBc = _ ↔ b.zBc = _
  rw [← honest]
  exact Iff.rfl

/-- **The input claims of `reduce.cycles` are the claims that the earlier stages leave**, in both
directions, at the cycle input built from the outputs `y`, `z`, `b`, when `b` keeps its input
and the two readings of the committed data agree. Forward, for soundness; backward, for
completeness. The mirror identities split into the tested RAM chunks (`ramMirror_iff_pending`),
the tested bytecode chunks (`bytecodeMirror_iff_pending`) and the untested chunks
(`RouterCycleClaims.mirror`). -/
theorem cycleInputClaims_iff {x : TailInput view shape} {y : ReadStageOutput admitted}
    {z : ValueOutput admitted} {b : BytecodeOutput admitted} {d : O.Data}
    {bits : BitTable admitted} (agrees : tableBits view d = fieldTable bits)
    (keep : b.input = bytecodeInputOf x y z) :
    CycleInputClaims view shape (cycleInputOf x y z b) d ↔
      CycleClaimsOfMemory view shape x y z b d bits := by
  have pr₃ : pointOf (cycleInputOf x y z b).base.r₃ = x.r₃ := pointOf_ofFn _
  have pa : pointOf (cycleInputOf x y z b).base.aRam = y.openings.aRam := pointOf_ofFn _
  have pr₄ : pointOf (cycleInputOf x y z b).base.r₄ = y.openings.r₄ := pointOf_ofFn _
  have pr₅ : pointOf (cycleInputOf x y z b).base.r₅ = z.r₅ := pointOf_ofFn _
  have px : pointOf (cycleInputOf x y z b).base.x = x.x := pointOf_ofFn _
  have pb : pointOf (cycleInputOf x y z b).base.aBc = b.aBc := pointOf_ofFn _
  have ramRead : tableAt (pointOf (cycleInputOf x y z b).base.aRam)
      (pointOf (cycleInputOf x y z b).base.r₄) (Tables.ramRa admitted.widths (tableBits view d)) =
      twoPartValue y.openings.aRam y.openings.r₄
        (Tables.ramRa admitted.widths (fieldTable bits)) := by
    rw [pa, pr₄, agrees]
    rfl
  have ramVal : tableAt (pointOf (cycleInputOf x y z b).base.aRam)
      (pointOf (cycleInputOf x y z b).base.r₅) (Tables.ramRa admitted.widths (tableBits view d)) =
      (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).ramRa := by
    rw [pa, pr₅, agrees]
    exact (mleAt_mleAt_eq_twoPartValue _ _ _).symm
  have inc : tableAt (slice (pointOf (cycleInputOf x y z b).base.x) 0 6)
      (pointOf (cycleInputOf x y z b).base.r₅) (Tables.incTable (tableBits view d)) =
      (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).inc := by
    rw [px, pr₅, agrees]
    exact (mleAt_mleAt_eq_twoPartValue _ _ _).symm
  have address := addressClaim_iff_bytecodePost (view := view) (shape := shape) agrees keep
  have ram := ramMirror_iff_pending view shape (cycleInputOf x y z b) d bits agrees
  rw [pr₃, pa] at ram
  have bc := bytecodeMirror_iff_pending view shape (cycleInputOf x y z b) d bits agrees
  rw [pr₃, pb] at bc
  constructor
  · intro h
    exact ⟨⟨h.variantBits, h.pos₀, h.pos₁, h.shouldBranch, h.added, h.family,
      fun k _ _ => h.mirror k⟩, address.mp h.address, bc.mp fun k _ => h.mirror k,
      h.ramRaRead.trans ramRead, ram.mp fun k _ => h.mirror k, h.ramRaVal.trans ramVal,
      h.inc.trans inc⟩
  · intro h
    refine ⟨address.mpr h.address, h.ramRaRead.trans ramRead.symm, h.ramRaVal.trans ramVal.symm,
      h.router.variantBits, h.router.pos₀, h.router.pos₁, h.router.shouldBranch,
      h.inc.trans inc.symm, h.router.added, h.router.family, fun k => ?_⟩
    by_cases hr : mirrorIndex shape.mirror k ∈ ramMirrorChunks admitted
    · exact ram.mpr h.ramMirror k hr
    by_cases hb : mirrorIndex shape.mirror k ∈ bytecodeMirrorChunks admitted
    · exact bc.mpr h.bytecodeMirror k hb
    exact h.router.mirror k hr hb

end BinaryJoltQed.Piop.Stages
