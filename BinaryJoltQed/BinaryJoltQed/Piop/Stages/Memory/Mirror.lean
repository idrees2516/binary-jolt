import BinaryJoltQed.Exec.OpeningPoints
import BinaryJoltQed.Piop.Stages.Layout
import BinaryJoltQed.Piop.Stages.TableEval
import BinaryJoltQed.Piop.WitnessOracle
import BinaryJoltQed.Protocol.Constraints.Lemmas
import BinaryJoltQed.Verifier.Stages.Reduce.Chunks

/-!
# The mirror residuals of a chunk in the rounds of a batch

An address, of RAM or of the bytecode, is committed in chunks: at each cycle `j`, chunk `c` of
`k_c` bits holds the vector `e_c[j]` of its `2^{k_c}` digit indicators, and the verifier must
know that it is one-hot. The one-hot mirror identity says so with one polynomial: `e` is one-hot
exactly when its multilinear extension `A` satisfies `A(u) A(1 + u) = target(u)` in the digit
variables `u`, where `target(u) = ∏_h u_h (1 + u_h)` (`OneHotMirror.target`), over a field of
characteristic two, as `F128` is. The batched residual
`OneHotMirror.batchedResidual` combines these identities over the cycles with the equality kernel,
so all cycles of chunk `c` are one-hot exactly when it is the zero polynomial. It is multilinear in
the cycle variables and has degree at most two in each digit variable. A one-bit chunk needs no
test: its indicator vector `(1 + b, b)` is one-hot for every committed bit `b`. Of the
bytecode, RAM and `Pos` chunks, Rust tests exactly those wider than one bit.

The RAM address has `a = log K_ram` bits. For the RAM chunks wider than one bit
(`ramMirrorChunks`), after `router.cycles` draws the cycle
point `r₃`, the claim is that the residual with its cycle variables set to `r₃` is the zero
polynomial in the digit variables (`RamMirrorRestricted`). The claim is an identity, not a sum,
so it needs no Sum-check of its own: the address rounds of
`memory.read` draw a fresh challenge for every address coordinate, and the digits of RAM chunk `c`
are the address coordinates from `o_c` on, where `o_c` is the offset of `c` in `a_ram`: the total
width of the RAM chunks before `c` (bytecode chunks do not count). Renamed along those rounds, the
residual is a polynomial in the batch's variables of degree at most two in each, so a nonzero one
becomes zero at a round challenge with probability at most `2 / |F|`, within the `3 / |F|` that
each round of `memory.read` already charges. The output claim is that the residual vanishes at
`r₃` and the chunk's slice `a_c` of the address point `a_ram` (`RamMirrorPending`).

Rust tests the identity in `reduce.cycles`: its member `ChunkMirror` sums
`eq(r₃, j) Chunk_c(a_c, j) Chunk_c(1 + a_c, j)` over the cycles `j`, with a coefficient `μ_c` for
each tested chunk, against `∑_c μ_c ∏_h a_{c,h} (1 + a_{c,h})`. Its claim for chunk `c` is the
pending claim. Here the stage `reduce.cycles` consumes it as the field `mirror` of
`CycleInputClaims` (`Stages/Cycles/Reduce.lean`).

This file covers the RAM and bytecode chunks only. Rust also tests the `Pos` chunks wider than
one bit, at slots of the slot point `x` that `router.slots` draws (`ChunkMirror::new_shared`,
lines 74-76). No memory stage tests them: `router.slots` binds their identities at `x`, and
`router.cycles` binds them at `r₃` as `PosMirrorAtCycle` (`Router/Cycles/Deferred.lean`), which is
the identity that `reduce.cycles` tests for `Pos₀` and `Pos₁`
(`routerCyclesDeferred_post_iff_tailPre`, `Router/TailSeam.lean`).

The same argument holds for any chunk whose digits a batch binds in distinct rounds: the
generic `chunkMirrorPoly` takes the chunk and an injective map from its digits to the rounds,
and the RAM chunks of `memory.read` are one instance (`ramMirrorPoly`). The bytecode chunks
wider than one bit (`bytecodeMirrorChunks`) are another: the `b` address rounds of
`memory.bytecode` bind their digits, digit `h` of bytecode chunk `c` at round `o_c + h` where
`o_c` is the total width of the bytecode chunks before `c` (`bytecodeMirrorRound`). The renamed
residual has degree at most two in each round, so a nonzero one becomes zero at a round
challenge with probability at most `2 / |F|`, within the `2 / |F|` that each bytecode address
round already charges. The claim goes from `BytecodeMirrorRestricted` at `r₃` to
`BytecodeMirrorPending` at `r₃` and `a_bc` (`Memory/Bytecode.lean`), which `reduce.cycles`
consumes through `bytecodeMirror_iff_pending` (`Memory/BytecodeCycles.lean`).

## Main definitions

* `chunkMirrorPoly`: the mirror polynomial of any chunk along a map from its digits to rounds.
* `ramMirrorChunks`: the RAM chunks that Rust tests, as positions among the constraint chunks.
* `IsRamChunk`, `ramAddressSlice`: a constraint chunk is a RAM chunk, and the coordinates of
  `a_ram` that its digits occupy.
* `RamMirrorRestricted`, `RamMirrorPending`: the mirror residuals of the tested RAM chunks vanish
  at `r₃`, respectively at `r₃` and the chunks' slices of `a_ram`.
* `ramMirrorRound`: the batch round of a digit of such a chunk.
* `ramMirrorPoly`: the mirror polynomial of such a chunk in the variables of the batch rounds.
* `bytecodeMirrorChunks`, `bytecodeMirrorRound`, `bytecodeMirrorPoly`: the same for the tested
  bytecode chunks, whose digits are rounds of the address point `a_bc`.
* `BytecodeMirrorRestricted`, `BytecodeMirrorPending`: their residuals vanish at `r₃`,
  respectively at `r₃` and `a_bc`.

## Main statements

* `degreeOf_fixedMirror`, `eval_fixedMirror`: a batched residual with its cycle variables set has
  degree at most two in each digit, and its value is the residual's value at both points.
* `chunkMirrorPoly_eq_zero_iff`, `degreeOf_chunkMirrorPoly_le`, `eval_chunkMirrorPoly`: for an
  injective map, the polynomial is zero exactly when the residual at `r₃` is, has degree at most
  two in the rounds of the digits and zero elsewhere, and at a batch point `r` it is the residual
  at `r₃` and `r` read along the map.
* `ram_digit_lt`: the digits of a RAM chunk lie below `a`.
* `ramMirrorPoly_eq_zero_iff`: the mirror polynomials are zero exactly when
  `RamMirrorRestricted` holds.
* `degreeOf_ramMirrorPoly_le`: degree at most two in each address round, zero in each cycle
  round.
* `eval_ramMirrorPoly`, `ramMirrorPoly_eval_eq_zero_iff`: the value at the batch point is the
  residual at `r₃` and the chunk's slice of `a_ram`, so the polynomials vanish there exactly when
  `RamMirrorPending` holds.
* `ramMirrorRound_injective`: distinct digits of a RAM chunk lie in distinct rounds.
* `bytecode_digit_lt`, `bytecodeMirrorRound_injective`: the digits of a bytecode chunk lie below
  `b`, in distinct rounds.
* `bytecodeMirrorPoly_eq_zero_iff`, `degreeOf_bytecodeMirrorPoly_le`,
  `bytecodeMirrorPoly_eval_eq_zero_iff`: the bytecode analogues.

## References

* `crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks` (lines 699-706): the chunks
  that need a mirror test (`crates/binary-jolt-arith/src/layout.rs::Chunk::needs_mirror`,
  lines 192-194, which applies `crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror`,
  lines 34-36, to `DigitZero::Affine`), with their offsets.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror`: the test;
  `ChunkMirror::new_shared` (lines 50-95) slices the point of bytecode chunk `c` from `a_bc`
  (lines 69-70) and that of RAM chunk `c` from `a_ram` (lines 71-73) at the chunk's offset, and
  `ChunkMirror::mirror_input` (lines 110-127) is the right-hand side.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 171-279), which reads `a_ram` from `memory.read` at lines 206 and 213.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)

/-- On the trace of an admitted RV64I proof, `bitsField` is the witness table read in the field
(`Piop.fieldTable`). -/
theorem bitsField_eq_fieldTable {adm : Verifier.Admitted} (bits : BitTable adm) :
    bitsField bits = fieldTable bits :=
  rfl

variable (L : StageLayout)

/-- **The constraint chunk `c` is a RAM chunk**: `Layout.constraintChunks` lists the bytecode
chunks, then the RAM chunks, then the position chunks. -/
def IsRamChunk (c : Fin (Layout.constraintChunks L.widths).length) : Prop :=
  L.widths.bytecode.length ≤ c.val ∧
    c.val < L.widths.bytecode.length + L.widths.ram.length

instance (c : Fin (Layout.constraintChunks L.widths).length) :
    Decidable (IsRamChunk L c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The RAM chunks that Rust tests**, as positions in `Layout.constraintChunks`, in layout
order: the RAM chunks (`IsRamChunk`) among the chunks whose digit has more than one bit
(`Protocol.certifiedIndices`).
`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks` (lines 699-706) -/
def ramMirrorChunks : List (Fin (Layout.constraintChunks L.widths).length) :=
  (certifiedIndices (Layout.constraintChunks L.widths)).filter fun c =>
    decide (IsRamChunk L c)

/-- Each chunk of `ramMirrorChunks` is a RAM chunk. -/
theorem isRamChunk_of_mem_ramMirrorChunks
    {c : Fin (Layout.constraintChunks L.widths).length} (h : c ∈ ramMirrorChunks L) :
    IsRamChunk L c :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-- **The coordinates of `a_ram` that the digits of chunk `c` occupy.** RAM chunk `i` covers the
address bits from `∑_{i' < i} k_{i'}` on, least significant first; a coordinate past `a` reads as
zero, which `ram_digit_lt` excludes for a RAM chunk. -/
def ramAddressSlice (c : Fin (Layout.constraintChunks L.widths).length)
    (aRam : Fin L.logKRam → F128) :
    Fin ((Layout.constraintChunks L.widths)[c]).2 → F128 :=
  fun digit =>
    let coordinate :=
      (L.widths.ram.take (c.val - L.widths.bytecode.length)).sum + digit.val
    if h : coordinate < L.logKRam then aRam ⟨coordinate, h⟩ else 0

/-- **The mirror residuals of the tested RAM chunks vanish at `r₃`**: for each chunk of
`ramMirrorChunks`, the batched one-hot mirror residual (`OneHotMirror.batchedResidual`) with its
cycle variables set to `r₃` is the zero polynomial in the chunk's digit variables. -/
def RamMirrorRestricted (r₃ : Fin L.logT → F128) (bits : L.BitTable) : Prop :=
  ∀ c ∈ ramMirrorChunks L,
    bind₁ (Sum.elim (C ∘ r₃) X)
      (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) = 0

/-- **The mirror residuals of the tested RAM chunks vanish at the address point**: for each
chunk of `ramMirrorChunks`, the batched mirror residual vanishes at `r₃` and the chunk's slice of
`a_ram` (`ramAddressSlice`). `reduce.cycles` consumes this claim. -/
def RamMirrorPending (r₃ : Fin L.logT → F128) (aRam : Fin L.logKRam → F128)
    (bits : L.BitTable) : Prop :=
  ∀ c ∈ ramMirrorChunks L,
    eval (Sum.elim r₃ (ramAddressSlice L c aRam))
      (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) = 0

/-- **A batched residual with its cycle variables set has degree at most two in each digit**:
it is a combination of mirror residuals, each of degree at most two in each digit. -/
theorem degreeOf_fixedMirror {m n : ℕ}
    (e : (Fin m → Fin 2) → (Fin n → Fin 2) → F128) (r : Fin m → F128) (i : Fin n) :
    (bind₁ (Sum.elim (C ∘ r) X) (OneHotMirror.batchedResidual e)).degreeOf i ≤ 2 := by
  simp only [← aeval_eq_bind₁, OneHotMirror.batchedResidual, map_sum, map_mul, aeval_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, aeval_C_comp_left]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j _ => ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (OneHotMirror.degreeOf_mirrorResidual_le _ _)

/-- Setting the cycle variables to `r` and then the digits to `x` is evaluating at `(r, x)`. -/
theorem eval_fixedMirror {m n : ℕ} (p : MvPolynomial (Fin m ⊕ Fin n) F128)
    (r : Fin m → F128) (x : Fin n → F128) :
    eval x (bind₁ (Sum.elim (C ∘ r) X) p) = eval (Sum.elim r x) p := by
  change aeval x (bind₁ _ p) = aeval (Sum.elim r x) p
  rw [aeval_bind₁]
  congr 2
  funext j
  cases j <;> simp

/-- A chunk ends by the sum of all chunk widths. -/
private theorem chunk_end_le (widths : List ℕ) (i : Fin widths.length) :
    (widths.take i.val).sum + widths.get i ≤ widths.sum := by
  induction widths with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      exact Nat.add_le_add_left (ih j) _

/-- **The digits of a RAM chunk lie below `a = log K_ram`**: RAM chunk `i` covers the address
coordinates `∑_{i' < i} k_{i'}` to `∑_{i' ≤ i} k_{i'} − 1`, and the RAM widths sum to `a`. -/
theorem ram_digit_lt (c : Fin (Layout.constraintChunks L.widths).length)
    (ram : IsRamChunk L c) (digit : Fin ((Layout.constraintChunks L.widths)[c]).2) :
    (L.widths.ram.take (c.val - L.widths.bytecode.length)).sum + digit.val <
      L.logKRam := by
  obtain ⟨lo, hi⟩ := ram
  let j : Fin L.widths.ram.length := ⟨c.val - L.widths.bytecode.length, by omega⟩
  have width : ((Layout.constraintChunks L.widths)[c]).2 = L.widths.ram.get j := by
    have chunk := Verifier.Stages.Reduce.getElem_constraintChunks_ram L.widths j.isLt
    rw [Exec.chunkWidth_ramChunk] at chunk
    have index : L.widths.bytecode.length + j.val = c.val := Nat.add_sub_of_le lo
    simp only [index] at chunk
    exact congrArg Prod.snd chunk
  exact (Nat.add_lt_add_left (width ▸ digit.isLt) _).trans_le (chunk_end_le _ j)

/-- **The mirror polynomial of chunk `c` in the rounds of a batch**, for any chunk `c` and any
map `round` from its digits to the batch's `N` rounds: the batched mirror residual of the chunk
(`OneHotMirror.batchedResidual`) with its cycle variables set to `r₃`, a polynomial in the
chunk's digit variables, renamed along `round`. When `round` is injective, the polynomial is
zero exactly when the residual at `r₃` is (`chunkMirrorPoly_eq_zero_iff`), has degree at most
two in the rounds of the digits and zero in the others (`degreeOf_chunkMirrorPoly_le`), and its
value at a batch point `r` is the residual at `(r₃, r ∘ round)` (`eval_chunkMirrorPoly`). -/
def chunkMirrorPoly {N : ℕ} (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (c : Fin (Layout.constraintChunks L.widths).length)
    (round : Fin ((Layout.constraintChunks L.widths)[c]).2 → Fin N) :
    MvPolynomial (Fin N) F128 :=
  rename round (bind₁ (Sum.elim (C ∘ r₃) X)
    (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)))

section Chunk

variable {N : ℕ} (r₃ : Fin L.logT → F128) (bits : L.BitTable)
  (c : Fin (Layout.constraintChunks L.widths).length)
  {round : Fin ((Layout.constraintChunks L.widths)[c]).2 → Fin N}

/-- For an injective map, the mirror polynomial is zero exactly when the residual with its cycle
variables set to `r₃` is: renaming along an injective map keeps a nonzero polynomial nonzero. -/
theorem chunkMirrorPoly_eq_zero_iff (inj : Function.Injective round) :
    chunkMirrorPoly L r₃ bits c round = 0 ↔
      bind₁ (Sum.elim (C ∘ r₃) X)
        (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) = 0 :=
  map_eq_zero_iff _ (rename_injective _ inj)

/-- The mirror polynomial has degree at most two in each round of a digit
(`degreeOf_fixedMirror`), and a round outside the digits does not occur. -/
theorem degreeOf_chunkMirrorPoly_le (inj : Function.Injective round) (i : Fin N) :
    (chunkMirrorPoly L r₃ bits c round).degreeOf i ≤
      if i ∈ Set.range round then 2 else 0 := by
  split_ifs with hi
  · obtain ⟨h, rfl⟩ := hi
    rw [chunkMirrorPoly, degreeOf_rename_of_injective inj]
    exact degreeOf_fixedMirror _ _ _
  · refine (Nat.eq_zero_of_not_pos fun pos => ?_).le
    obtain ⟨h, _, hh⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr pos.ne')
    exact hi ⟨h, hh⟩

/-- The mirror polynomial at the batch point `r` is the residual at `(r₃, r ∘ round)`. -/
theorem eval_chunkMirrorPoly (round : Fin ((Layout.constraintChunks L.widths)[c]).2 → Fin N)
    (r : Fin N → F128) :
    eval r (chunkMirrorPoly L r₃ bits c round) =
      eval (Sum.elim r₃ (r ∘ round))
        (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) := by
  rw [chunkMirrorPoly, eval_rename, eval_fixedMirror]

end Chunk

/-- **The batch round of digit `h` of RAM chunk `c`**: address round `o_c + h`, where the offset
`o_c` is the total width of the RAM chunks before `c` (bytecode chunks do not count). It is the
coordinate of `a_ram` that `ramAddressSlice` reads, below `a` by `ram_digit_lt`, and the start
that `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
takes (lines 71-73). -/
def ramMirrorRound (c : {c // c ∈ ramMirrorChunks L})
    (h : Fin ((Layout.constraintChunks L.widths)[c.val]).2) :
    Fin (L.logKRam + L.logT) :=
  Fin.castAdd L.logT
    ⟨_, ram_digit_lt L c.val (isRamChunk_of_mem_ramMirrorChunks L c.2) h⟩

/-- Distinct digits of a chunk lie in distinct rounds. -/
theorem ramMirrorRound_injective (c : {c // c ∈ ramMirrorChunks L}) :
    Function.Injective (ramMirrorRound L c) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- **The mirror polynomial of RAM chunk `c`** in the variables of the batch rounds: the
chunk's mirror polynomial (`chunkMirrorPoly`) along the rounds of its digits
(`ramMirrorRound`). -/
def ramMirrorPoly (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (c : {c // c ∈ ramMirrorChunks L}) :
    MvPolynomial (Fin (L.logKRam + L.logT)) F128 :=
  chunkMirrorPoly L r₃ bits c.val (ramMirrorRound L c)

/-- **The mirror polynomials are zero exactly when the restricted mirror claim holds**: renaming
along the injective `ramMirrorRound` keeps a polynomial nonzero. -/
theorem ramMirrorPoly_eq_zero_iff (r₃ : Fin L.logT → F128) (bits : L.BitTable) :
    (∀ c, ramMirrorPoly L r₃ bits c = 0) ↔ RamMirrorRestricted L r₃ bits := by
  rw [RamMirrorRestricted, Subtype.forall]
  exact forall₂_congr fun c h =>
    chunkMirrorPoly_eq_zero_iff L r₃ bits c (ramMirrorRound_injective L ⟨c, h⟩)

/-- **The mirror polynomial of a RAM chunk has degree at most two in each address round and zero
in each cycle round**: its rounds are address rounds (`ram_digit_lt`). -/
theorem degreeOf_ramMirrorPoly_le (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (c : {c // c ∈ ramMirrorChunks L}) (i : Fin (L.logKRam + L.logT)) :
    (ramMirrorPoly L r₃ bits c).degreeOf i ≤
      if i.val < L.logKRam then 2 else 0 := by
  refine (degreeOf_chunkMirrorPoly_le L r₃ bits c.val
    (ramMirrorRound_injective L c) i).trans ?_
  split_ifs with round address
  · exact le_rfl
  · obtain ⟨h, rfl⟩ := round
    exact absurd (ram_digit_lt L c.val (isRamChunk_of_mem_ramMirrorChunks L c.2) h)
      address
  · exact Nat.zero_le _
  · exact le_rfl

/-- **The value of the mirror polynomial at the batch point `r`** is the batched residual of the
chunk at `r₃` and the chunk's slice of the address point `a_ram = r_{0..a−1}`
(`ramAddressSlice`), the value that `RamMirrorPending` names. -/
theorem eval_ramMirrorPoly (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (c : {c // c ∈ ramMirrorChunks L}) (r : Fin (L.logKRam + L.logT) → F128) :
    eval r (ramMirrorPoly L r₃ bits c) =
      eval (Sum.elim r₃ (ramAddressSlice L c.val fun i => r (Fin.castAdd L.logT i)))
        (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c.val)) := by
  rw [ramMirrorPoly, eval_chunkMirrorPoly]
  congr 2
  funext s
  cases s with
  | inl cycle => rfl
  | inr h => simp [Function.comp_apply, ramAddressSlice, ramMirrorRound,
      ram_digit_lt L c.val (isRamChunk_of_mem_ramMirrorChunks L c.2) h]

/-- **The mirror polynomials vanish at the batch point exactly when the pending mirror claim
holds** at `r₃` and the address point `a_ram = r_{0..a−1}`. -/
theorem ramMirrorPoly_eval_eq_zero_iff (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (r : Fin (L.logKRam + L.logT) → F128) :
    (∀ c, eval r (ramMirrorPoly L r₃ bits c) = 0) ↔
      RamMirrorPending L r₃ (fun i => r (Fin.castAdd L.logT i)) bits := by
  rw [RamMirrorPending, Subtype.forall]
  simp only [eval_ramMirrorPoly]

/-! ## The bytecode chunks -/

/-- **The bytecode chunks that Rust tests**, as positions in `Layout.constraintChunks`, in layout
order: the bytecode chunks, which `Layout.constraintChunks` lists first, among the chunks whose
digit has more than one bit (`Protocol.certifiedIndices`).
`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks` (lines 699-706) -/
def bytecodeMirrorChunks : List (Fin (Layout.constraintChunks L.widths).length) :=
  (certifiedIndices (Layout.constraintChunks L.widths)).filter fun c =>
    decide (c.val < L.widths.bytecode.length)

/-- **The digits of a bytecode chunk lie below `b = log K_bc`**: bytecode chunk `c` covers the
address coordinates `∑_{c' < c} k_{c'}` to `∑_{c' ≤ c} k_{c'} − 1`, and the bytecode widths sum
to `b`. -/
theorem bytecode_digit_lt (c : Fin (Layout.constraintChunks L.widths).length)
    (hc : c.val < L.widths.bytecode.length)
    (digit : Fin ((Layout.constraintChunks L.widths)[c]).2) :
    (L.widths.bytecode.take c.val).sum + digit.val < L.logKBytecode := by
  let j : Fin L.widths.bytecode.length := ⟨c.val, hc⟩
  have width : ((Layout.constraintChunks L.widths)[c]).2 =
      L.widths.bytecode.get j := by
    have chunk := Verifier.Stages.Reduce.getElem_constraintChunks_bytecode L.widths hc
    rw [Exec.chunkWidth_bytecodeChunk] at chunk
    exact congrArg Prod.snd chunk
  exact (Nat.add_lt_add_left (width ▸ digit.isLt) _).trans_le (chunk_end_le _ j)

/-- **The address round of digit `h` of bytecode chunk `c`**: round `o_c + h` of the `b` address
rounds of `memory.bytecode`, where the offset `o_c` is the total width of the bytecode chunks
before `c`; it is the start that
`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
takes (lines 69-70). -/
def bytecodeMirrorRound (c : {c // c ∈ bytecodeMirrorChunks L})
    (h : Fin ((Layout.constraintChunks L.widths)[c.val]).2) :
    Fin L.logKBytecode :=
  ⟨_, bytecode_digit_lt L c.val (of_decide_eq_true (List.mem_filter.mp c.2).2) h⟩

/-- **The mirror residuals of the tested bytecode chunks vanish at `r₃`**: for each chunk of
`bytecodeMirrorChunks`, the batched mirror residual with its cycle variables set to `r₃` is the
zero polynomial in the chunk's digit variables. -/
def BytecodeMirrorRestricted (r₃ : Fin L.logT → F128) (bits : L.BitTable) : Prop :=
  ∀ c ∈ bytecodeMirrorChunks L,
    bind₁ (Sum.elim (C ∘ r₃) X)
      (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) = 0

/-- **The mirror residuals of the tested bytecode chunks vanish at the address point**: for each
chunk `c` of `bytecodeMirrorChunks`, the batched mirror residual vanishes at `r₃` and the chunk's
slice of `a_bc`, the coordinates `o_c + h` (`bytecodeMirrorRound`). `reduce.cycles` consumes
this claim. -/
def BytecodeMirrorPending (r₃ : Fin L.logT → F128) (aBc : Fin L.logKBytecode → F128)
    (bits : L.BitTable) : Prop :=
  ∀ c : {c // c ∈ bytecodeMirrorChunks L},
    eval (Sum.elim r₃ (aBc ∘ bytecodeMirrorRound L c))
      (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c.val)) = 0

/-- **The mirror polynomial of bytecode chunk `c`** in the address rounds of `memory.bytecode`
(`chunkMirrorPoly` along `bytecodeMirrorRound`). -/
def bytecodeMirrorPoly (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (c : {c // c ∈ bytecodeMirrorChunks L}) :
    MvPolynomial (Fin L.logKBytecode) F128 :=
  chunkMirrorPoly L r₃ bits c.val (bytecodeMirrorRound L c)

/-- Distinct digits of a bytecode chunk lie in distinct rounds. -/
theorem bytecodeMirrorRound_injective (c : {c // c ∈ bytecodeMirrorChunks L}) :
    Function.Injective (bytecodeMirrorRound L c) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The bytecode mirror polynomials are zero exactly when `BytecodeMirrorRestricted` holds. -/
theorem bytecodeMirrorPoly_eq_zero_iff (r₃ : Fin L.logT → F128)
    (bits : L.BitTable) :
    (∀ c, bytecodeMirrorPoly L r₃ bits c = 0) ↔
      BytecodeMirrorRestricted L r₃ bits := by
  rw [BytecodeMirrorRestricted, Subtype.forall]
  exact forall₂_congr fun c h => chunkMirrorPoly_eq_zero_iff L r₃ bits c
    (bytecodeMirrorRound_injective L ⟨c, h⟩)

/-- A bytecode mirror polynomial has degree at most two in each address round. -/
theorem degreeOf_bytecodeMirrorPoly_le (r₃ : Fin L.logT → F128) (bits : L.BitTable)
    (c : {c // c ∈ bytecodeMirrorChunks L}) (i : Fin L.logKBytecode) :
    (bytecodeMirrorPoly L r₃ bits c).degreeOf i ≤ 2 :=
  (degreeOf_chunkMirrorPoly_le L r₃ bits c.val
    (bytecodeMirrorRound_injective L c) i).trans (by split <;> omega)

/-- The bytecode mirror polynomials vanish at the address point `a_bc` exactly when
`BytecodeMirrorPending` holds there. -/
theorem bytecodeMirrorPoly_eval_eq_zero_iff (r₃ : Fin L.logT → F128)
    (bits : L.BitTable) (aBc : Fin L.logKBytecode → F128) :
    (∀ c, eval aBc (bytecodeMirrorPoly L r₃ bits c) = 0) ↔
      BytecodeMirrorPending L r₃ aBc bits := by
  simp only [bytecodeMirrorPoly, eval_chunkMirrorPoly, BytecodeMirrorPending]

end BinaryJoltQed.Piop.Stages
