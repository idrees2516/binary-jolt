import BinaryJoltQed.Piop.Composition.Full.KeccakLink.LinkDraws
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.FlagColumns
import BinaryJoltQed.Piop.Binary.Proofs.ScatteredHigh
import BinaryJoltQed.Piop.Integer.Proofs.Multilinear
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Early

/-!
# The `OneHot` member of a Keccak corner, as Rust builds it

`cornerMirrorBlock_checked_parsed` kept one premise: the `OneHot` member's sum is
`linkOneHotForm` of the parsed link block. This file takes the member as the library models
Rust's construction (`keccakEarlyPartition` with the products `KeccakEarlyShape.oneHotTerms`,
over the corner's committed table) and proves that premise.

## The member

The member's summand at the record $x$ is
$$\mathrm{eq}(r_{\rm link}, x) \Big(\sum_{u \text{ certified}} \beta_u A_u(x) \bar A_u(x)
  + \sum_u \beta_u \pi(r_u) + \sum_b G_b(x) (1 + Fl_0(x) + Fl_1(x))\Big),$$
with $A_u$, $\bar A_u$ the cycle and mirrored reads, $\pi$ the mirror target, $G_b$ the padding
piece of block $b$ and $Fl_f$ the flags
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264`, in
`members`; `crates/binary-jolt-verifier/src/stages/link/pointer.rs:345-370`,
`mirror_summand`; `crates/binary-jolt-verifier/src/stages/link/pointer.rs:618-639`,
`MirrorCertificate::residual`). Its claimed sum is zero.

## The argument

The padding piece $G_b$ weighs the layout columns of chunk $u$ with the padding coefficient
$\beta''_u$, so it is linear in those coefficients (`cyclePaddingPiece_weights`). The equality
weights sum to one over the record cube. In characteristic two, chunk $u$'s part
$\sum_x \mathrm{eq}(r, x) A_u \bar A_u + \pi(r_u)$ is the value of its combination of mirror
residuals at the cycle point (`eval_cornerMirrorCombination`). So the sum is
$\sum_u \beta_u \cdot (\text{combination of } u) + \sum_u \beta''_u B_u$, which is
`linkOneHotForm 0` (`keccakOneHotSum_parse`).

## Main definitions

* `keccakLinkEarlyDraws`: the parsed block as the early members' draws.
* `keccakOneHotSum`: the `OneHot` member's sum over the record cube.
* `keccakOneHotPadFactor`: the factor of chunk `u`'s padding coefficient in that sum.

## Main statements

* `keccakOneHotSum_parse`: the member's sum is `linkOneHotForm` of the parsed block.
* `cornerMirrorBlock_checked_member`: the link block step with the member's sum, with no premise
  about that sum.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open scoped ENNReal
open Interactive Verifier Verifier.Transcript MvPolynomial
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity)
open Ledger.Full (KeccakShape)
open Integer (cubeWeight)
open _root_.BinaryJoltQed.Full (pointerCommittedBits)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)

/-! ### The padding pieces are linear in the padding coefficients -/

/-- Chunk `i`'s padding coefficient, as `cyclePaddingPiece` reads it, is linear in the
coefficients. -/
private theorem paddingCoefficient_eq_sum {m : ℕ} (pad : Fin m → F128) (i : ℕ) :
    (if h : i < m then pad ⟨i, h⟩ else 0) =
      ∑ u, pad u * (if h : i < m then (Pi.single u 1 : Fin m → F128) ⟨i, h⟩ else 0) := by
  split_ifs with h
  · simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  · simp only [mul_zero, Finset.sum_const_zero]

/-- **A padding piece is linear in the padding coefficients**: its weight on a layout column is
$\sum_u \beta''_u$ times the weight of the piece with $\beta''$ the unit vector at `u`.

`crates/binary-jolt-verifier/src/stages/link/pointer/port.rs:99` (`padding_piece`) -/
theorem cyclePaddingPiece_weights (logT : ℕ) (pad : Fin (keccakCycleWidths logT).length → F128)
    (b : Fin (keccakCycleBlocks logT).length) (column : ℕ) :
    (cyclePaddingPiece logT pad b).weights column =
      ∑ u, pad u * (cyclePaddingPiece logT (Pi.single u 1) b).weights column := by
  simp only [cyclePaddingPiece, paddingPiece, List.mapIdx_eq_ofFn, List.sum_ofFn,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [paddingCoefficient_eq_sum pad]
  split_ifs
  all_goals first
    | rfl
    | exact (Finset.sum_eq_zero fun u _ => mul_zero (pad u)).symm

/-- The output at the position of padding piece `b` is that piece. -/
theorem KeccakCycleReads.output_paddingPosition {shape : KeccakEarlyShape}
    (reads : KeccakCycleReads shape) (b : Fin shape.blocks) :
    reads.output (shape.paddingPosition b) = .pointer (reads.padding b) := by
  have flag : ¬ (shape.paddingPosition b).val < 2 := by
    show ¬ 2 + shape.cycleChunks + shape.certified.length + b.val < 2
    omega
  have cycle : ¬ (shape.paddingPosition b).val < 2 + shape.cycleChunks := by
    show ¬ 2 + shape.cycleChunks + shape.certified.length + b.val < 2 + shape.cycleChunks
    omega
  have mirror : ¬ (shape.paddingPosition b).val <
      2 + shape.cycleChunks + shape.certified.length := by
    show ¬ 2 + shape.cycleChunks + shape.certified.length + b.val <
      2 + shape.cycleChunks + shape.certified.length
    omega
  rw [KeccakCycleReads.output, dite_eq_right_of_eq_false (eq_false flag),
    dite_eq_right_of_eq_false (eq_false cycle), dite_eq_right_of_eq_false (eq_false mirror)]
  exact congrArg (fun b => EarlyLinkOutput.pointer (reads.padding b))
    (Fin.ext (show 2 + shape.cycleChunks + shape.certified.length + b.val - 2 -
      shape.cycleChunks - shape.certified.length = b.val by omega))

/-! ### The member's columns at a record vertex -/

variable {logT : ℕ} (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable logT (committedBundle s)) (data : (committedBundle s).Data)
  (point : Fin logT → F128)
  (values : KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c)))

/-- **Flag $Fl_f$ of the record at vertex `x`**: the flag read of the corner's flag cells. It
does not depend on the link block. -/
def cornerFlagColumn (f : Fin 2)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) : F128 :=
  (earlyFlagRead (recordFlagLift (cornerFlagCell s keccak c logT view.logCommittedSheets)
    (vertexPoint x)) f).value (view.cells data)

/-- **Chunk `u`'s padding read on block `b` at the record vertex `x`**: the read of the padding
piece whose only nonzero coefficient is $\beta''_u = 1$. -/
def cornerPaddingColumn (u : Fin (keccakCycleWidths logT).length)
    (b : Fin (keccakCycleBlocks logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) : F128 :=
  ∑ j ∈ Finset.range (pointerCommittedBits (keccakCycleWidths logT)),
    (cyclePaddingPiece logT (Pi.single u 1) b).weights (pointerFlagColumns + j) *
      cellValue (view.cells data)
        (cornerCycleCell s keccak c logT view.logCommittedSheets (vertexIndex x) j)

variable (draws : KeccakEarlyDraws (keccakCycleShape logT))

/-- **The flag column at a record vertex** is `cornerFlagColumn`, whatever the draws. -/
theorem cornerLinkInputs_flagColumn (f : Fin 2)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).flagPosition f) x =
      cornerFlagColumn s keccak c view data f x := by
  change (earlyReadOf _ (keccakCycleChunkPlaces logT) _
    ((keccakCycleReads point draws).output ((keccakCycleShape logT).flagPosition f))).value
      (view.cells data) = _
  rw [KeccakCycleReads.output_flagPosition]
  rfl

/-- **The padding column of block `b` at a record vertex** is $\sum_u \beta''_u$ times chunk
`u`'s padding read. -/
theorem cornerLinkInputs_paddingColumn (b : Fin (keccakCycleBlocks logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).paddingPosition b) x =
      ∑ u, draws.padding u * cornerPaddingColumn s keccak c view data u b x := by
  rw [cornerLinkInputs_pointerColumn s keccak c view point draws values data
    ((keccakCycleReads point draws).output_paddingPosition b)]
  change ∑ j ∈ _, (cyclePaddingPiece logT draws.padding b).weights _ * _ - 0 = _
  rw [sub_zero]
  simp only [cornerPaddingColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cyclePaddingPiece_weights logT draws.padding b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

/-! ### The member's summand, product by product -/

/-- Summing a mapped `flatMap` sums each part. -/
private theorem sum_map_flatMap_parts {α β : Type} (l : List α) (g : α → List β) (h : β → F128) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **The value of `OneHot`'s products**, for column values `val`: per certified chunk
$\beta_u \cdot \mathrm{eq} \cdot A_u \bar A_u$, the constant times $\mathrm{eq}$, and per block
$\mathrm{eq} \cdot G_b \cdot (1 + Fl_0 + Fl_1)$. -/
theorem oneHotTerms_value (shape : KeccakEarlyShape) (mirror : Fin shape.cycleChunks → F128)
    (constant : F128) (val : EarlyColumn shape.wire → F128) :
    ((shape.oneHotTerms mirror constant).map fun t =>
        t.coefficient * (t.factors.map val).prod).sum =
      ∑ k, mirror shape.certified[k] * (val .equality *
          (val (.output (shape.cyclePosition shape.certified[k])) *
            val (.output (shape.mirrorPosition k)))) +
        (constant * val .equality +
          ∑ b, val .equality * val (.output (shape.paddingPosition b)) *
            (1 + val (.output (shape.flagPosition 0)) + val (.output (shape.flagPosition 1)))) := by
  simp only [KeccakEarlyShape.oneHotTerms, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.map_map, sum_map_flatMap_parts, Function.comp_def, List.prod_cons,
    List.prod_nil, List.map_nil, List.sum_nil, ← Fin.sum_univ_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
    (congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun b _ => by ring))

/-- **A member's sum over the record cube** is the sum of its terminal values at the record
vertices, with each output read as its column there. -/
theorem EarlyPartition.cubeSum_termsSummand {O : OracleBundle} (P : EarlyPartition O)
    (terms : List (EarlyTerm P.wire)) (data : O.Data) :
    Hosted.cubeSum (P.termsSummand terms data) =
      ∑ x, P.termsValue terms (fun o => P.column data o x) (vertexPoint x) := by
  rw [cube_eval]
  exact Finset.sum_congr rfl fun x _ =>
    (P.termsValue_eq_eval terms data _ _ fun o => (eval_column _ x).symm).symm

/-- **The `OneHot` member's sum**: its summand summed over the record cube. -/
def EarlyPartition.oneHotSum {O : OracleBundle} (P : EarlyPartition O) (data : O.Data) : F128 :=
  Hosted.cubeSum (P.termsSummand P.oneHotTerms data)

/-- **The equality weights sum to one** over the record cube. -/
theorem sum_cubeWeight_vertexIndex {n : ℕ} (r : Fin n → F128) :
    ∑ x : Vertex n, cubeWeight r (vertexIndex x) = 1 := by
  rw [sum_vertexIndex (fun i => cubeWeight r i), Fin.sum_univ_eq_sum_range (cubeWeight r),
    Integer.sum_cubeWeight_eq_one]

/-! ### The member's sum -/

/-- **The parsed link block as the early members' draws**: the scalars, then per chunk its
mirror and padding coefficients.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws` -/
def keccakLinkEarlyDraws (logT : ℕ) (draw : LinkDraw (keccakCycleWidths logT).length) :
    KeccakEarlyDraws (keccakCycleShape logT) where
  rho := draw.rho
  prefixCoefficient := draw.groupCoefficient
  certificate u := ⟨draw.mirror u, draw.padding u⟩

/-- **The `OneHot` member's sum** over the record cube of corner `c`, with the link draw `draw`:
the sum at every record vertex of the member's summand, whose columns read the corner's committed
table. The bytecode reduction tests that it is zero.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264` (in
`members`),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortLinkDraw::input_terms`,
`:65` (the target zero) -/
def keccakOneHotSum (draw : LinkDraw (keccakCycleWidths logT).length) : F128 :=
  (keccakEarlyPartition (keccakCycleShape logT) (keccakLinkEarlyDraws logT draw)
    (cornerLinkInputs s keccak c view point (keccakLinkEarlyDraws logT draw) values).link).oneHotSum
    data

/-- **Chunk `u`'s cycle read times its mirrored read** on the record of rank `rank`. -/
def cornerMirrorProduct (u : Fin (keccakCycleWidths logT).length) (rank : ℕ) : F128 :=
  (cycleDirectRead point u).chunkValue (keccakCycleChunk logT u)
      (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
        (keccakCycleChunk logT u)) *
    (cycleMirrorRead point u).chunkValue (keccakCycleChunk logT u)
      (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
        (keccakCycleChunk logT u))

/-- **The factor of chunk `u`'s padding coefficient** $\beta''_u$ in the member's sum:
$\sum_x \mathrm{eq}(r_{\rm link}, x) \sum_b G_{b,u}(x) (1 + Fl_0(x) + Fl_1(x))$, with $G_{b,u}$
chunk `u`'s padding read on block $b$. -/
def keccakOneHotPadFactor (u : Fin (keccakCycleWidths logT).length) : F128 :=
  ∑ x, cubeWeight values.linkPoint (vertexIndex x) *
    ∑ b, cornerPaddingColumn s keccak c view data u b x *
      (1 + cornerFlagColumn s keccak c view data 0 x + cornerFlagColumn s keccak c view data 1 x)

/-- **The member's sum, record by record**: the mirror products of the certified chunks, the
public constant and the padding products, each weighted by $\mathrm{eq}(r_{\rm link}, x)$. -/
theorem keccakOneHotSum_eq (draw : LinkDraw (keccakCycleWidths logT).length) :
    keccakOneHotSum s keccak c view data point values draw =
      ∑ x, (∑ k : Fin (keccakCycleCertified logT).length,
          (keccakLinkEarlyDraws logT draw).mirror (keccakCycleCertified logT)[k] *
            (cubeWeight values.linkPoint (vertexIndex x) *
              cornerMirrorProduct s keccak c view data point (keccakCycleCertified logT)[k]
                (vertexIndex x)) +
        (keccakMirrorConstant point (keccakLinkEarlyDraws logT draw) *
            cubeWeight values.linkPoint (vertexIndex x) +
          ∑ b, cubeWeight values.linkPoint (vertexIndex x) *
            (∑ u, draw.padding u * cornerPaddingColumn s keccak c view data u b x) *
            (1 + cornerFlagColumn s keccak c view data 0 x +
              cornerFlagColumn s keccak c view data 1 x))) := by
  rw [keccakOneHotSum, EarlyPartition.oneHotSum, EarlyPartition.cubeSum_termsSummand]
  refine Finset.sum_congr rfl fun x _ => (oneHotTerms_value (keccakCycleShape logT) _ _ _).trans ?_
  have eq : ∀ y : Vertex (keccakRecordBits (cornerCapacity keccak s.records c)),
      eval (vertexPoint y) (equalityPolynomial values.linkPoint) =
        cubeWeight values.linkPoint (vertexIndex y) := fun y => by
    rw [eval_equality, Binary.equalityWeight_vertexPoint_eq_cubeWeight]
    rfl
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
    (congrArg₂ (· + ·) (congrArg (_ * ·) (eq x)) (Finset.sum_congr rfl fun b _ => ?_))
  · exact congrArg (_ * ·) (congrArg₂ (· * ·) (eq x) (congrArg₂ (· * ·)
      (cornerLinkInputs_cycleColumn s keccak c view point _ values data _ x)
      (cornerLinkInputs_mirrorColumn s keccak c view point _ values data k x)))
  · exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (eq x)
      (cornerLinkInputs_paddingColumn s keccak c view data point values _ b x))
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
        (cornerLinkInputs_flagColumn s keccak c view data point values _ 0 x))
        (cornerLinkInputs_flagColumn s keccak c view data point values _ 1 x))

/-! ### From the member's sum to `linkOneHotForm` -/

/-- **A chunk's combination at the cycle point**, in characteristic two:
$\sum_x \mathrm{eq}(r, x) A_u(x) \bar A_u(x) + \pi(r_u)$, since the equality weights sum to one. -/
theorem eval_cornerMirrorCombination {n : ℕ} (r : Fin n → F128)
    (u : Fin (keccakCycleWidths logT).length) :
    eval point (cornerMirrorCombination s keccak c view data r u) =
      ∑ x : Vertex n, cubeWeight r (vertexIndex x) *
          cornerMirrorProduct s keccak c view data point u (vertexIndex x) +
        Protocol.mirrorTarget (keccakCycleChunkPoint point u) := by
  simp only [cornerMirrorCombination, map_sum, map_mul, eval_C, eval_cornerMirrorResidual,
    Binary.eq_bits_eq_cubeWeight, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_vertexIndex fun i => cubeWeight r i * cornerMirrorProduct s keccak c view data point u i,
    Fin.sum_univ_eq_sum_range (cubeWeight r), Integer.sum_cubeWeight_eq_one, one_mul,
    CharTwo.sub_eq_add]
  rfl

/-- **A sum over the certified chunks** is a sum over the chunks that need a mirror. -/
theorem sum_keccakCycleCertified (logT : ℕ) (f : Fin (keccakCycleWidths logT).length → F128) :
    ∑ k : Fin (keccakCycleCertified logT).length, f (keccakCycleCertified logT)[k] =
      ∑ u, if keccakNeedsMirror logT u then f u else 0 := by
  classical
  rw [← List.sum_ofFn, show (List.ofFn fun k => f (keccakCycleCertified logT)[k]) =
      (keccakCycleCertified logT).map f from List.ofFn_getElem_eq_map _ _,
    ← List.sum_toFinset f (show (keccakCycleCertified logT).Nodup from
      (List.nodup_finRange _).filter _), ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
  simp [keccakCycleCertified, keccakNeedsMirror]

/-- **The padding products sum to** $\sum_u \beta''_u B_u$. -/
private theorem sum_padding_products (draw : LinkDraw (keccakCycleWidths logT).length) :
    ∑ x, ∑ b, cubeWeight values.linkPoint (vertexIndex x) *
        (∑ u, draw.padding u * cornerPaddingColumn s keccak c view data u b x) *
        (1 + cornerFlagColumn s keccak c view data 0 x +
          cornerFlagColumn s keccak c view data 1 x) =
      ∑ u, draw.padding u * keccakOneHotPadFactor s keccak c view data values u := by
  simp only [keccakOneHotPadFactor, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (u : Fin (keccakCycleWidths logT).length) x => ∑ b, _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => by ring

/-- **The member's sum is `linkOneHotForm`** of the draw, for any draw that gives a mirror
coefficient only to chunks that need one: with no constant, chunk `u`'s combination at the record
and cycle points as the factor of $\beta_u$, and `keccakOneHotPadFactor` as that of
$\beta''_u$. -/
theorem keccakOneHotSum_eq_form (draw : LinkDraw (keccakCycleWidths logT).length)
    (mirrorFree : ∀ u, keccakNeedsMirror logT u = false → draw.mirror u = none) :
    keccakOneHotSum s keccak c view data point values draw =
      linkOneHotForm 0
        (fun u => eval point (cornerMirrorCombination s keccak c view data values.linkPoint u))
        (keccakOneHotPadFactor s keccak c view data values) draw := by
  rw [keccakOneHotSum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cubeWeight_vertexIndex, mul_one, sum_padding_products, linkOneHotForm, zero_add,
    Finset.sum_add_distrib, ← add_assoc]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have constant : keccakMirrorConstant point (keccakLinkEarlyDraws logT draw) =
      ∑ u : Fin (keccakCycleWidths logT).length, (keccakLinkEarlyDraws logT draw).mirror u *
        Protocol.mirrorTarget (keccakCycleChunkPoint point u) := rfl
  rw [sum_keccakCycleCertified logT fun u => (keccakLinkEarlyDraws logT draw).mirror u *
      ∑ x, cubeWeight values.linkPoint (vertexIndex x) *
        cornerMirrorProduct s keccak c view data point u (vertexIndex x),
    constant, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_cornerMirrorCombination, show (keccakLinkEarlyDraws logT draw).mirror u =
    (draw.mirror u).getD 0 from rfl]
  cases needs : keccakNeedsMirror logT u
  · rw [mirrorFree u needs]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none, zero_mul, add_zero,
      Option.map_none]
  · cases draw.mirror u with
    | none => simp only [↓reduceIte, Option.getD_none, zero_mul, add_zero, Option.map_none]
    | some β =>
      simp only [↓reduceIte, Option.getD_some, Option.map_some]
      rw [← mul_add]

/-- **The member's sum over the parsed block is `linkOneHotForm`.** This is the premise `form`
of `cornerMirrorBlock_checked_parsed`, with `combination` by definition. -/
theorem keccakOneHotSum_parse (block : Fin (linkBlockLength (keccakNeedsMirror logT)) → F128) :
    keccakOneHotSum s keccak c view data point values
        (parseLinkDraws (keccakNeedsMirror logT) block) =
      linkOneHotForm 0
        (fun u => eval point (cornerMirrorCombination s keccak c view data values.linkPoint u))
        (keccakOneHotPadFactor s keccak c view data values)
        (parseLinkDraws (keccakNeedsMirror logT) block) :=
  keccakOneHotSum_eq_form s keccak c view data point values _ fun u needs => by
    simp only [parseLinkDraws, needs, Bool.false_eq_true, ↓reduceIte]

/-- **The link block step on the `OneHot` member's sum.** The record point $r_{\rm link}$ and
the cycle point are fixed. The verifier draws the link block and continues with `k`. Suppose that
each continuation is sound from a zero `OneHot` sum, the member as Rust builds it over corner
`c`'s committed table. Then the whole is sound from vanishing combinations, at a price of $1/q$.
No premise about the member's sum remains.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264` (the `OneHot`
member) -/
theorem cornerMirrorBlock_checked_member {O M : OracleBundle} {A : Type}
    {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {k : (Fin (linkBlockLength (keccakNeedsMirror logT)) → F128) →
      Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge
      (Fin (linkBlockLength (keccakNeedsMirror logT)) → F128) p)}
    (price : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ block, Checked (k block) d
      (keccakOneHotSum s keccak c view data point values
        (parseLinkDraws (keccakNeedsMirror logT) block) = 0) post
      (errChild oracleRoles err block)) :
    Checked (.challenge _ k) d (CornerMirrorsVanish s keccak c view data values.linkPoint point)
      post err :=
  cornerMirrorBlock_checked_parsed s keccak c view data values.linkPoint point _ 0 _
    (keccakOneHotPadFactor s keccak c view data values)
    (keccakOneHotSum_parse s keccak c view data point values) (fun _ _ => rfl) price branches

end BinaryJoltQed.Piop.Reduce.Ports.Ported
