import BinaryJoltQed.Piop.Stages.Beside
import BinaryJoltQed.Piop.Stages.SheetFold
import BinaryJoltQed.Piop.Stages.Zicclsm.Occupancy

/-!
# The straddle value bind

Between `spartan.outer` and `router.slots` the verifier binds the value of every misaligned
access. Each declared straddle family $P$ (loads, slot $0$, then stores, slot $1$) has a value
identity over a cube of $n_P = m_P + 6 + \mathrm{slot}$ coordinates, the $m_P$ record bits and
the $6 + \mathrm{slot}$ bit-position bits: field tables $T_0, \dots, T_{2 + \mathrm{slot}}$
(trace, low word, high word and, for a store, the committed increment) with
$\sum_i T_i(g) = 0$ at every point $g$ of the cube. In characteristic two this says that each bit
of the access agrees with the bit of the two RAM words it straddles.

For each declared family in key order the verifier

1. draws a point $z_P$ of $n_P$ coordinates (`PhaseSite::StraddleValue`);
2. reads the $3 + \mathrm{slot}$ fields $v_i$, claimed to be $\tilde T_i(z_P)$, and checks
   $\sum_i v_i = 0$;
3. draws three coefficients $(\lambda_P, \mathrm{lo}_P, \mathrm{hi}_P)$
   (`PhaseSite::StraddleGather`) and adds $\lambda_P v_0 + \mathrm{lo}_P v_1 + \mathrm{hi}_P v_2$
   to the gather sum $G$.

The output claims are that $G$ is the true gather sum and, for a store, that the increment field
$v_3$ is $\tilde T_3(z_S)$. `router.slots` scales every gather by one coefficient $\alpha$, so it
reads only $G$; the store's increment goes on to `reduce.cycles` as a tensor claim.

## Main definitions

* `ClaimsWithGatherSum`: claims that carry a claimed and a true gather sum beside other claims.
* `ValueHolds`: the value identity of a family's field tables on the cube.
* `pointStage`, `fieldsStage`, `gatherStage`, `familyStage`: the three steps of one family.
* `gatherClaims`: the gather sum after one family.
* `ValueBindNested`, `valueBindStageAt`: the nested output claims and the stage for the declared
  families with them, and `valueBindClaims` its output claims; `straddleValueBindStage` is built
  from it.
* `ValueDraws`, `ValueBindOutput`: a family's point, fields and coefficients, and the stage's
  output with the claims before it and each declared family's values by name.
* `straddleValueBindStage`: the stage with that output, and `valueBindOutputClaims` its output
  claims, among them the store increment claim `ValueBindDeltaHolds`.
* `straddleValueBindTranscript`, `straddleValueBindChecks`: the stage's transcript from each
  declared family's values, and its checks.
* `ZicclsmOccupancy.valueBindLoss`: the error numerator $\sum_P (m_P + 7 + \mathrm{slot})$.

## Main statements

* `eval_familyStage`, `eval_straddleValueBind`: the verifier's checks of one family and of the
  stage, in transcript order.

## References

* `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:237-256`: the families, in key
  order.
* `crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:152-176` (`ValuePoint::draw`): the
  point $z_P$, drawn as `records[m] ++ theta`.
* `straddle.rs:179-255` (`ValuePoint::register`): the sum check (lines 188-196), the fields
  absorbed (line 197), the store increment kept as `delta_claim` (lines 200-209), the draw of
  $(\lambda, \mathrm{lo}, \mathrm{hi})$ (lines 222-225), $\lambda v_0$ added to the trace gather
  (`MixedClaim::register_with`, `crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:63`) and
  $\mathrm{lo}\, v_1 + \mathrm{hi}\, v_2$ to the RAM gather (lines 236-241).
* `crates/binary-jolt-verifier/src/stages/engine/prefix.rs:107-110`: `router.slots` adds
  $\alpha G_j$ for every gather $G_j$.

## Implementation notes

The error of step 1 is $n_P / |F|$: a false identity is a nonzero table on the cube, whose
multilinear reading vanishes at a uniform point with at most that probability. Rust charges
`GroupKind::Point { len }` the loss `len` (`crates/binary-jolt-verifier/src/grinding/phase.rs:73`)
with `len = m + 6 + slot`
(`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs:101-106`). The error of
step 3 is $1 / |F|$: the gather sum is affine in the three coefficients.

The last family's gather phase in Rust also accounts for the lane pair and the two slot
multipliers of `router.slots`: `PhaseSite::StraddleGather` of the closing family holds the groups
`Linear { len: 3 + 2 }` and `Linear { len: 2 }`
(`crates/binary-jolt-verifier/src/grinding/phase.rs:130-148`), and `gather_lambdas` consumes both
groups but squeezes only $(\lambda, \mathrm{lo}, \mathrm{hi})$; the slot reader squeezes the lane
pair and the two multipliers right after it
(`crates/binary-jolt-verifier/src/grinding/vector.rs:249-264`). Here those draws belong to
`router.slots`, which must therefore draw the lane pair and the two slot multipliers after this
stage, after the gather coefficients of the last family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Zicclsm

open Interactive Interaction
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped BigOperators ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle} {X : Type} {n e : ℕ}

/-- **Claims with a gather sum**: claims `x` that carry a claimed gather sum `claimed x`, whose
true value at the committed data `d` is `actual x d`, beside other claims `rest x d`. -/
structure ClaimsWithGatherSum (O : OracleBundle) (X : Type) where
  /-- The gather sum the verifier holds. -/
  claimed : X → F128
  /-- The true gather sum at the points and coefficients drawn so far. -/
  actual : X → O.Data → F128
  /-- The other claims. -/
  rest : X → O.Data → Prop

/-- The claims hold: the gather sum is true and so are the other claims. -/
def ClaimsWithGatherSum.Holds (A : ClaimsWithGatherSum O X) (x : X) (d : O.Data) : Prop :=
  A.claimed x = A.actual x d ∧ A.rest x d

/-- The claims `Pre` with an empty gather sum. -/
def ClaimsWithGatherSum.start (Pre : X → O.Data → Prop) : ClaimsWithGatherSum O X :=
  ⟨fun _ => 0, fun _ _ => 0, Pre⟩

/-- **The value identity** of a straddle family: its field tables `T d i` sum to zero at every
point of the cube. -/
def ValueHolds (T : O.Data → Fin (3 + e) → Fin (2 ^ n) → F128) (d : O.Data) : Prop :=
  ∀ g, ∑ i, T d i g = 0

/-- The claims after the point draw: the claims before it and the point $z_P$. -/
abbrev PointDrawn (X : Type) (n : ℕ) := WithValue X (Fin n → F128)

/-- The claims after the fields are sent: the point and the $3 + e$ fields. -/
abbrev FieldsSent (X : Type) (n e : ℕ) := WithValue (PointDrawn X n) (Fin (3 + e) → F128)

/-- The claims after the gather draw: the fields and $(\lambda, \mathrm{lo}, \mathrm{hi})$. -/
abbrev Gathered (X : Type) (n e : ℕ) := WithValue (FieldsSent X n e) (Fin 3 → F128)

variable (A : ClaimsWithGatherSum O X) (T : O.Data → Fin (3 + e) → Fin (2 ^ n) → F128)

/-- **The point draw** of a family: the verifier draws $z_P$. From true claims and a true value
identity, the fields' true readings at $z_P$ sum to zero; the draw charges $n / |F|$.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:152-176` -/
def pointStage : Stage O X (PointDrawn X n) :=
  drawStage (Fin n → F128) (fun x d => A.Holds x d ∧ ValueHolds T d)
    (fun y d => A.Holds y.claims d ∧ ∑ i, mleAt y.value (T d i) = 0)
    ((n : ℝ≥0∞) / Fintype.card F128)

/-- The claims after the fields are sent: the claims before the family hold and every field is
the true reading of its table at the point. -/
def FieldsTrue (y : FieldsSent X n e) (d : O.Data) : Prop :=
  A.Holds y.claims.claims d ∧ ∀ i, y.value i = mleAt y.claims.value (T d i)

/-- **The fields** of a family: the prover sends the $3 + e$ fields, the honest ones being the
tables' readings at the point, and the verifier checks that they sum to zero.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:188-197` -/
def fieldsStage : Stage O (PointDrawn X n) (FieldsSent X n e) where
  spec := OracleProtocolSpec.message (Fin (3 + e) → F128) fun _ => OracleProtocolSpec.done
  script :=
    protocol
      input x, oracles o
      prover sends v : Fin (3 + e) → F128 := fun i => mleAt x.value (T o i)
      verifier checks "straddle value" : ∑ i, v i = 0
      output ⟨x, v⟩, oracles o
  Pre y d := A.Holds y.claims d ∧ ∑ i, mleAt y.value (T d i) = 0
  Post := FieldsTrue A T
  err _ := 0
  errBound := 0

/-- **The gather sum after a family**: the verifier adds
$\lambda v_0 + \mathrm{lo}\, v_1 + \mathrm{hi}\, v_2$ to the gather sum, and the true sum adds the
same combination of the true readings. The other claims gain that each field past the third (the
store's increment) is the true reading. -/
def gatherClaims : ClaimsWithGatherSum O (Gathered X n e) where
  claimed y := A.claimed y.claims.claims.claims +
    ∑ i : Fin 3, y.value i * y.claims.value (Fin.castAdd e i)
  actual y d := A.actual y.claims.claims.claims d +
    ∑ i : Fin 3, y.value i * mleAt y.claims.claims.value (T d (Fin.castAdd e i))
  rest y d := A.rest y.claims.claims.claims d ∧
    ∀ j : Fin e, y.claims.value (Fin.natAdd 3 j) =
      mleAt y.claims.claims.value (T d (Fin.natAdd 3 j))

/-- **The gather draw** of a family: the verifier draws $(\lambda, \mathrm{lo}, \mathrm{hi})$ and
the fields fold into the gather sum; the draw charges $1 / |F|$.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:222-241` -/
def gatherStage : Stage O (FieldsSent X n e) (Gathered X n e) :=
  drawStage (Fin 3 → F128) (FieldsTrue A T) (gatherClaims A T).Holds
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **One straddle family**: the point draw, the fields and the gather draw. -/
def familyStage : Stage O X (Gathered X n e) :=
  (pointStage A T).seq ((fieldsStage A T).seq (gatherStage A T) id) id

/-- The claims after the value bind of the families `load` and `store`, in nested form: the input
claims, then each declared family's draws, loads first, positionally. `ValueBindOutput` names the
same claims by field (`ValueBindOutput.ofNested`). -/
def ValueBindNested (X : Type) : Option ℕ → Option ℕ → Type
  | none, none => X
  | some mL, none => Gathered X (mL + 6) 0
  | none, some mS => Gathered X (mS + 7) 1
  | some mL, some mS => Gathered (Gathered X (mL + 6) 0) (mS + 7) 1

variable (TL : (m : ℕ) → O.Data → Fin (3 + 0) → Fin (2 ^ (m + 6)) → F128)
  (TS : (m : ℕ) → O.Data → Fin (3 + 1) → Fin (2 ^ (m + 7)) → F128)

/-- **The claims after the value bind**: the gather sum after each declared family, loads first.
With no family they are the input claims. -/
def valueBindClaims : (load store : Option ℕ) → ClaimsWithGatherSum O (ValueBindNested X load store)
  | none, none => A
  | some mL, none => gatherClaims A (TL mL)
  | none, some mS => gatherClaims A (TS mS)
  | some mL, some mS => gatherClaims (gatherClaims A (TL mL)) (TS mS)

/-- **The value bind of the families `load` and `store` with nested output claims**: the stages
of the declared families in sequence, loads first, whose output claims nest the input claims and
each family's draws positionally. The load tables `TL m` and the store tables `TS m` are the field
tables of a family of record dimension `m`. Its input claims are `A.Holds` and the value identity
of each declared family, and its output claims are `(valueBindClaims A TL TS load store).Holds`.
With both families the store's value identity passes beside the load family; with none it is the
empty stage. `straddleValueBindStage` runs it at the occupancy and names its output. -/
def valueBindStageAt : (load store : Option ℕ) → Stage O X (ValueBindNested X load store)
  | none, none => passStage A.Holds
  | some mL, none => familyStage A (TL mL)
  | none, some mS => familyStage A (TS mS)
  | some mL, some mS =>
    ((familyStage A (TL mL)).beside (ValueHolds (TS mS))).seq
      (familyStage (gatherClaims A (TL mL)) (TS mS)) id

/-- The value identity of every declared family. -/
def StraddleValuesHold (occ : ZicclsmOccupancy) (d : O.Data) : Prop :=
  (∀ m, occ.load = some m → ValueHolds (TL m) d) ∧
    ∀ m, occ.store = some m → ValueHolds (TS m) d

/-! ## The named output -/

/-- **The values of one straddle family** that the verifier holds after it, in the order it
reads them (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:152-241`). -/
structure ValueDraws (n e : ℕ) where
  /-- The point $z_P$ of $n$ coordinates, drawn by the verifier: the $m_P$ record coordinates,
  then the bit-position coordinates
  (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:162-165`). -/
  point : Fin n → F128
  /-- The $3 + e$ fields $v_i$ sent by the prover, claimed to be $\tilde T_i(z_P)$; the verifier
  checks $\sum_i v_i = 0$ (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:188-196`).
  For a store, $v_3$ is the increment field
  (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:200-209`). -/
  fields : Fin (3 + e) → F128
  /-- The coefficients $(\lambda_P, \mathrm{lo}_P, \mathrm{hi}_P)$, drawn by the verifier after the
  fields (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:222-225`). -/
  coeffs : Fin 3 → F128

namespace ValueDraws

variable (f : ValueDraws n e)

/-- The family's term $\lambda_P v_0 + \mathrm{lo}_P v_1 + \mathrm{hi}_P v_2$ of the gather sum
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:226-241`). -/
def gather : F128 :=
  ∑ i : Fin 3, f.coeffs i * f.fields (Fin.castAdd e i)

/-- The same term at the true readings $\tilde T_i(z_P)$ of the tables `T d`. -/
def trueGather (T : O.Data → Fin (3 + e) → Fin (2 ^ n) → F128) (d : O.Data) : F128 :=
  ∑ i : Fin 3, f.coeffs i * mleAt f.point (T d (Fin.castAdd e i))

/-- Every field past the third (the store's increment) is the true reading at $z_P$. -/
def IncrementTrue (T : O.Data → Fin (3 + e) → Fin (2 ^ n) → F128) (d : O.Data) : Prop :=
  ∀ j : Fin e, f.fields (Fin.natAdd 3 j) = mleAt f.point (T d (Fin.natAdd 3 j))

/-- The draws of a family in its nested output claims. -/
def ofGathered (y : Gathered X n e) : ValueDraws n e :=
  ⟨y.claims.claims.value, y.claims.value, y.value⟩

end ValueDraws

/-- **The values of a family that the occupancy may declare**: `F m` for a declared family of
record dimension `m`, nothing for an undeclared one. -/
def IfDeclared (F : ℕ → Type) : Option ℕ → Type
  | none => Unit
  | some m => F m

/-- Reads `g m v` off the values `v` of a declared family of record dimension `m`, and `z` off an
undeclared one. -/
def IfDeclared.elim {F : ℕ → Type} {α : Sort _} (z : α) (g : ∀ m, F m → α) :
    (k : Option ℕ) → IfDeclared F k → α
  | none, _ => z
  | some m, v => g m v

/-- **The output of the straddle value bind** for the occupancy `occ`: the claims before it and
the values of each declared family, loads first. The verifier's gather sum is
`ValueBindOutput.gatherSum`. -/
structure ValueBindOutput (X : Type) (occ : ZicclsmOccupancy) where
  /-- The claims before the value bind (the outer claims), passed on unchanged. -/
  claims : X
  /-- The load family's point, fields and coefficients, when declared (slot $0$, three fields). -/
  load : IfDeclared (fun m => ValueDraws (m + 6) 0) occ.load
  /-- The store family's point, fields and coefficients, when declared (slot $1$, four fields, the
  last the increment). -/
  store : IfDeclared (fun m => ValueDraws (m + 7) 1) occ.store

namespace ValueBindOutput

variable {occ : ZicclsmOccupancy}

/-- **The verifier's gather sum** $G$ after the value bind: the gather sum before it plus each
declared family's term $\lambda_P v_0 + \mathrm{lo}_P v_1 + \mathrm{hi}_P v_2$, loads first.
`router.slots` reads it (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:254-255`
pushes each family's gathers). -/
def gatherSum (y : ValueBindOutput X occ) : F128 :=
  A.claimed y.claims + IfDeclared.elim 0 (fun _ f => f.gather) occ.load y.load +
    IfDeclared.elim 0 (fun _ f => f.gather) occ.store y.store

/-- The output with named fields of the nested output claims `y`. -/
def ofNested : {load store : Option ℕ} → ValueBindNested X load store →
    ValueBindOutput X ⟨load, store⟩
  | none, none, y => ⟨y, (), ()⟩
  | some m, none, y =>
    ⟨(show Gathered X (m + 6) 0 from y).claims.claims.claims, ValueDraws.ofGathered y, ()⟩
  | none, some m, y =>
    ⟨(show Gathered X (m + 7) 1 from y).claims.claims.claims, (), ValueDraws.ofGathered y⟩
  | some mL, some mS, y =>
    let y : Gathered (Gathered X (mL + 6) 0) (mS + 7) 1 := y
    ⟨y.claims.claims.claims.claims.claims.claims, ValueDraws.ofGathered y.claims.claims.claims,
      ValueDraws.ofGathered y⟩

end ValueBindOutput

/-- **The store increment claim after the value bind**: with a declared store family of record
dimension `m`, its increment field $v_3$ is the true reading $\tilde T_3(z_S)$ of its increment
table at its value point; with none, no claim. No later stage of the front consumes it: Rust
pushes it as the committed `delta_claim` of the store family
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:200-209`), which `memory.read`
reduces. -/
def ValueBindDeltaHolds {occ : ZicclsmOccupancy} (y : ValueBindOutput X occ) (d : O.Data) :
    Prop :=
  IfDeclared.elim True (fun m f => f.IncrementTrue (TS m) d) occ.store y.store

/-- **The claims after the value bind** on the named output: the verifier's gather sum is the true
gather sum (each family's term at the true readings $\tilde T_i(z_P)$), the claims before it hold
apart from their gather sum, and a declared store's increment field is the true reading. -/
def valueBindOutputClaims (occ : ZicclsmOccupancy) :
    ClaimsWithGatherSum O (ValueBindOutput X occ) where
  claimed y := y.gatherSum A
  actual y d := A.actual y.claims d +
    IfDeclared.elim 0 (fun m f => f.trueGather (TL m) d) occ.load y.load +
    IfDeclared.elim 0 (fun m f => f.trueGather (TS m) d) occ.store y.store
  rest y d := A.rest y.claims d ∧ ValueBindDeltaHolds TS y d

/-- **The straddle value bind**, stage 1.5, for the occupancy `occ`: for each declared family in
key order, loads first, the verifier draws the point, receives and checks the fields, and draws
the coefficients (`eval_straddleValueBind`). It outputs the claims before it and every declared
family's values by name (`ValueBindOutput`). Its input claims are `A.Holds` and the value identity
of each declared family; its output claims are `(valueBindOutputClaims A TL TS occ).Holds`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:237-257` -/
def straddleValueBindStage (occ : ZicclsmOccupancy) : Stage O X (ValueBindOutput X occ) :=
  (valueBindStageAt A TL TS occ.load occ.store).seq
    (passStage (valueBindOutputClaims A TL TS occ).Holds) ValueBindOutput.ofNested

/-! ## The verifier's checks -/

/-- The check on a family's fields: they sum to zero
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:188-196`). -/
def ValueDraws.check (f : ValueDraws n e) : Choreo.VerifierCheck :=
  ⟨"straddle value", decide (∑ i, f.fields i = 0)⟩

/-- **The transcript of one family**: the point the verifier draws, the fields the prover sends
and the coefficients the verifier draws, in this order. -/
def familyTranscript (f : ValueDraws n e) : OracleTranscript (familyStage A T).spec :=
  (pointStage A T).seqTranscript ((fieldsStage A T).seq (gatherStage A T) id)
    ⟨f.point, ⟨⟩⟩ ((fieldsStage A T).seqTranscript (gatherStage A T) ⟨f.fields, ⟨⟩⟩
      ⟨f.coeffs, ⟨⟩⟩)

/-- **The verifier's checks of one family**: it draws the point $z_P$, receives the fields and
checks that they sum to zero, and draws the coefficients; it outputs the input claims with the
point, the fields and the coefficients, and keeps the committed data. -/
theorem eval_familyStage (x : X) (d : O.Data) (f : ValueDraws n e) :
    ((familyStage A T).script x).eval d (familyTranscript A T f) =
      ([f.check], ⟨⟨⟨x, f.point⟩, f.fields⟩, f.coeffs⟩, d) := by
  have point :
      ((pointStage A T).script x).eval d ⟨f.point, ⟨⟩⟩ = ([], ⟨x, f.point⟩, d) := rfl
  have fields : ((fieldsStage A T).script ⟨x, f.point⟩).eval d ⟨f.fields, ⟨⟩⟩ =
      ([f.check], ⟨⟨x, f.point⟩, f.fields⟩, d) := rfl
  have gather :
      ((gatherStage A T).script ⟨⟨x, f.point⟩, f.fields⟩).eval d ⟨f.coeffs, ⟨⟩⟩ =
      ([], ⟨⟨⟨x, f.point⟩, f.fields⟩, f.coeffs⟩, d) := rfl
  refine (Stage.eval_seq _ _ id x d _ _).trans ?_
  erw [point]
  dsimp only [id]
  erw [Stage.eval_seq, fields]
  dsimp only [id]
  erw [gather]
  rfl

/-- **The transcript of the value bind**: the transcript of each declared family, loads first. -/
def straddleValueBindTranscript : (occ : ZicclsmOccupancy) →
    IfDeclared (fun m => ValueDraws (m + 6) 0) occ.load →
    IfDeclared (fun m => ValueDraws (m + 7) 1) occ.store →
    OracleTranscript (straddleValueBindStage A TL TS occ).spec
  | ⟨none, none⟩, _, _ =>
    Stage.seqTranscript (valueBindStageAt A TL TS none none)
      (passStage (valueBindOutputClaims A TL TS _).Holds) (input := ValueBindOutput.ofNested)
      ⟨⟩ ⟨⟩
  | ⟨some mL, none⟩, load, _ =>
    Stage.seqTranscript (valueBindStageAt A TL TS (some mL) none)
      (passStage (valueBindOutputClaims A TL TS _).Holds) (input := ValueBindOutput.ofNested)
      (familyTranscript A (TL mL) load) ⟨⟩
  | ⟨none, some mS⟩, _, store =>
    Stage.seqTranscript (valueBindStageAt A TL TS none (some mS))
      (passStage (valueBindOutputClaims A TL TS _).Holds) (input := ValueBindOutput.ofNested)
      (familyTranscript A (TS mS) store) ⟨⟩
  | ⟨some mL, some mS⟩, load, store =>
    Stage.seqTranscript (valueBindStageAt A TL TS (some mL) (some mS))
      (passStage (valueBindOutputClaims A TL TS _).Holds) (input := ValueBindOutput.ofNested)
      (((familyStage A (TL mL)).beside (ValueHolds (TS mS))).seqTranscript
        (familyStage (gatherClaims A (TL mL)) (TS mS)) (input := id)
        (familyTranscript A (TL mL) load) (familyTranscript (gatherClaims A (TL mL)) (TS mS) store))
      ⟨⟩

/-- **The checks of the value bind**: one check that the fields sum to zero per declared family,
loads first. -/
def straddleValueBindChecks (occ : ZicclsmOccupancy)
    (load : IfDeclared (fun m => ValueDraws (m + 6) 0) occ.load)
    (store : IfDeclared (fun m => ValueDraws (m + 7) 1) occ.store) : List Choreo.VerifierCheck :=
  IfDeclared.elim [] (fun _ f => [f.check]) occ.load load ++
    IfDeclared.elim [] (fun _ f => [f.check]) occ.store store

/-- **The verifier's checks of the straddle value bind**, in transcript order. For each declared
family, loads first, the verifier draws the point $z_P$, receives the fields $v_i$ and checks
$\sum_i v_i = 0$ (`"straddle value"`), then draws the coefficients
$(\lambda_P, \mathrm{lo}_P, \mathrm{hi}_P)$. It outputs the input claims `x` and each declared
family's point, fields and coefficients as read off the transcript, and keeps the committed data.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:237-257` -/
theorem eval_straddleValueBind (occ : ZicclsmOccupancy) (x : X) (d : O.Data)
    (load : IfDeclared (fun m => ValueDraws (m + 6) 0) occ.load)
    (store : IfDeclared (fun m => ValueDraws (m + 7) 1) occ.store) :
    ((straddleValueBindStage A TL TS occ).script x).eval d
        (straddleValueBindTranscript A TL TS occ load store) =
      (straddleValueBindChecks occ load store, ⟨x, load, store⟩, d) := by
  rcases occ with ⟨_ | mL, _ | mS⟩
  · exact (Stage.eval_seq (valueBindStageAt A TL TS none none)
      (passStage (valueBindOutputClaims A TL TS ⟨none, none⟩).Holds) ValueBindOutput.ofNested x d
      ⟨⟩ ⟨⟩).trans rfl
  · have family : ((valueBindStageAt A TL TS none (some mS)).script x).eval d
        (familyTranscript A (TS mS) store) = _ := eval_familyStage A (TS mS) x d store
    refine (Stage.eval_seq (valueBindStageAt A TL TS none (some mS))
      (passStage (valueBindOutputClaims A TL TS ⟨none, some mS⟩).Holds) ValueBindOutput.ofNested
      x d
      (familyTranscript A (TS mS) store) ⟨⟩).trans ?_
    dsimp only
    rw [family]
    rfl
  · have family : ((valueBindStageAt A TL TS (some mL) none).script x).eval d
        (familyTranscript A (TL mL) load) = _ := eval_familyStage A (TL mL) x d load
    refine (Stage.eval_seq (valueBindStageAt A TL TS (some mL) none)
      (passStage (valueBindOutputClaims A TL TS ⟨some mL, none⟩).Holds) ValueBindOutput.ofNested
      x d
      (familyTranscript A (TL mL) load) ⟨⟩).trans ?_
    dsimp only
    rw [family]
    rfl
  · change ValueDraws (mL + 6) 0 at load
    change ValueDraws (mS + 7) 1 at store
    have first : (((familyStage A (TL mL)).beside (ValueHolds (TS mS))).script x).eval d
        (familyTranscript A (TL mL) load) = _ := eval_familyStage A (TL mL) x d load
    have both : ((valueBindStageAt A TL TS (some mL) (some mS)).script x).eval d
        (((familyStage A (TL mL)).beside (ValueHolds (TS mS))).seqTranscript
          (familyStage (gatherClaims A (TL mL)) (TS mS)) (input := id)
          (familyTranscript A (TL mL) load)
          (familyTranscript (gatherClaims A (TL mL)) (TS mS) store)) = _ :=
      Stage.eval_seq ((familyStage A (TL mL)).beside (ValueHolds (TS mS)))
        (familyStage (gatherClaims A (TL mL)) (TS mS)) id x d (familyTranscript A (TL mL) load)
        (familyTranscript (gatherClaims A (TL mL)) (TS mS) store)
    refine (Stage.eval_seq (valueBindStageAt A TL TS (some mL) (some mS))
      (passStage (valueBindOutputClaims A TL TS ⟨some mL, some mS⟩).Holds) ValueBindOutput.ofNested
      x d (((familyStage A (TL mL)).beside (ValueHolds (TS mS))).seqTranscript
          (familyStage (gatherClaims A (TL mL)) (TS mS)) (input := id)
          (familyTranscript A (TL mL) load)
          (familyTranscript (gatherClaims A (TL mL)) (TS mS) store)) ⟨⟩).trans ?_
    dsimp only
    rw [both]
    dsimp only
    rw [first]
    dsimp only [id]
    rw [eval_familyStage]
    rfl

end BinaryJoltQed.Piop.Stages.Zicclsm

namespace BinaryJoltQed.Piop.Stages.ZicclsmOccupancy

/-- **The error numerator of the value bind**: $m_L + 7$ for a declared load family and
$m_S + 8$ for a declared store family, the point draw's $m_P + 6 + \mathrm{slot}$ and one for the
gather draw. Rust prices the point at its length
(`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs:203-211`) and the gather phase at the
largest sum of its linear groups' losses over one relation (`bitz.rs:212-219`,
`crates/binary-jolt-verifier/src/grinding/phase.rs:199-217`), each linear group contributing one.
A family's gather phase has one linear group, except the closing family's, which has a second
group, for the two slot multipliers, in the same relation
(`crates/binary-jolt-verifier/src/grinding/phase.rs:136-148`); Rust charges that phase two. Here
the first group's gather draw counts toward the value bind and the second group toward
`router.slots`, as its `1 / |F|` at `(c_0, α)`. `router.slots` also charges `1 / |F|` for the lane
pair, which Rust folds into the first group, so these draws cost three here against Rust's two. -/
def valueBindLoss (occ : ZicclsmOccupancy) : ℕ :=
  (occ.load.map (· + 7)).getD 0 + (occ.store.map (· + 8)).getD 0

/-- **A bound $n$ on every family's record dimension bounds the value bind's numerator** by
$2n + 15$: a declared load family adds $m_L + 7$ and a declared store family $m_S + 8$. -/
theorem valueBindLoss_le_of_records_le (occ : ZicclsmOccupancy) {n : ℕ}
    (h : ∀ family, (occ.records family).getD 0 ≤ n) : occ.valueBindLoss ≤ 2 * n + 15 := by
  have hL := h .load
  have hS := h .store
  rcases occ with ⟨_ | mL, _ | mS⟩ <;>
    simp only [records, valueBindLoss, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some] at hL hS ⊢ <;> omega

end BinaryJoltQed.Piop.Stages.ZicclsmOccupancy
