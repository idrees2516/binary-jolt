import BinaryJoltQed.Piop.Stages.Beside
import BinaryJoltQed.Piop.Stages.MapOut
import BinaryJoltQed.Piop.Stages.M.Bridge.Cycles
import BinaryJoltQed.Piop.Stages.Seq
import BinaryJoltQed.Piop.Stages.SheetFold

/-!
# The M checks after `router.cycles`

With reserved M ranks, the gather member of `router.cycles` leaves, at the cycle point $r_3$,
one pushed weight $W_j(r_{\mathrm{bit}}, r_3)$ per registered source and the column reads of the
read plan; the native routers leave $\mathrm{Advice}(r_3)$. The verifier then
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, lines 768-776)

1. reads the M table's coverage contribution $\mathrm{count}_M$ and checks the advice coverage
   equation $\mathrm{count}_M + \mathrm{Advice}(r_3) = 0$ (`m.read_coverage`;
   `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage`, lines 262-280).
   Without port flags or Xbigint classes the residual of `advice_residual` is this sum
   (`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::advice_residual`,
   lines 142-152);
2. draws, in the phase `PhaseSite::PointerCertificate`, one coefficient $c_j$ per gather, the
   coverage coefficient $\beta$, the certificate point $\tau \in \mathbb{F}^m$ and the affine
   mirror coefficients $\mu$ (`m.prepare`;
   `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`,
   lines 159-191). The input claim of the record member that `memory.bytecode` hosts is
   $\sum_j c_j W_j + \beta\,\mathrm{count}_M$;
3. draws one $\gamma_k$ per column read and hands $\sum_k \gamma_k\,\mathrm{read}_k$ to
   `reduce.cycles` (`plan.column_claim`;
   `crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`,
   lines 137-169). Without reads it draws nothing.

`RecordView` holds the values the stages read and their true values. The record member proves
$\sum_j c_j \bar W_j + \beta\,\overline{\mathrm{count}} + \sum_i \mathrm{eq}(\tau, i)\,
\mathrm{res}_\mu(i)$ (`RecordView.recordTotal`), where $\bar W_j$ and
$\overline{\mathrm{count}}$ are the true pushed weights and the true count, and
$\mathrm{res}_\mu(i)$ is the pointer certificate's residual of record $i$, which vanishes for every
$\mu$ on a certified pointer.

## Main definitions

* `M.RecordView`: the claimed and true values, and the pointer residual.
* `M.MChecksOutput`: the claims after the M checks, one field per value sent or drawn.
* `M.RecordView.ChecksPre`, `M.RecordView.ChecksPost`: the input and output claims.
* `M.mCoverageCheckStage`: the coverage contribution and the coverage check.
* `M.pointerCertDrawStage`: the draws of $(c, \beta)$, $\tau$ and $\mu$.
* `M.readPlanClaimStage`: the draw of the $\gamma_k$.
* `M.mChecksStage`: the three in sequence, from the input claims to `M.MChecksOutput`.
* `M.postCyclesMStage`: the M checks after `router.cycles`, with the claims of other components
  passed on and the output nested in draw order (`RecordView.toFolded`).
* `M.cyclesRecordView`: the view on the output of `M.rv64imRouterCyclesStage`.

## Main statements

* `M.postCyclesMStage_eq_bind`: the script of `M.postCyclesMStage`, by `rfl`.

`M/Bridge/CoverageCert.lean` certifies the stages and computes their error.

## Implementation notes

Rust draws $(c, \beta, \tau, \mu)$ in one phase with no message between them, so the three draws
here are consecutive challenges. The claims between them say what the remaining draws need: after
$(c, \beta)$ the discrepancy of the record claim must equal the residual sum at every $(\tau, \mu)$,
and after $\tau$ at every $\mu$. Only the M table with reserved ranks is modelled: its placement
always has a pointer
(`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::pointer`, lines 368-371),
so the verifier always reads one contribution.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer (multilinearAt)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

namespace M

/-- **The claims after the M checks**, for input claims of type `I`, `n` gathers, `r` column
reads, $m$ record variables and `mirrors` mirror coefficients: the input claims passed on, the
coverage contribution $\mathrm{count}_M$ the prover sent, the drawn gather and coverage
coefficients $(c, \beta)$, the certificate point $\tau$, the mirror coefficients $\mu$ and the
read coefficients $\gamma$. -/
structure MChecksOutput (I : Type) (n r logRecords mirrors : ℕ) where
  /-- The input claims, passed on unchanged. -/
  claims : I
  /-- The M table's coverage contribution $\mathrm{count}_M$. -/
  count : F128
  /-- The gather coefficients $c_j$ at `j.castSucc` and the coverage coefficient $\beta$ at
  `Fin.last n`. -/
  combine : Fin (n + 1) → F128
  /-- The certificate point $\tau$. -/
  point : Fin logRecords → F128
  /-- The mirror coefficients $\mu$. -/
  mirror : Fin mirrors → F128
  /-- The read coefficients $\gamma_k$. -/
  readCoeffs : Fin r → F128

/-- **The values the M checks after `router.cycles` read**, for `n` gathers and `r` column reads,
from input claims of type `I`: the pushed weights, the column reads and $\mathrm{Advice}(r_3)$ that
the input carries, their true values, the true coverage contribution
$\overline{\mathrm{count}} = \sum_{i < \mathit{live}} \prod_u D_u(i)$ at $r_3$, and the pointer
certificate's residual $\mathrm{res}_\mu(i)$ of each of the $2^m$ record slots at the mirror
coefficients $\mu$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RecordReduction` (lines 282-295) -/
structure RecordView (O : OracleBundle) (I : Type) (n r : ℕ) where
  /-- The number $m$ of record variables. -/
  logRecords : ℕ
  /-- The number of mirror coefficients. -/
  mirrors : ℕ
  /-- The pushed weights $W_j(r_{\mathrm{bit}}, r_3)$. -/
  pushed : I → Fin n → F128
  /-- The column reads, in read-plan order. -/
  reads : I → Fin r → F128
  /-- The cell $\mathrm{Advice}(r_3)$. -/
  advice : I → F128
  /-- The true pushed weights. -/
  truePushed : I → O.Data → Fin n → F128
  /-- The true column reads. -/
  trueReads : I → O.Data → Fin r → F128
  /-- The true $\mathrm{Advice}(r_3)$. -/
  trueAdvice : I → O.Data → F128
  /-- The true coverage contribution of the M table at $r_3$. -/
  trueCount : I → O.Data → F128
  /-- The pointer certificate's residual $\mathrm{res}_\mu(i)$ of record `i`. -/
  residual : I → O.Data → (Fin mirrors → F128) → Fin (2 ^ logRecords) → F128
  /-- **The residual is affine in the mirror coefficients** at every record. The pointer
  certificate is built so: each mirror and padding coefficient multiplies a term that reads no
  coefficient (`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618`,
  `MirrorCertificate::residual`, and `MirrorCoefficients::affine_draws`, lines 256-264, which
  sizes the coefficient vector); the mirror draw relies on it. -/
  mirror_affine : ∀ x d i, ∃ (a : F128) (b : Fin mirrors → F128), ∀ μ,
    residual x d μ i = a + ∑ k, b k * μ k

namespace RecordView

variable {O : OracleBundle} {I : Type} {n r : ℕ} (V : RecordView O I n r)
  (Rest : I → O.Data → Prop)

/-- **The pushed weights are true.** -/
def PushedHold (x : I) (d : O.Data) : Prop := V.pushed x = V.truePushed x d

/-- **The column reads are true.** -/
def ReadsHold (x : I) (d : O.Data) : Prop := V.reads x = V.trueReads x d

/-- **The pointer is certified**: its residual vanishes on every record at every $\mu$. -/
def Certified (x : I) (d : O.Data) : Prop := ∀ μ i, V.residual x d μ i = 0

/-- **The coverage identity at $r_3$**: the true count plus the true $\mathrm{Advice}(r_3)$ is
zero. -/
def Covered (x : I) (d : O.Data) : Prop := V.trueCount x d + V.trueAdvice x d = 0

/-- **The claims every stage passes on**: the claims `Rest` of other components and a true
$\mathrm{Advice}(r_3)$. -/
def Keep (x : I) (d : O.Data) : Prop := Rest x d ∧ V.advice x = V.trueAdvice x d

/-- The input claims with the coverage contribution $\mathrm{count}_M$. -/
abbrev Counted (I : Type) := WithValue I F128

/-- The claims after the draw of $(c, \beta)$: $c_j$ at `j.castSucc`, $\beta$ at `Fin.last n`. -/
abbrev Combined (I : Type) (n : ℕ) := WithValue (Counted I) (Fin (n + 1) → F128)

/-- The claims after the draw of $\tau$. -/
abbrev Pointed := WithValue (Combined I n) (Fin V.logRecords → F128)

/-- The claims after the draw of $\mu$. -/
abbrev Mirrored := WithValue V.Pointed (Fin V.mirrors → F128)

/-- The claims after the draw of the read coefficients $\gamma_k$. -/
abbrev Folded := WithValue V.Mirrored (Fin r → F128)

/-- The input claims under the claims after $(c, \beta)$. -/
abbrev Combined.input (y : Combined I n) : I := y.claims.claims

/-- The coverage contribution $\mathrm{count}_M$ the prover sent. -/
abbrev Combined.count (y : Combined I n) : F128 := y.claims.value

/-- The gather coefficient $c_j$. -/
abbrev Combined.coeff (y : Combined I n) (j : Fin n) : F128 := y.value j.castSucc

/-- The coverage coefficient $\beta$. -/
abbrev Combined.beta (y : Combined I n) : F128 := y.value (Fin.last n)

/-- The claims after $(c, \beta)$, under the claims after $\tau$. -/
abbrev Pointed.combined {V : RecordView O I n r} (z : V.Pointed) : Combined I n := z.claims

/-- The certificate point $\tau$. -/
abbrev Pointed.point {V : RecordView O I n r} (z : V.Pointed) : Fin V.logRecords → F128 := z.value

/-- The claims after $\tau$, under the claims after $\mu$. -/
abbrev Mirrored.pointed {V : RecordView O I n r} (w : V.Mirrored) : V.Pointed := w.claims

/-- The claims after $(c, \beta)$, under the claims after $\mu$. -/
abbrev Mirrored.combined {V : RecordView O I n r} (w : V.Mirrored) : Combined I n := w.claims.claims

/-- The input claims, under the claims after $\mu$. -/
abbrev Mirrored.input {V : RecordView O I n r} (w : V.Mirrored) : I := w.claims.claims.claims.claims

/-- The mirror coefficients $\mu$. -/
abbrev Mirrored.mirror {V : RecordView O I n r} (w : V.Mirrored) : Fin V.mirrors → F128 := w.value

/-- The claims after $\mu$, under the claims after $\gamma$. -/
abbrev Folded.mirrored {V : RecordView O I n r} (u : V.Folded) : V.Mirrored := u.claims

/-- The input claims, under the claims after $\gamma$. -/
abbrev Folded.input {V : RecordView O I n r} (u : V.Folded) : I :=
  u.claims.claims.claims.claims.claims

/-- The read coefficients $\gamma_k$. -/
abbrev Folded.readCoeffs {V : RecordView O I n r} (u : V.Folded) : Fin r → F128 := u.value

/-- **The discrepancy of the record claim** at $(c, \beta)$:
$\sum_j c_j (W_j - \bar W_j) + \beta (\mathrm{count}_M - \overline{\mathrm{count}})$. -/
def gap (y : Combined I n) (d : O.Data) : F128 :=
  ∑ j, y.value j.castSucc * (V.pushed y.claims.claims j - V.truePushed y.claims.claims d j) +
    y.value (Fin.last n) * (y.claims.value - V.trueCount y.claims.claims d)

/-- **The residual sum** $\sum_i \mathrm{eq}(\tau, i)\,\mathrm{res}_\mu(i)$. -/
def mirrorSum (x : I) (d : O.Data) (τ : Fin V.logRecords → F128) (μ : Fin V.mirrors → F128) :
    F128 :=
  multilinearAt τ (V.residual x d μ)

/-- **The input claim of the record member**, $\sum_j c_j W_j + \beta\,\mathrm{count}_M$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:176-187` -/
def recordClaim (w : V.Mirrored) : F128 :=
  ∑ j, w.claims.claims.value j.castSucc * V.pushed w.claims.claims.claims.claims j +
    w.claims.claims.value (Fin.last n) * w.claims.claims.claims.value

/-- The true part of the record member's sum, $\sum_j c_j \bar W_j + \beta\,
\overline{\mathrm{count}}$. -/
def recordBase (w : V.Mirrored) (d : O.Data) : F128 :=
  ∑ j, w.claims.claims.value j.castSucc * V.truePushed w.claims.claims.claims.claims d j +
    w.claims.claims.value (Fin.last n) * V.trueCount w.claims.claims.claims.claims d

/-- **The sum the record member proves**: the true part plus the residual sum. -/
def recordTotal (w : V.Mirrored) (d : O.Data) : F128 :=
  V.recordBase w d + V.mirrorSum w.claims.claims.claims.claims d w.claims.value w.value

/-- **The input claims of `postCyclesMStage`**: the carried claims `Rest`, a true
$\mathrm{Advice}(r_3)$, true column reads, true pushed weights, a certified pointer and the
coverage identity at $r_3$; `ChecksPre` beside `Rest`. -/
def CoveragePre (x : I) (d : O.Data) : Prop :=
  V.Keep Rest x d ∧ V.ReadsHold x d ∧ V.PushedHold x d ∧ V.Certified x d ∧ V.Covered x d

/-- **The cell $\mathrm{Advice}(r_3)$ is true.** -/
def AdviceHolds (x : I) (d : O.Data) : Prop := V.advice x = V.trueAdvice x d

/-- **The input claims of the M checks**: a true $\mathrm{Advice}(r_3)$, true column reads, true
pushed weights, a certified pointer and the coverage identity at $r_3$. -/
structure ChecksPre (x : I) (d : O.Data) : Prop where
  /-- The cell $\mathrm{Advice}(r_3)$ is true. -/
  advice : V.AdviceHolds x d
  /-- The column reads are true. -/
  reads : V.ReadsHold x d
  /-- The pushed weights are true. -/
  pushed : V.PushedHold x d
  /-- The pointer is certified. -/
  certified : V.Certified x d
  /-- The coverage identity holds at $r_3$. -/
  covered : V.Covered x d

/-- **The claims after the coverage check**: the coverage identity is replaced by a true
contribution. -/
def CountedPost (y : Counted I) (d : O.Data) : Prop :=
  V.AdviceHolds y.claims d ∧ V.ReadsHold y.claims d ∧ V.PushedHold y.claims d ∧
    V.Certified y.claims d ∧ y.value = V.trueCount y.claims d

/-- **The claims after $(c, \beta)$**: the discrepancy is the residual sum at every
$(\tau, \mu)$. -/
def CombinedPost (y : Combined I n) (d : O.Data) : Prop :=
  V.AdviceHolds y.claims.claims d ∧ V.ReadsHold y.claims.claims d ∧
    ∀ τ μ, V.gap y d = V.mirrorSum y.claims.claims d τ μ

/-- **The claims after $\tau$**: the discrepancy is the residual sum at every $\mu$. -/
def PointedPost (z : V.Pointed) (d : O.Data) : Prop :=
  V.AdviceHolds z.claims.claims.claims d ∧ V.ReadsHold z.claims.claims.claims d ∧
    ∀ μ, V.gap z.claims d = V.mirrorSum z.claims.claims.claims d z.value μ

/-- **The claims after $\mu$**: the record member's input claim is the sum it proves. -/
def MirroredPost (w : V.Mirrored) (d : O.Data) : Prop :=
  V.AdviceHolds w.claims.claims.claims.claims d ∧ V.ReadsHold w.claims.claims.claims.claims d ∧
    V.recordClaim w = V.recordTotal w d

/-- The claims after all draws of the M checks, read flat. -/
abbrev Output := MChecksOutput I n r V.logRecords V.mirrors

/-- **The input claim of the record member** on the flat output,
$\sum_j c_j W_j + \beta\,\mathrm{count}_M$ (`recordClaim`). -/
def recordInput (u : V.Output) : F128 :=
  ∑ j, u.combine j.castSucc * V.pushed u.claims j + u.combine (Fin.last n) * u.count

/-- **The sum the record member proves** on the flat output,
$\sum_j c_j \bar W_j + \beta\,\overline{\mathrm{count}} + \sum_i \mathrm{eq}(\tau, i)\,
\mathrm{res}_\mu(i)$ (`recordTotal`). -/
def recordSum (u : V.Output) (d : O.Data) : F128 :=
  ∑ j, u.combine j.castSucc * V.truePushed u.claims d j +
      u.combine (Fin.last n) * V.trueCount u.claims d +
    V.mirrorSum u.claims d u.point u.mirror

/-- **The output claims of the M checks**: a true $\mathrm{Advice}(r_3)$, the record claim that
`memory.bytecode` reduces, and the folded column claim
$\sum_k \gamma_k\,\mathrm{read}_k = \sum_k \gamma_k\,\overline{\mathrm{read}}_k$ that
`reduce.cycles` reduces. -/
structure ChecksPost (u : V.Output) (d : O.Data) : Prop where
  /-- The cell $\mathrm{Advice}(r_3)$ is true. -/
  advice : V.AdviceHolds u.claims d
  /-- The record member's input claim is the sum it proves. -/
  record : V.recordInput u = V.recordSum u d
  /-- The folded column claim is true. -/
  reads : ∑ k, u.readCoeffs k * V.reads u.claims k = ∑ k, u.readCoeffs k * V.trueReads u.claims d k

/-- The flat output of the M checks from the claims after $\mu$ and the read coefficients
$\gamma$. -/
def outputOf (w : V.Mirrored) (γ : Fin r → F128) : V.Output :=
  ⟨w.claims.claims.claims.claims, w.claims.claims.claims.value, w.claims.claims.value,
    w.claims.value, w.value, γ⟩

/-- The flat output of the M checks as the nested claims of `postCyclesMStage`. -/
def toFolded (u : V.Output) : V.Folded :=
  ⟨⟨⟨⟨⟨u.claims, u.count⟩, u.combine⟩, u.point⟩, u.mirror⟩, u.readCoeffs⟩

/-- **The output claims of `postCyclesMStage`**: the carried claims `Rest` and `ChecksPost`, on
the nested claims. -/
def FoldedPost (u : V.Folded) (d : O.Data) : Prop :=
  V.Keep Rest u.input d ∧ V.recordClaim u.mirrored = V.recordTotal u.mirrored d ∧
    ∑ k, u.readCoeffs k * V.reads u.input k = ∑ k, u.readCoeffs k * V.trueReads u.input d k

end RecordView

open RecordView

variable {O : OracleBundle} {I : Type} {n r : ℕ} (V : RecordView O I n r)
  (Rest : I → O.Data → Prop)

/-- **The coverage check.** The prover sends the M table's coverage contribution
$\mathrm{count}_M$, honestly the true count, and the verifier checks
$\mathrm{count}_M + \mathrm{Advice}(r_3) = 0$ and outputs it beside the input claims. It draws
nothing.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::read_coverage`
(lines 136-156) and `check_coverage` (lines 262-280) -/
def mCoverageCheckStage : Stage O I (Counted I) where
  spec := OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.done
  script :=
    protocol
      input x, oracles o
      prover sends v : F128 := V.trueCount x o
      verifier checks "advice coverage" : v + V.advice x = 0
      output ⟨x, v⟩, oracles o
  Pre := V.ChecksPre
  Post := V.CountedPost
  err _ := 0
  errBound := 0

/-- **The draw of the gather and coverage coefficients** $(c, \beta)$, one linear form.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:179-186` -/
def combineDrawStage : Stage O (Counted I) (Combined I n) :=
  drawStage (Fin (n + 1) → F128) V.CountedPost V.CombinedPost
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The draw of the certificate point** $\tau \in \mathbb{F}^m$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:188` -/
def pointDrawStage : Stage O (Combined I n) V.Pointed :=
  drawStage (Fin V.logRecords → F128) V.CombinedPost V.PointedPost
    ((V.logRecords : ℝ≥0∞) / Fintype.card F128)

/-- **The draw of the mirror coefficients** $\mu$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:189-190` -/
def mirrorDrawStage : Stage O V.Pointed V.Mirrored :=
  drawStage (Fin V.mirrors → F128) V.PointedPost V.MirroredPost
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The pointer certificate draws** of `PhaseSite::PointerCertificate`: $(c, \beta)$, then
$\tau$, then $\mu$. Its output claim is the input claim of the record member of
`memory.bytecode`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`
(lines 159-191) and `pointer_groups` (lines 54-67) -/
def pointerCertDrawStage : Stage O (Counted I) V.Mirrored :=
  ((combineDrawStage V).seq (pointDrawStage V) id).seq (mirrorDrawStage V) id

/-- The error of the read coefficients: $1/|F|$ with a column read, zero without. -/
def readPlanError (r : ℕ) : ℝ≥0∞ :=
  if r = 0 then 0 else (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The draw of the read coefficients** $\gamma_k$, which fold the column reads into one claim
for `reduce.cycles`; it outputs the claims flat (`RecordView.outputOf`).
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim` (lines 137-169) -/
def readPlanClaimStage : Stage O V.Mirrored V.Output :=
  drawMapStage (Fin r → F128) V.outputOf V.MirroredPost V.ChecksPost (readPlanError r)

/-- **The M checks after `router.cycles`** (`m.read_coverage`, `m.prepare`, `plan.column_claim`):
on the input claims `x`

1. the prover sends the M table's coverage contribution $\mathrm{count}_M$ and the verifier
   checks $\mathrm{count}_M + \mathrm{Advice}(r_3) = 0$ (`mCoverageCheckStage`);
2. the verifier draws the gather and coverage coefficients $(c, \beta)$, the certificate point
   $\tau \in \mathbb{F}^m$ and the mirror coefficients $\mu$ (`pointerCertDrawStage`);
3. the verifier draws one coefficient $\gamma_k$ per column read (`readPlanClaimStage`).

It outputs `x`, $\mathrm{count}_M$, $(c, \beta)$, $\tau$, $\mu$ and $\gamma$
(`MChecksOutput`). Its input claims are `RecordView.ChecksPre` and its output claims
`RecordView.ChecksPost`: the record claim
$\sum_j c_j W_j + \beta\,\mathrm{count}_M = \sum_j c_j \bar W_j + \beta\,
\overline{\mathrm{count}} + \sum_i \mathrm{eq}(\tau, i)\,\mathrm{res}_\mu(i)$ and the folded
column claim. Its error is $(m + 2 + [r > 0])/|F|$.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
(lines 768-776) -/
def mChecksStage : Stage O I V.Output :=
  ((mCoverageCheckStage V).seq (pointerCertDrawStage V) id).seq (readPlanClaimStage V) id

/-- **The transcript of the M checks**: the contribution `count`, the coefficients $(c, \beta)$
= `combine`, the point $\tau$, the mirror coefficients $\mu$ and the read coefficients $\gamma$,
in the order of the protocol. -/
def mChecksTranscript (count : F128) (combine : Fin (n + 1) → F128)
    (τ : Fin V.logRecords → F128) (μ : Fin V.mirrors → F128) (γ : Fin r → F128) :
    OracleTranscript (mChecksStage V).spec :=
  ((mCoverageCheckStage V).seq (pointerCertDrawStage V) id).seqTranscript (readPlanClaimStage V)
    ((mCoverageCheckStage V).seqTranscript (pointerCertDrawStage V) ⟨count, ⟨⟩⟩
      (((combineDrawStage V).seq (pointDrawStage V) id).seqTranscript (mirrorDrawStage V)
        ((combineDrawStage V).seqTranscript (pointDrawStage V) ⟨combine, ⟨⟩⟩ ⟨τ, ⟨⟩⟩)
        ⟨μ, ⟨⟩⟩))
    ⟨γ, ⟨⟩⟩

/-- **The M checks after `router.cycles`**, with the claims `Rest` of other components passed
on. The verifier runs `mChecksStage` on the input claims `x`: the prover sends
$\mathrm{count}_M$ and the verifier checks $\mathrm{count}_M + \mathrm{Advice}(r_3) = 0$; the
verifier draws $(c, \beta)$, $\tau$, $\mu$ and one $\gamma_k$ per column read. It outputs `x`
and the values in that order, nested (`RecordView.toFolded`; `Folded.input`, `Folded.mirrored`
and `Folded.readCoeffs` read them back), as `postCyclesMStage_eq_bind` states.

Input claims (`RecordView.CoveragePre`): `Rest x`, a true $\mathrm{Advice}(r_3)$, true column
reads, true pushed weights, a certified pointer and the coverage identity at $r_3$. Output claims
(`RecordView.FoldedPost`): `Rest` and a true $\mathrm{Advice}(r_3)$ on `x`, the record claim
equal to the sum the record member proves (`RecordView.recordTotal`), and the folded column claim
$\sum_k \gamma_k v_k = \sum_k \gamma_k \bar v_k$. Error: that of `mChecksStage`,
$(m + 2 + [r > 0])/|F|$ (`RecordView.postCyclesMStage_errBound`). The definition adds `Rest` to
the claims of `mChecksStage` (`Stage.besideKept`, which keeps its script) and nests its output
(`Stage.mapOut`). -/
def postCyclesMStage : Stage O I V.Folded :=
  ((mChecksStage V).besideKept id MChecksOutput.claims Rest).mapOut V.toFolded
    (V.CoveragePre Rest) (V.FoldedPost Rest)

/-- **The script of the M checks after `router.cycles`**: the M checks, then their output nested
in draw order. -/
theorem postCyclesMStage_eq_bind (x : I) :
    (postCyclesMStage V Rest).script x =
      ((mChecksStage V).script x).bind fun u => outputLine (V.toFolded u) :=
  rfl

/-- **The view on the output of `router.cycles`** for RV64IM: the pushed weights and the column
reads are the gather member's sent values, $\mathrm{Advice}(r_3)$ is the native cell `advice`,
and the true pushed weights and reads are the gather member's honest values at $r_3$. -/
def cyclesRecordView {NOut : Type} {Γ : Type} {t : ℕ} (T : CycleSources O Γ t n)
    (advice : NOut → F128) (logRecords mirrors : ℕ)
    (trueAdvice trueCount : NOut × T.gather.Out → O.Data → F128)
    (residual : NOut × T.gather.Out → O.Data → (Fin mirrors → F128) →
      Fin (2 ^ logRecords) → F128)
    (mirror_affine : ∀ z d i, ∃ (a : F128) (b : Fin mirrors → F128), ∀ μ,
      residual z d μ i = a + ∑ k, b k * μ k) :
    RecordView O (NOut × T.gather.Out) n T.readCount where
  logRecords := logRecords
  mirrors := mirrors
  pushed z := z.2.weights
  reads z := z.2.words
  advice z := advice z.1
  truePushed z d := T.gather.honestWeights z.2.state z.2.r₃ d
  trueReads z d := T.gather.honestWords z.2.state z.2.r₃ d
  trueAdvice := trueAdvice
  trueCount := trueCount
  residual := residual
  mirror_affine := mirror_affine

end M

end BinaryJoltQed.Piop.Stages
