import BinaryJoltQed.Piop.Binary.Defs.Pointer
import BinaryJoltQed.Piop.Binary.Defs.Product
import BinaryJoltQed.Piop.Hosted.Defs.Protocol
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Tables

/-!
# The binary record reduction as Rust runs it

Two earlier stages leave the claims on the records of one binary product.

* The cycle join leaves a pushed weight $P_s$ per gather source, at the word-bit point
  $r_{\mathrm{bit}}$ and the cycle point $r_3$. It also leaves the advice count $C$ at $r_3$.
* For Xgf128 only, the register value evaluation of `memory.value` leaves the high increment
  $I$. Its point is $r_{\mathrm{bit}}$ and that stage's own cycle point $r_5$.

The verifier cannot compute these values, since the record pointers are committed. The record
reduction checks them against the committed digits.

1. In one draw (`PhaseSite::BinaryRecords`) the verifier draws one coefficient $\mu_s$ per
   source, the count coefficient $\beta$ and, with a write term, the write coefficient
   $\omega$; then the record point $\tau$ of $m$ coordinates; then the mirror coefficients.
2. The record member of `memory.bytecode` proves, over the $m$ record variables,
   $$\sum_i \Bigl(\bigl(\Omega_\mu(i) + \beta \ell_i\bigr) \prod_u D_u(i)
     + \mathrm{eq}(\tau, i)\, \mathrm{res}(i)
     + \omega \prod_u D'_u(i)\, W(i)\Bigr)
     = \sum_s \mu_s P_s + \beta C + \omega I.$$
   Here $\Omega_\mu(i) = \sum_s \mu_s \sum_b \mathrm{eq}(r_{\mathrm{bit}}, b) W_s(i, b)$ mixes the
   gather weights, $\ell_i$ is the live indicator, $D_u$ and $D'_u$ are the direct digit reads
   at $r_3$ and $r_5$, $\mathrm{res}$ is the certificate residual, and
   $W(i) = \sum_b \mathrm{eq}(r_{\mathrm{bit}}, b)\, w_{i,b}$ reads the committed word.
3. At the member's final point the prover sends one value per read. These are the packed claims
   that the later opening checks.

The member is the same as the M table's record member (`Integer.Bridge.recordMember`), with the
optional write term added. Rust shares `PointerFactor::one_slot`, `MirrorCertificate::new`,
`MirrorCertificate::terms`, `evaluate_products` and `prefix_mass` between the two.

## Main definitions

* `RecordReduction`: the public data and committed tables of one reduction.
* `RecordReduction.drawCount`, `mixAt`, `countCoefficient`, `writeCoefficient`, `recordPoint`,
  `mirrorDraws`: the draw and its parts.
* `RecordInput`, `RecordReduction.inputClaim`: the reduced claims and the member's input claim.
* `RecordReduction.readCount`, `RecordReduction.readTable`: the reads in wire order.
* `RecordReduction.summand`, `recordShape`, `RecordReduction.member`: the record member.
* `RecordReduction.reduce`: the draw as a protocol.
* `RecordReduction.inputLanguage`, `RecordReduction.claimLanguage`,
  `RecordReduction.traceLanguage`,
  `RecordReduction.outputLanguage`, `RecordReduction.rbrError`: its languages and error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor FreeM Verifier.Transcript Piop.Hosted
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (tableExtension boundedPolynomial degreeOf_boundedPolynomial_le liveMass
  liveMask wordBits)
open VirtualOperands (SourceId Weight)

variable {O : OracleBundle}

/-- **One binary record reduction**: its dimensions, its committed tables and its public weights.

How to read the fields:
* `pointer` holds the committed digits; `word data i b` is bit $b$ of record $i$'s committed
  word (Zbc's complementary word, Xgf128's high increment).
* `sources` lists the gather sources in wire order, and `weight s` is the gather weight of
  source $s$ on records and word bits. The gather fixes both before the reduction.
* `writes` adds the Xgf128 write term. Zbc has none.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction` -/
structure RecordReduction (O : OracleBundle) where
  /-- The trace exponent $\log T$. -/
  logT : ℕ
  /-- The record dimension $m$. -/
  logRecords : ℕ
  /-- The number of live records. -/
  live : ℕ
  /-- The live records fit in the table. -/
  live_le : live ≤ 2 ^ logRecords
  /-- The committed digits of the record pointers. -/
  pointer : DigitPointer O logT
  /-- The committed word of each record, by record and bit. -/
  word : O.Data → Weight F128
  /-- The gather sources, in wire order. -/
  sources : List SourceId
  /-- The gather weight of each source. -/
  weight : SourceId → Weight F128
  /-- Whether the reduction has the Xgf128 write term. -/
  writes : Bool

/-- **The claims that the record reduction reduces**: the pushed weight of each source in wire
order, the advice count, and the high increment. Without a write term the high increment is not
read. -/
structure RecordInput (sourceCount : ℕ) where
  /-- The pushed weights $P_s$ at $(r_{\mathrm{bit}}, r_3)$, in wire order. -/
  pushed : Fin sourceCount → F128
  /-- The advice count $C$ at $r_3$. -/
  count : F128
  /-- The high increment $I$ at $(r_{\mathrm{bit}}, r_5)$. -/
  highIncrement : F128

namespace RecordReduction

variable (R : RecordReduction O)

/-- The number of digits of the pointer. -/
abbrev digitCount : ℕ := R.pointer.layout.digitCount

/-- The number of mirrored digits. -/
abbrev mirrorCount : ℕ := R.pointer.layout.mirrored.length

/-- The number of write coefficients: one with the write term, zero without. -/
def writeCount : ℕ := if R.writes then 1 else 0

/-- **The length of the record draw**: $k$ source coefficients, $\beta$, the write coefficient
if any, the $m$ coordinates of $\tau$ and the mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def drawCount : ℕ :=
  R.sources.length + (1 + (R.writeCount + (R.logRecords + R.pointer.layout.mirrorDrawCount)))

variable {R}

/-- The source coefficient $\mu_j$ of the source at position $j$. -/
def mixAt (draws : Fin R.drawCount → F128) (source : Fin R.sources.length) : F128 :=
  draws (Fin.castAdd _ source)

/-- The count coefficient $\beta$. -/
def countCoefficient (draws : Fin R.drawCount → F128) : F128 :=
  draws (Fin.natAdd R.sources.length (Fin.castAdd _ 0))

/-- The write coefficient $\omega$: the drawn one with the write term, and zero without. -/
def writeCoefficient (draws : Fin R.drawCount → F128) : F128 :=
  ∑ index : Fin R.writeCount,
    draws (Fin.natAdd R.sources.length (Fin.natAdd 1 (Fin.castAdd _ index)))

/-- The record point $\tau$. -/
def recordPoint (draws : Fin R.drawCount → F128) : Fin R.logRecords → F128 :=
  fun coordinate => draws (Fin.natAdd R.sources.length (Fin.natAdd 1
    (Fin.natAdd R.writeCount (Fin.castAdd _ coordinate))))

/-- The mirror coefficients, in the order of `MirrorCoefficients::split`. -/
def mirrorDraws (draws : Fin R.drawCount → F128) : Fin R.pointer.layout.mirrorDrawCount → F128 :=
  fun index => draws (Fin.natAdd R.sources.length (Fin.natAdd 1
    (Fin.natAdd R.writeCount (Fin.natAdd R.logRecords index))))

variable (R)

/-- **A weight read at the word-bit point**: $\sum_b \mathrm{eq}(r_{\mathrm{bit}}, b) W(i, b)$
over the 64 word bits.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::Omega::evaluate` -/
def bitWeight (weight : Weight F128) (bitPoint : Fin wordBits → F128) (record : ℕ) : F128 :=
  ∑ bit : Fin (2 ^ wordBits), cubeWeight bitPoint bit.val * weight record bit

/-- **The mixed record weight** $\Omega_\mu(i)$: the gather weights at the word-bit point, mixed
by the source coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
(`Omega::add_scaled`) -/
def mixedWeight (draws : Fin R.drawCount → F128) (bitPoint : Fin wordBits → F128)
    (record : ℕ) : F128 :=
  ∑ source : Fin R.sources.length,
    mixAt draws source * bitWeight (R.weight R.sources[source]) bitPoint record

/-- The live indicator $\ell_i$ of a record. -/
def liveIndicator (record : ℕ) : F128 :=
  if record < R.live then 1 else 0

/-- **The input claim of the record member**: $\sum_s \mu_s P_s + \beta C + \omega I$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def inputClaim (draws : Fin R.drawCount → F128) (input : RecordInput R.sources.length) : F128 :=
  ∑ source, mixAt draws source * input.pushed source + countCoefficient draws * input.count +
    writeCoefficient draws * input.highIncrement

/-! ## The reads -/

/-- **The number of reads**: the direct digits at $r_3$, the mirrored digits, the padding read,
then with the write term the direct digits at $r_5$ and the word read.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
def readCount : ℕ :=
  R.digitCount + R.mirrorCount + 1 + if R.writes then R.digitCount + 1 else 0

/-- **The read at wire position `position`**, as a table on the records. Only positions below
`readCount` are reads. In wire order they are the direct digits at $r_3$, the mirrored digits
and the padding read. With the write term, the direct digits at $r_5$ and the word read follow.

How to read the arguments: `cyclePoint` is $r_3$ and `writePoint` is $r_5$. The padding read
uses the mirror draws. Positions from `readCount` on are not specified. Without the write term,
the summand still names the write positions, but the write coefficient is then zero.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
def readTable (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin R.logT → F128) (draws : Fin R.drawCount → F128)
    (position record : ℕ) : F128 :=
  if hDirect : position < R.digitCount then
    R.pointer.directRead data cyclePoint ⟨position, hDirect⟩ record
  else if hMirror : position - R.digitCount < R.mirrorCount then
    R.pointer.mirroredRead data cyclePoint
      (R.pointer.layout.mirrored.get ⟨position - R.digitCount, hMirror⟩) record
  else if position = R.digitCount + R.mirrorCount then
    R.pointer.paddingRead data (R.pointer.layout.paddingOf (mirrorDraws draws)) record
  else if hWrite : position - (R.digitCount + R.mirrorCount + 1) < R.digitCount then
    R.pointer.directRead data writePoint
      ⟨position - (R.digitCount + R.mirrorCount + 1), hWrite⟩ record
  else bitWeight (R.word data) bitPoint record

/-- A reported value at a wire position, and zero past the end. -/
def valueAt {n : ℕ} (values : Fin n → F128) (position : ℕ) : F128 :=
  if h : position < n then values ⟨position, h⟩ else 0

/-! ## The record member -/

/-- A record function as a polynomial: its multilinear extension on the $2^m$ record slots. -/
def extension (f : ℕ → F128) : MvPolynomial (Fin R.logRecords) F128 :=
  tableExtension fun record : Fin (2 ^ R.logRecords) => f record

/-- **The summand of the record member**, in the order of the Rust terms: the certificate times
$\mathrm{eq}(\tau, X)$, the weighted pointer factor, and the write term.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new` -/
def summand (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (data : O.Data) : MvPolynomial (Fin R.logRecords) F128 :=
  let read := fun position => R.extension (R.readTable data bitPoint cyclePoint writePoint draws
    position)
  let mirror := R.pointer.layout.mirrorOf (mirrorDraws draws)
  R.extension (cubeWeight (recordPoint draws)) *
      (∑ position : Fin R.mirrorCount,
          MvPolynomial.C (mirror (R.pointer.layout.mirrored.get position)) *
            (MvPolynomial.C (Protocol.mirrorTarget (R.pointer.layout.chunkPoint cyclePoint
                (R.pointer.layout.mirrored.get position))) +
              read (R.pointer.layout.mirrored.get position) *
                read (R.digitCount + position)) +
        (1 + liveMask R.logRecords R.live) * read (R.digitCount + R.mirrorCount)) +
    (R.extension (R.mixedWeight draws bitPoint) +
        MvPolynomial.C (countCoefficient draws) * liveMask R.logRecords R.live) *
      ∏ digit : Fin R.digitCount, read digit +
    MvPolynomial.C (writeCoefficient draws) *
      ((∏ digit : Fin R.digitCount, read (R.digitCount + R.mirrorCount + 1 + digit)) *
        read (R.digitCount + R.mirrorCount + 1 + R.digitCount))

/-- **The degree of the record member** in every round: $\max(d + 1, 3)$ for $d$ digits.
`crates/binary-jolt-verifier/src/bitz/bridge/records.rs::RecordRelation::masked_degree` -/
def degree : ℕ := max (R.digitCount + 1) 3

/-- **The shape of the record member**: $m$ rounds of degree $\max(d + 1, 3)$, one output per
read, and no deferral.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new` -/
def shape : MemberShape where
  windowLength := R.logRecords
  degrees := fun _ => R.degree
  degrees_pos := fun _ => lt_of_lt_of_le (by decide : 0 < 3) (le_max_right _ _)
  outputCount := R.readCount
  defers := false

/-- **The terminal value of the record member**, as Rust computes it from the reported reads:
the public values $\mathrm{eq}(\rho, \tau)$, $\ell(\rho)$ and $\Omega_\mu(\rho) + \beta \ell(\rho)$,
then the product terms in certificate order.
`binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordCheck::expected_final_claim`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::terms` -/
def terminal (bitPoint : Fin wordBits → F128) (cyclePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.readCount → F128) : F128 :=
  let equality := Integer.Records.pointEq point (recordPoint draws)
  let live := liveMass point R.live
  let weight := multilinearAt point (fun record => R.mixedWeight draws bitPoint record) +
    live * countCoefficient draws
  let read := valueAt values
  let mirror := R.pointer.layout.mirrorOf (mirrorDraws draws)
  (∑ position : Fin R.mirrorCount,
      mirror (R.pointer.layout.mirrored.get position) * equality *
        read (R.pointer.layout.mirrored.get position) * read (R.digitCount + position)) +
    (∑ position : Fin R.mirrorCount, mirror (R.pointer.layout.mirrored.get position) *
      Protocol.mirrorTarget (R.pointer.layout.chunkPoint cyclePoint
        (R.pointer.layout.mirrored.get position))) * equality +
    equality * read (R.digitCount + R.mirrorCount) +
    equality * read (R.digitCount + R.mirrorCount) * live +
    weight * ∏ digit : Fin R.digitCount, read digit +
    writeCoefficient draws *
      ((∏ digit : Fin R.digitCount, read (R.digitCount + R.mirrorCount + 1 + digit)) *
        read (R.digitCount + R.mirrorCount + 1 + R.digitCount))

/-- **The record member of `memory.bytecode`**: $m$ rounds over `summand`, one output per read,
and the Rust terminal. Its input claim is not absorbed into the transcript.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordCheck`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`prepare_ports_stream`) -/
def member (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) : HostedMember O R.shape where
  summand data := boundedPolynomial R.degree
    (R.summand bitPoint cyclePoint writePoint draws data)
  degreeOf_summand_le data round :=
    degreeOf_boundedPolynomial_le _ (R.summand bitPoint cyclePoint writePoint draws data) round
  outputs data point read :=
    multilinearAt point fun record =>
      R.readTable data bitPoint cyclePoint writePoint draws read record
  expectedFinalClaim host := R.terminal bitPoint cyclePoint draws host.windowPoint host.ownOutputs

/-! ## The draw as a protocol -/

/-- The messages and challenges of the record draw: one challenge vector, no message. -/
abbrev protocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin R.drawCount → F128) OracleProtocolSpec.done

/-- **The record draw.** The verifier draws the record vector in one phase. The output keeps
the input and the draw; the record member's input claim is `inputClaim`.

The prover sends nothing here: the count is bound to the transcript in the cycle stage, and the
reads follow the member's rounds.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::residual` -/
def reduce :
    Choreo.OracleScript (RecordInput R.sources.length) O
      (RecordInput R.sources.length × (Fin R.drawCount → F128)) O R.protocolSpec :=
  protocol
    input input, oracles data
    verifier sends challenge draws : Fin R.drawCount → F128
    output (input, draws), oracles data

/-- **The true inputs of the record reduction**, at the points $r_{\mathrm{bit}}$, $r_3$ and
$r_5$, through the committed digits.

* Each pushed weight is $\sum_i \Omega_s(i) \prod_u D_u(i)$, at $(r_{\mathrm{bit}}, r_3)$.
* The count is $\sum_{i < \mathit{live}} \prod_u D_u(i)$, at $r_3$.
* With a write term, the high increment is $\sum_i \prod_u D'_u(i) W(i)$, at
  $(r_{\mathrm{bit}}, r_5)$.
* The certificate holds at $r_3$.

It holds only what the reduction checks. `traceLanguage` states the same facts through the
committed cycles, and `Proofs/Records.lean` derives this language from it. -/
def inputLanguage (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128) :
    Set (RecordInput R.sources.length × O.Data) :=
  {input |
    (∀ source, input.1.pushed source = ∑ record : Fin (2 ^ R.logRecords),
      bitWeight (R.weight R.sources[source]) bitPoint record *
        R.pointer.digitProduct input.2 cyclePoint record) ∧
    input.1.count = ∑ record : Fin (2 ^ R.logRecords),
      R.liveIndicator record * R.pointer.digitProduct input.2 cyclePoint record ∧
    (R.writes = true → input.1.highIncrement = ∑ record : Fin (2 ^ R.logRecords),
      R.pointer.digitProduct input.2 writePoint record *
        bitWeight (R.word input.2) bitPoint record) ∧
    R.pointer.Certified input.2 cyclePoint R.logRecords R.live}

/-- **The reduced claims without the certificate**: the first three facts of `inputLanguage`.
The cycle join's rounds supply the certificate (`BinaryHost.CycleJoin.checked_certified`). The
host supplies these three. -/
def claimLanguage (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128) :
    Set (RecordInput R.sources.length × O.Data) :=
  {input |
    (∀ source, input.1.pushed source = ∑ record : Fin (2 ^ R.logRecords),
      bitWeight (R.weight R.sources[source]) bitPoint record *
        R.pointer.digitProduct input.2 cyclePoint record) ∧
    input.1.count = ∑ record : Fin (2 ^ R.logRecords),
      R.liveIndicator record * R.pointer.digitProduct input.2 cyclePoint record ∧
    (R.writes = true → input.1.highIncrement = ∑ record : Fin (2 ^ R.logRecords),
      R.pointer.digitProduct input.2 writePoint record *
        bitWeight (R.word input.2) bitPoint record)}

/-- **The reduced claims through the committed cycles**: the digits name the cycles $p_i$
(`cycle i`) inside the trace, with cycle zero on every dead record. Each reduced claim is the
honest output of its producer for those cycles.

* The cycle join gives $P_s = \sum_i \Omega_s(i)\, \mathrm{eq}(r_3, p_i)$ at
  $(r_{\mathrm{bit}}, r_3)$.
* The cycle join gives $C = \sum_{i < \mathit{live}} \mathrm{eq}(r_3, p_i)$ at $r_3$.
* With a write term, the register value evaluation of `memory.value` gives
  $I = \sum_i \mathrm{eq}(r_5, p_i) W(i)$ at $(r_{\mathrm{bit}}, r_5)$.

This is what a caller needs: the records the reduction speaks about are the committed ones, at
cycles inside the trace.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`RegisteredProduct::prepare`),
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` (`inc_hi`) -/
def traceLanguage (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (cycle : O.Data → ℕ → ℕ) : Set (RecordInput R.sources.length × O.Data) :=
  {input |
    R.pointer.Encodes input.2 R.logRecords (cycle input.2) ∧
    (∀ record, R.live ≤ record → cycle input.2 record = 0) ∧
    (∀ source, input.1.pushed source = ∑ record : Fin (2 ^ R.logRecords),
      bitWeight (R.weight R.sources[source]) bitPoint record *
        cubeWeight cyclePoint (cycle input.2 record)) ∧
    input.1.count = ∑ record ∈ Finset.range R.live, cubeWeight cyclePoint (cycle input.2 record) ∧
    (R.writes = true → input.1.highIncrement = ∑ record : Fin (2 ^ R.logRecords),
      cubeWeight writePoint (cycle input.2 record) * bitWeight (R.word input.2) bitPoint record)}

/-- **The true output of the record draw**: the member's input claim is the sum of its summand
over the record cube. The record member then reduces it to the reads at its final point. -/
def outputLanguage (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128) :
    Set ((RecordInput R.sources.length × (Fin R.drawCount → F128)) × O.Data) :=
  {output |
    R.inputClaim output.1.2 output.1.1 =
      cubeSum (R.summand bitPoint cyclePoint writePoint output.1.2 output.2)}

/-- **The error of the record draw**: $(m + 1)/q$. A false input leaves a nonzero polynomial in
the draw of total degree at most $m + 1$: the equality weight in $\tau$ has degree $m$, and it
multiplies a residual linear in the mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def rbrError : ChallengeNode oracleRoles R.protocolSpec → ℝ≥0∞ :=
  fun _ => ((R.logRecords + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)

/-- **The packed claims of the record reduction**: at the member's final point $\rho$, each
reported read is the read table's extension at $\rho$. The opening checks these claims against
the commitment.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::claims` -/
def ReadsHold (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin R.logT → F128) (draws : Fin R.drawCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.readCount → F128) : Prop :=
  values = (R.member bitPoint cyclePoint writePoint draws).outputs data point

end RecordReduction

end BinaryJoltQed.Piop.Binary
