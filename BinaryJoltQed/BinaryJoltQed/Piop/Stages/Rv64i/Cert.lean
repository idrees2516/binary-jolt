import BinaryJoltQed.Piop.Stages.Router.TailSeam
import BinaryJoltQed.Piop.Stages.TailCert
import BinaryJoltQed.Piop.Stages.ScopeBlock

/-!
# The plain RV64I PIOP as one block

This file writes the plain RV64I PIOP as the block `rv64i`, one `run` line per stage in transcript
order, from the empty input of `spartan.outer` to nothing pending, and certifies it as the stage
`rv64iStage` (`rv64i_cert`):

```
protocol
  input x₀
  run y ← fun _ => (spartanOuterStage admitted bitsOf).script x₀
  run s ← fun _ => (routerSlotsDeferredStage admitted bitsOf).script y
  run w ← fun _ => (routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput
  run r ← fun _ => (memoryReadStage admitted bitsOf).script
    (readInputOf (tailInputOf (view := view) mirror w))
  run z ← fun _ => (memoryValueStage admitted bitsOf).script (valueInputOfRead r.openings)
  run b ← fun _ => (memoryBytecodeStage admitted bitsOf).script
    (bytecodeInputOf (tailInputOf (view := view) mirror w) r z)
  run c ← fun _ => (cycleReductionStage view (plainRv64iShape mirror)).script
    (cycleInputOf (tailInputOf mirror w) r z b)
  run u, oracles o ← fun _ => (columnOpeningStage view (plainRv64iShape mirror) oracle).script c
  output u, oracles o
```

Here `plainRv64iShape mirror` is the cycle batch shape of plain RV64I: the mirror set `mirror`, no
added column claim and no family. The router lines run the deferred forms of `router.slots` and
`router.cycles`. Their verifiers are those of `routerSlotsStage` and `routerCyclesStage`
(`routerSlotsDeferredStage_script`, `routerCyclesDeferredStage_script`). "Deferred" names the claims
about the witness that each stage binds at its point and passes on for later stages to close. It
does not name anything the verifier does. On this shape `open.columns` is the direct opening
(`columnOpeningStage_plainRv64iShape`). The first three lines are the front chain (`frontChain`),
and the last five are the RV64I tail (`rv64iTail`) at the tail input `tailInputOf mirror w`.

## The data passed between lines

Each line names the earlier outputs it reads. `s.cyclesInput` builds the input of `router.cycles`,
`tailInputOf mirror w` collects the output of `router.cycles` for the tail, and `readInputOf`,
`valueInputOfRead`, `bytecodeInputOf` and `cycleInputOf` build the inputs of the tail stages. The
table lists, for each line, the values that its input builder takes from each earlier output.
Here `x` is the slot point, `p = x_{0:6}` the bit point, "fetched" the fetched claims of
`router.cycles` (the bytecode lanes of the fetched row) and "router" the claims of `router.cycles`
that only `reduce.cycles` closes (variant bits, position chunks, `shouldBranch`).

| line              | reads from earlier outputs                                         |
|-------------------|--------------------------------------------------------------------|
| `spartan.outer`   | nothing                                                            |
| `router.slots`    | `y`: ρ₁, r₁, az, bz, cz                                            |
| `router.cycles`   | `s`: r₁, x, the five folds f_ρ                                     |
| `memory.read`     | `w`: p, r₃, the read values rs1, rs2, rdPre, ramRead               |
| `memory.value`    | `r`: registersVal, ramVal, ramFinal, a_ram, p, r₄, γ_p             |
| `memory.bytecode` | `w`: x, r₃, fetched; `r`: a_ram, r₄, rs1Ra, rs2Ra, rdWa;           |
|                   | `z`: r₅, rdWa, store                                               |
| `reduce.cycles`   | `w`: x, r₃, router; `r`: a_ram, r₄, ramRa; `z`: r₅, ramRa, inc;    |
|                   | `b`: a_bc, z_bc, the five folds h_e                                |
| `open.columns`    | `c`: r₆, the column values C, the family endpoint (absent here)    |

## The verifier's checks

The verifier's checks are those of the eight stages in this order (`eval_rv64i_stages`), and
`eval_rv64i` (`Rv64i/Checks.lean`) writes each of them as a formula, in the order the verifier
runs them and with the Rust line of each. Each stage first makes the round checks of its decoded
rounds, which pass on every transcript, then:

* `spartan.outer`: the verifier draws `τ ∈ F^{6+t}` and `β`, runs `6 + t` rounds of degree three
  to the point `(ρ₁, r₁)` and the value `v'`, receives `az`, `bz`, `cz`, and checks
  `v' = β · eq(τ, (ρ₁, r₁)) · (az · bz + cz)` (`eval_spartanOuter`). This reduces the lane
  relation to the claims that `az`, `bz`, `cz` are `A`, `B′`, `C″` at `(ρ₁, r₁)`.
* `router.slots`: the verifier draws `c = (c_A, c_B)` and `β`, runs 17 rounds of degree two to
  the slot point `x`, receives the five folds `f_ρ`, and checks `v' = β ∑_ρ W_ρ(x) · f_ρ`
  (`eval_routerSlots`). It leaves the claims `f_ρ = Fold_ρ(x)`.
* `router.cycles`: the verifier draws `β_ρ`, runs `t` rounds of degree five to the cycle point
  `r₃`, receives the 18 factor values `v`, and checks
  `v' = eq(r₁, r₃) · ∑_ρ β_ρ Source_ρ Select_ρ` (`eval_routerCycles`). Its output `w` holds `x`,
  `r₃` and `v`; `tailInputOf mirror w` is the input of the tail.
* `memory.read`: the verifier draws `τ ∈ F^a`, `γ = (γ₀, γ₁, γ₂)`, `γ_p` and
  `β = (β_R, β_M, β_O)`, runs `a + t` rounds of degree three to `(a_ram, r₄)`, receives `rs1Ra`,
  `rs2Ra`, `rdWa`, `registersVal`, `ramRa`, `ramVal` and `ramFinal`, and checks
  `v' = β_R s_R e (γ₀ rs1Ra + γ₁ rs2Ra + γ₂ rdWa) registersVal + β_M e ramRa ramVal
  + β_O s_O eq(τ, a_ram) IoMask(a_ram) (ramFinal + ValIo(a_ram, p))` (`eval_memoryRead`). Here
  `p = x_{0:6}` is the bit point, `e = eq(r₃, r₄)`, and `s_R = ∏_{j < a−5} (1 − (a_ram)_j)` and
  `s_O = ∏_{i < t} (1 − (r₄)_i)` are the idle factors of the register and output members.
* `memory.value`: the verifier draws `(γ_v, γ_f)` and `β = (β_reg, β_ram)`, runs `t` rounds of
  degree four to `r₅`, receives `rdWa`, `store`, `inc` and `ramRa` at `r₅`, and checks
  `v' = β_reg (ℓ · rdWa · inc + ℓ · rdWa · store · inc) + β_ram (γ_v ℓ · ramRa · store · inc
  + γ_f · ramRa · store · inc + γ_v w_p eq(r₄, r₅) · store · inc)` (`eval_memoryValue`), with
  `ℓ = lt(r₅, r₄)` and the protection weight `w_p = γ_p C̃(a_ram)`.
* `memory.bytecode`: the verifier checks that the final row of the public program is the halt
  that the statement's panic bit claims (`haltCheck`), draws the term coefficients `γ_t` and `β`,
  runs `b` rounds of degree two to `a_bc`, receives `z_bc`, and checks
  `v' = β (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc))` (`eval_memoryBytecode`). Here `f` is the
  final row of the public program (the row of the final PC), `γ_κ` is the coefficient of the
  membership term, and `col_y` is the multilinear extension of the variant lane `y` of the packed
  rows of the program.
* `reduce.cycles`: the verifier draws the member coefficients `θ` and `β`, runs `t` rounds of
  degree `D` to `r₆`, receives the column values `C`, one per trace column `y`, and checks
  `v' = ∑_m β_m term_m(r₆, C)` (`eval_cycleReduction`). The members are the bytecode read and the
  RAM address, each a cycle weight at `r₆` times the product `∏_c Chunk_c(u_c, C)` of its chunk
  reads at their digit points `u_c`; the bits reduction, linear in `C`; and the chunk mirror,
  `eq(r₃, r₆) ∑_k μ_k Chunk_{c_k}(u_{c_k}, C) Flip_{c_k}(u_{c_k}, C)` over the mirror set. This
  shape has no family member, so the verifier always makes the check.
* `open.columns`: the verifier checks that no family endpoint is present (on this shape there is
  none). It then draws the sheet challenges `π_0, …, π_{s-1}` (`s = log P_T`) and halves the
  columns `C` after each, down to the 256 columns `c` of one packed row at the row point
  `u = r₆ ‖ rev π`; draws the column point `ρ_col = (ρ_0, …, ρ_7)`; and checks, against the
  oracle of the packed trace rows, that the
  partials `c_i + ρ_7 (c_i + c_{128+i})` are those of the packed trace rows at `u`
  (`eval_columnOpeningStage`, `eval_directOpening`).

## The claims and the error

The input claims (`Rv64iPre`) are five claims about the committed bit table `bitsOf d` and one
claim about the public program and the statement:

* `OuterResidualVanishes`: `A[i, j] B′[i, j] + C″[i, j] = 0` at every lane row `i` and cycle `j`,
  the lane relation of every cycle. With the per-cycle relation (`lem:piop-lane`) it is the part
  of condition (R) of `lem:piop-replay` that every row holds at every cycle;
* `EntryPc`: the PC of cycle 0 is the entry PC of the statement (condition (E));
* `OutputsAgree`: the final RAM agrees with the public outputs at every word of the output mask
  (condition (O));
* `ProtectedStoresKeep`: no store changes a protected word;
* `ChunksOneHot`: every chunk of the table is one-hot at every cycle (the other part of (R));
* `FinalRowHalts`: the final PC, which the proof header gives before the stages begin, indexes a
  valid row of the public program, and that row is the halt that the statement's panic bit claims
  (`SUCCESS` or `EBREAK`, low immediate word zero, equal source register indices; `rowOf` lowers
  both halts with zero source registers). It also states that the PC range fits
  (`PublicRows.PcRangeFits`), which admission gives (`Admitted.pcRange`). It does not depend on
  the committed data.

`spartan.outer` tests `OuterResidualVanishes`. `router.slots` binds `EntryPc`, `OutputsAgree`,
`ProtectedStoresKeep` and the one-hot claim of the position chunks at its slot point `x`
(`Router/Slots/Deferred.lean`). `router.cycles` binds the protected-write claim
`P(x_{0:6}, r₃) = 0`, the position mirror claim `PosMirrorAtCycle` and the one-hot claim of the
tested address chunks at its cycle point `r₃` (`Router/Cycles/Deferred.lean`). A chunk of one bit is
one-hot on every bit table, so the one-hot claims of the position chunks and of the tested address
chunks together are `ChunksOneHot` (`chunksOneHot_iff_pos_and_address`). Admission checks only that
the final row exists, not that it is valid or a halt. The halt check of `memory.bytecode` tests
`FinalRowHalts`, so the claim enters at the seam into the tail
(`routerCyclesDeferred_post_iff_tailPre`). The membership term of the bytecode batch, which Rust
also runs, tests the weaker claim that the final row is valid (`FinalRowValid`, which follows from
`FinalRowHalts` by `finalRowValid_of_finalRowHalts`). The output claim is `True`: `open.columns`
closes every claim against the oracle of the packed trace rows.

The error is the sum of the eight stage errors (`rv64iStage_errBound`),

```
((4t + 25) + 36 + (5t + 1) + (4a + 3t + 1) + (4t + 2) + (2b + 2) + (2 + t D) + (s + 1)) / |F|
  = (4a + 2b + (16 + D) t + s + 70) / |F|
```

for `a = log K_ram`, `b = log K_bc`, `t = log T`, `s = log P_T`, the number of sheet bits of the
trace, and the cycle degree
`D = max(3, 1 + m_bc, 1 + m_ram)` (`cycleDegree`), for `m_bc` bytecode chunks and `m_ram` RAM
chunks. The halt check draws nothing and adds no error: a false `FinalRowHalts` fails it on every
run (`haltCheckStage_cert`). On this shape the family does not defer, so `open.columns` takes the
direct path: `1 / |F|` at each of the `s` sheet challenges and at `ρ_col`. Rust allows at most
two trace sheets (`s ≤ 1`: `MAX_LOG_SHEETS` at `crates/binary-jolt-arith/src/layout.rs:31`,
checked at `layout.rs:575`). On plain RV64I Rust builds the layout with
`Layout::new_with_configuration` (`crates/binary-jolt-verifier/src/statement.rs:604-628`), whose
chunk counts fit in one sheet (`chunk_counts`, `layout.rs:94-133`), so there `s = 0` and the `s`
term is 0. The theorem keeps `s` general.

## Relation to the Rust verifier

These caveats bound what the certificate says about Rust's verifier.

* **Two public checks of `memory.bytecode` are left out.** Rust's checks `check_aperture` and
  `check_final_pc`, which it makes before the draw of `γ`, are left out (`Memory/Bytecode.lean`).
  They read no prover message and no challenge, so the soundness bound holds for Rust.
  `check_final_pc` rejects only runs whose final row does not exist, which `FinalRowHalts` excludes.
  `check_aperture` tests a condition on the geometry of the public program (aligned base, at most
  `2^b` rows, no wrap), which completeness for Rust also needs; admission gives its PC range part
  (`Admitted.pcRange`). The model runs Rust's halt check `check_public_halt` where Rust runs it,
  right before the draw of `γ`. It tests the row at the final PC of the proof header
  (`crates/binary-jolt-verifier/src/statement.rs:982-984`, `final_pc`), which is fixed before the
  stages begin, so it reads no message and no challenge of the stages. The model assumes
  `FinalRowHalts`, the condition under which it passes (`haltCheck_iff`;
  `crates/binary-jolt-verifier/src/public/bytecode/halt.rs:21-26`). So soundness and completeness
  both carry over for the halt check.
* **The commitment opening stays outside the model.** `open.columns` runs every draw that Rust
  makes up to the trace claim (the sheet challenges `π` and `ρ_col`,
  `crates/binary-jolt-verifier/src/verifier/openings.rs:156-169`) and checks the claim against
  an ideal oracle of the packed trace rows (`BitsClaimOracle`). The soundness of the WHIR opening
  that replaces the oracle (`openings.rs:263-270`) is not in `rv64iStage_errBound`. On plain
  RV64I no family is present, so Rust expects a row point of `log_rows = log T + log P_T`
  coordinates (`crates/binary-jolt-verifier/src/verifier/commitments.rs:28-32`), the length of
  the fold's row point. The oracle answers the partials of the packed trace rows, while WHIR
  authenticates the packed committed rows. Without growth sheets (`log P_T = log P_C`)
  `BitsClaimOracle.ofCommitted` builds the oracle of the packed trace rows from an oracle of the
  packed committed rows (`CommittedBitsOracle`, `foldedTrueColumns_eq_committed`). That link is
  a separate definition: `rv64i_cert` takes the oracle of the packed trace rows as given and
  does not use it.
* **The oracle of the committed table is not queried.** `rv64i_cert` quantifies over a
  `TraceOracle`, which pairs the oracle of the committed table (`ColumnOracle`) with the oracle
  of the packed trace rows (`BitsClaimOracle`), because the tail is stated for every shape. On
  the plain shape the family does not defer, so `open.columns` queries only `oracle.bits`; the
  theorem still takes a column oracle as an argument, but this shape never queries it.
* **Grinding and the wire format sit below the model.** Rust reads and checks a proof-of-work
  nonce before `τ` and with each round message of a sum-check
  (`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_window`), and
  `phases.finish()` (`crates/binary-jolt-verifier/src/verifier/openings.rs:144`;
  `crates/binary-jolt-verifier/src/grinding/vector/stream.rs::StreamPhases::finish`, lines 24-26,
  through `crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseCursor::finish`, lines
  142-148) rejects a proof unless every planned grinding phase has run.
  `channel.stream.finish()` (`openings.rs:327`) rejects trailing proof bytes. These checks harden
  the Fiat-Shamir transform and the proof encoding; the PIOP has no counterpart, and leaving them
  out does not weaken its soundness (`Spartan/Outer.lean` states the omission of the nonces).
* **The configuration is plain RV64I.** The model is the `Configuration::RV64I` instance
  (`crates/binary-jolt-arith/src/configuration.rs:28`), with these consequences in Rust:
  * `ap()` is false (`crates/binary-jolt-arith/src/configuration/port.rs:43-46`), so
    `router.cycles` sends no exit cell;
  * `adv()` is false (`port.rs:49-51`), so there is no advice cell, and the advice-residual check
    of `read_cycles` (`crates/binary-jolt-verifier/src/verifier/lanes.rs:779-781`, through
    `crates/binary-jolt-verifier/src/stages/router/cycles/ports/coverage.rs:20-34`)
    is the constant check `0 = 0`;
  * there is no keccak, port or product family: `keccak_link_geometry`
    (`crates/binary-jolt-verifier/src/statement/keccak.rs:111-129`) returns an empty list, and the
    product and integer checks of
    `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (line 28) pass trivially;
  * the program is public
    (`crates/binary-jolt-verifier/src/preprocessing.rs::VerifierPreprocessing::public`, line 54), so
    the memory image and the static bytecode opening of a committed program do not run;
  * the role is a single segment (`crates/binary-jolt-verifier/src/continuation.rs::Role`,
    `Single`; `has_output` at lines 60-62 is false), so no continuation check runs.
* **The commitment holds bits.** The hypothesis `TableAgrees` of `rv64i_cert` also forces every
  sheet-0 cell of every committed data to be 0 or 1, as Rust's bit commitment does
  (`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme`).

## Main definitions

* `rv64i`: the block of the eight stages, one `run` line each.
* `rv64iProtocolSpec`: the messages and challenges of the block.
* `Rv64iPre`: the six input claims.
* `rv64iStage`: the block as a stage, from `Rv64iPre` to nothing pending.
* `rv64iTranscript`: the transcript of the block, from the transcripts of the stages.
* `rustMirrorSet`: the mirror set that Rust tests, the chunks wider than one bit.

## Main statements

* `rv64i_eq_script`, `rv64i_eq_bind`: the block is the script of `rv64iStage` and its eight
  `run` lines, by `rfl`.
* `columnOpeningStage_plainRv64iShape`: on this shape `open.columns` is the direct opening.
* `eval_rv64i_stages`: the verifier's checks, those of the eight stages in transcript order;
  `eval_rv64i` (`Rv64i/Checks.lean`) writes them out as formulas.
* `rv64iStage_pre`, `rv64iStage_post`, `rv64iStage_errBound`: the claims and the error.
* `completeAt_rv64i`, `soundAt_rv64i`: completeness and soundness of the block, one line at a
  time.
* `rv64i_cert`: the stage is certified when the trace view and the bit table read the same
  committed data (`TableAgrees`).
* `rv64i_cert_rust`: `rv64i_cert` at the mirror set of Rust (`rustMirrorSet`).

## Implementation notes

Every line names its input in full, so the script of each line ignores the statement that the
notation passes it (the output of the line before). The input of each line can then be read off
the line itself, and the tail lines read outputs further back. `tailInputOf` does not determine
the trace view from its arguments: the hint `(view := view)` fixes it on the `memory.read` and
`memory.bytecode` lines, whose stages do not mention the view, and `cycleReductionStage view`
fixes it on the `reduce.cycles` line.

The block ends with the line `output u, oracles o` after `open.columns`. The RV64I tail
`rv64iTail` ends the same way, so the last five lines with the output line are `rv64iTail` at
`tailInputOf mirror w` by definition. The soundness and completeness proofs reuse those of the
tail (`soundAt_rv64iTail`, `completeAt_rv64iTail`) for these lines. A block that ended on the
`open.columns` line would have different messages and challenges from the tail's, and the reuse
would need an equivalence of transcripts. The price is the one that ArkLib's notation describes
for a `run` line that is not the last line of its block: the decision of `open.columns`, which
queries the oracle of the packed trace rows, becomes a `Choreo.verifierRun` step, and the output
oracle map replays its queries whenever a query reaches an output oracle. This changes how many
reads a query to the block's output oracles makes, not the verifier's checks or decision, which
are all that the certificate and `eval_rv64i` describe.

The stage is the block itself, not `(frontChain …).seq (rv64iTailStage …)`: the messages and
challenges of that sequence are `(outer ++ slots) ++ cycles` and then the tail, while the block's
are `outer ++ (slots ++ (cycles ++ tail))`. The append of two protocol specifications is
associative only up to an equivalence of transcripts, not by definition, when the round counts
depend on the admitted widths, so the two scripts have different types. The input claims, the
error and the error bound are defined from the eight stages, one term per line. The proofs run
the block line by line with the steps of `Scope.lean` (`Stage.Cert.bindScope`,
`Stage.Cert.bindComplete`) and `ScopeBlock.lean`. Each frame is a conjunction of at most three
named claims, so no bundle of untouched claims is needed.

## References

* `sections/04_piop.tex` of the paper: the stages of §4 and the decoding lemma
  (`lem:piop-replay`), whose conditions (R), (E) and (O) are `ChunksOneHot` with
  `OuterResidualVanishes` (through `lem:piop-lane`), `EntryPc` and `OutputsAgree`.
* `crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) and
  `verify_stages` (lines 123-146): `spartan.outer` and `router.slots` in
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (lines 186, 251),
  then `router.cycles` and the memory stages, then `reduce.cycles` and the openings in
  `crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages` (lines 90-181:
  `reduce.cycles` at lines 103-118; on plain RV64I no family defers, so the sheet fold and the
  draw of the column point at lines 140-154 follow).
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
  (lines 325-349): the public halt check, which `draw_host_challenges` (lines 354-363) runs right
  before the draw of `γ`.
* `crates/binary-jolt-verifier/src/verifier/sheet_fold.rs::SheetFold::fold` (lines 38-53): the
  sheet fold of the direct opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (admitted : Admitted) {O : OracleBundle} (view : TableView admitted O)
  (mirror : MirrorSet admitted.widths) (bitsOf : O.Data → BitTable admitted)
  (oracle : TraceOracle view)

/-- **The messages and challenges of the plain RV64I PIOP**: those of the eight stages, in
transcript order, and the empty output line. -/
abbrev rv64iProtocolSpec : OracleProtocolSpec :=
  (spartanOuterStage admitted bitsOf).spec.append fun _ =>
  (routerSlotsDeferredStage admitted bitsOf).spec.append fun _ =>
  (routerCyclesDeferredStage admitted bitsOf).spec.append fun _ =>
  (memoryReadStage admitted bitsOf).spec.append fun _ =>
  (memoryValueStage admitted bitsOf).spec.append fun _ =>
  (memoryBytecodeStage admitted bitsOf).spec.append fun _ =>
  (cycleReductionStage view (plainRv64iShape mirror)).spec.append fun _ =>
  (columnOpeningStage view (plainRv64iShape mirror) oracle).specThenOutput

/-- **The plain RV64I PIOP as a block**: the eight stages in transcript order, each on the input
built from the earlier outputs (module docstring, "The data passed between lines"). -/
def rv64i : Choreo.OracleScript SpartanOuterInput O Unit O
    (rv64iProtocolSpec admitted view mirror bitsOf oracle) Unit Unit :=
  protocol
    input x₀
    run y ← fun _ => (spartanOuterStage admitted bitsOf).script x₀
    run s ← fun _ => (routerSlotsDeferredStage admitted bitsOf).script y
    run w ← fun _ => (routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput
    run r ← fun _ => (memoryReadStage admitted bitsOf).script
      (readInputOf (tailInputOf (view := view) mirror w))
    run z ← fun _ => (memoryValueStage admitted bitsOf).script (valueInputOfRead r.openings)
    run b ← fun _ => (memoryBytecodeStage admitted bitsOf).script
      (bytecodeInputOf (tailInputOf (view := view) mirror w) r z)
    run c ← fun _ => (cycleReductionStage view (plainRv64iShape mirror)).script
      (cycleInputOf (tailInputOf mirror w) r z b)
    run u, oracles o ← fun _ => (columnOpeningStage view (plainRv64iShape mirror) oracle).script c
    output u, oracles o

/-- **On the plain RV64I shape `open.columns` is the direct opening**: the shape has no family,
so the family does not defer, and the stage checks that no endpoint is present, folds the sheets
with `π`, draws `ρ_col` and checks the trace claim against the oracle of the packed trace rows
`oracle.bits` (`directOpeningStage`). The oracle of the committed table `oracle.columns` is not
queried. -/
theorem columnOpeningStage_plainRv64iShape :
    columnOpeningStage view (plainRv64iShape mirror) oracle =
      directOpeningStage view (plainRv64iShape mirror) oracle.bits :=
  rfl

/-- **The input claims of the plain RV64I PIOP**: five claims about the committed bit table
`bitsOf d` (the lane residual vanishes at every row and cycle, the PC of cycle 0 is the entry PC,
the final RAM agrees with the public outputs, no store changes a protected word, every chunk is
one-hot) and one about the public program and the statement (its final row is the halt that the
panic bit claims). -/
def Rv64iPre (bitsOf : O.Data → BitTable admitted) (d : O.Data) : Prop :=
  OuterResidualVanishes (bitsOf d) ∧
    EntryPc admitted.widths (fieldTable (bitsOf d)) admitted.pub ∧
    Protocol.OutputsAgree admitted.widths (fieldTable (bitsOf d)) admitted.pub ∧
    ProtectedStoresKeep admitted.widths (fieldTable (bitsOf d)) admitted.pub
      admitted.protectedWords ∧
    ChunksOneHot admitted.widths (fieldTable (bitsOf d)) ∧
    FinalRowHalts admitted.widths admitted.pub admitted.statement.panic

/-- **The input claims are those of the front chain and the claimed halt**: `Rv64iPre` holds
exactly when the input claims of `spartan.outer`, `router.slots` and `router.cycles` hold
(`frontChain_pre`) and the final row of the public program is the claimed halt. -/
theorem rv64iPre_iff_frontChain_pre (x : SpartanOuterInput) (d : O.Data) :
    Rv64iPre admitted bitsOf d ↔ (frontChain admitted bitsOf).Pre x d ∧
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic :=
  ((and_congr_left' (frontChain_pre admitted bitsOf x d)).trans
    ⟨fun ⟨⟨s, e, o, p, c⟩, f⟩ => ⟨s, e, o, p, c, f⟩,
      fun ⟨s, e, o, p, c, f⟩ => ⟨⟨s, e, o, p, c⟩, f⟩⟩).symm

/-- **The plain RV64I PIOP**, the block `rv64i` as a stage. Its input claims are `Rv64iPre`, and
its output claim is `True`: `open.columns` closes every claim. Each challenge is charged by the
stage that draws it, one `errThen` per `run` line, and the error bound is the sum of the eight
stage bounds (`rv64iStage_errBound`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 88-102) -/
def rv64iStage : Stage O SpartanOuterInput Unit where
  spec := rv64iProtocolSpec admitted view mirror bitsOf oracle
  script := rv64i admitted view mirror bitsOf oracle
  Pre _ d := Rv64iPre admitted bitsOf d
  Post _ _ := True
  err := (spartanOuterStage admitted bitsOf).errThen <|
    (routerSlotsDeferredStage admitted bitsOf).errThen <|
    (routerCyclesDeferredStage admitted bitsOf).errThen <|
    (memoryReadStage admitted bitsOf).errThen <|
    (memoryValueStage admitted bitsOf).errThen <|
    (memoryBytecodeStage admitted bitsOf).errThen <|
    (cycleReductionStage view (plainRv64iShape mirror)).errThen
    (columnOpeningStage view (plainRv64iShape mirror) oracle).errThenOutput
  errBound := (spartanOuterStage admitted bitsOf).errBound +
    (routerSlotsDeferredStage admitted bitsOf).errBound +
    (routerCyclesDeferredStage admitted bitsOf).errBound +
    (memoryReadStage admitted bitsOf).errBound + (memoryValueStage admitted bitsOf).errBound +
    (memoryBytecodeStage admitted bitsOf).errBound +
    (cycleReductionStage view (plainRv64iShape mirror)).errBound +
    (columnOpeningStage view (plainRv64iShape mirror) oracle).errBound

/-- **The block is the script of `rv64iStage`**, by definition. -/
theorem rv64i_eq_script :
    rv64i admitted view mirror bitsOf oracle =
      (rv64iStage admitted view mirror bitsOf oracle).script :=
  rfl

/-- **The block is eight `run` lines and the output line**, by definition: each stage's script
followed by the rest of the block at its output. -/
theorem rv64i_eq_bind (x₀ : SpartanOuterInput) :
    rv64i admitted view mirror bitsOf oracle x₀ =
      ((spartanOuterStage admitted bitsOf).script x₀).bind fun y =>
      ((routerSlotsDeferredStage admitted bitsOf).script y).bind fun s =>
      ((routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput).bind fun w =>
      ((memoryReadStage admitted bitsOf).script
        (readInputOf (tailInputOf (view := view) mirror w))).bind fun r =>
      ((memoryValueStage admitted bitsOf).script (valueInputOfRead r.openings)).bind fun z =>
      ((memoryBytecodeStage admitted bitsOf).script
        (bytecodeInputOf (tailInputOf (view := view) mirror w) r z)).bind fun b =>
      ((cycleReductionStage view (plainRv64iShape mirror)).script
        (cycleInputOf (tailInputOf mirror w) r z b)).bind fun c =>
      ((columnOpeningStage view (plainRv64iShape mirror) oracle).script c).bind fun u =>
      outputLine u :=
  rfl

/-- **The transcript of the plain RV64I PIOP**: the transcripts of the eight stages, in order
and the empty transcript of the output line. -/
def rv64iTranscript (trOuter : OracleTranscript (spartanOuterStage admitted bitsOf).spec)
    (trSlots : OracleTranscript (routerSlotsDeferredStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (routerCyclesDeferredStage admitted bitsOf).spec)
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trValue : OracleTranscript (memoryValueStage admitted bitsOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeStage admitted bitsOf).spec)
    (trReduce : OracleTranscript (cycleReductionStage view (plainRv64iShape mirror)).spec)
    (trOpen : OracleTranscript (columnOpeningStage view (plainRv64iShape mirror) oracle).spec) :
    OracleTranscript (rv64iProtocolSpec admitted view mirror bitsOf oracle) :=
  Generic.Transcript.append _ (fun _ => _) trOuter <|
  Generic.Transcript.append _ (fun _ => _) trSlots <|
  Generic.Transcript.append _ (fun _ => _) trCycles <|
  Generic.Transcript.append _ (fun _ => _) trRead <|
  Generic.Transcript.append _ (fun _ => _) trValue <|
  Generic.Transcript.append _ (fun _ => _) trBytecode <|
  Generic.Transcript.append _ (fun _ => _) trReduce <|
  Generic.Transcript.append _ (fun _ => _) trOpen ⟨⟩

/-- **The verifier's checks as the stages' check lists**, one `run` line at a time in transcript
order, each stage on the input built from the earlier outputs: the round checks and the terminal
check of `spartan.outer` (`v' = β · eq(τ, (ρ₁, r₁)) · (az · bz + cz)`), of `router.slots`
(`v' = β ∑_ρ W_ρ(x) · f_ρ`) and of `router.cycles` (`v' = eq(r₁, r₃) · ∑_ρ β_ρ Source_ρ Select_ρ`);
then, at the tail input `tailInputOf mirror w`, those of `memory.read`, `memory.value`,
`memory.bytecode` (after its halt check), `reduce.cycles`, and the endpoint and trace-opening
checks of `open.columns`. The PIOP outputs nothing and keeps the committed data. Each stage's
list is written out by that stage's `eval_` lemma; `eval_rv64i` applies them all. -/
theorem eval_rv64i_stages (x : SpartanOuterInput) (d : O.Data)
    (trOuter : OracleTranscript (spartanOuterStage admitted bitsOf).spec)
    (trSlots : OracleTranscript (routerSlotsDeferredStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (routerCyclesDeferredStage admitted bitsOf).spec)
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trValue : OracleTranscript (memoryValueStage admitted bitsOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeStage admitted bitsOf).spec)
    (trReduce : OracleTranscript (cycleReductionStage view (plainRv64iShape mirror)).spec)
    (trOpen : OracleTranscript (columnOpeningStage view (plainRv64iShape mirror) oracle).spec) :
    (rv64i admitted view mirror bitsOf oracle x).eval d
        (rv64iTranscript admitted view mirror bitsOf oracle trOuter trSlots trCycles trRead trValue
          trBytecode trReduce trOpen) =
      let outer := ((spartanOuterStage admitted bitsOf).script x).eval d trOuter
      let slots := ((routerSlotsDeferredStage admitted bitsOf).script outer.2.1).eval d trSlots
      let router := ((routerCyclesDeferredStage admitted bitsOf).script
        slots.2.1.cyclesInput).eval d trCycles
      let w := tailInputOf (view := view) mirror router.2.1
      let read := ((memoryReadStage admitted bitsOf).script (readInputOf w)).eval d trRead
      let value := ((memoryValueStage admitted bitsOf).script
        (valueInputOfRead read.2.1.openings)).eval d trValue
      let bytecode := ((memoryBytecodeStage admitted bitsOf).script
        (bytecodeInputOf w read.2.1 value.2.1)).eval d trBytecode
      let reduce := ((cycleReductionStage view (plainRv64iShape mirror)).script
        (cycleInputOf w read.2.1 value.2.1 bytecode.2.1)).eval d trReduce
      let opening := ((columnOpeningStage view (plainRv64iShape mirror) oracle).script
        reduce.2.1).eval d trOpen
      (outer.1 ++ (slots.1 ++ (router.1 ++ (read.1 ++ (value.1 ++ (bytecode.1 ++
        (reduce.1 ++ opening.1)))))), (), d) := by
  rw [rv64i_eq_bind, rv64iTranscript, Stage.Cert.eval_bind (spartanOuterStage_cert admitted bitsOf),
    Stage.Cert.eval_bind (routerSlotsDeferredStage_cert admitted bitsOf),
    Stage.Cert.eval_bind (routerCyclesDeferredStage_cert admitted bitsOf),
    Stage.Cert.eval_bind (memoryReadStage_cert admitted bitsOf),
    Stage.Cert.eval_bind (memoryValueStage_cert admitted bitsOf),
    Stage.Cert.eval_bind (memoryBytecodeStage_cert admitted bitsOf),
    Stage.Cert.eval_bind (cycleReductionStage_cert view (plainRv64iShape mirror)),
    Stage.Cert.eval_bind_output (columnOpeningStage_cert view (plainRv64iShape mirror) oracle)]

/-- **The input claims of `rv64iStage` are `Rv64iPre`**, by definition. -/
theorem rv64iStage_pre (x : SpartanOuterInput) (d : O.Data) :
    (rv64iStage admitted view mirror bitsOf oracle).Pre x d ↔ Rv64iPre admitted bitsOf d :=
  Iff.rfl

/-- **The output claim of `rv64iStage` is `True`**: `open.columns` leaves no claim. -/
theorem rv64iStage_post (u : Unit) (d : O.Data) :
    (rv64iStage admitted view mirror bitsOf oracle).Post u d ↔ True :=
  Iff.rfl

/-- **The error of the plain RV64I PIOP** is `(4a + 2b + (16 + D) t + s + 70) / |F|`, with
`a = log K_ram`, `b = log K_bc`, `t = log T`, `s = log P_T` and the cycle degree `D`: the sum of
`(4t + 25) / |F|` for `spartan.outer`, `36 / |F|` for `router.slots`, `(5t + 1) / |F|` for
`router.cycles`, and the errors of the tail (`rv64iTailStage_errBound`), where `open.columns`
takes the direct path because the plain shape has no family and charges `(s + 1) / |F|` for the
sheet fold and the column point. It excludes the soundness error of the WHIR opening that
replaces the oracle of the packed trace rows. -/
theorem rv64iStage_errBound :
    (rv64iStage admitted view mirror bitsOf oracle).errBound =
      (4 * admitted.logKRam + 2 * admitted.logKBytecode +
        (16 + cycleDegree admitted) * admitted.logT + view.logTraceSheets + 70 : ℝ≥0∞) /
        Fintype.card F128 := by
  rw [show (rv64iStage admitted view mirror bitsOf oracle).errBound =
      (spartanOuterStage admitted bitsOf).errBound +
        (routerSlotsDeferredStage admitted bitsOf).errBound +
        (routerCyclesDeferredStage admitted bitsOf).errBound +
        (rv64iTailStage admitted view (plainRv64iShape mirror) bitsOf oracle).errBound by
      simp only [rv64iStage, rv64iTailStage, add_assoc],
    spartanOuterStage_errBound, routerSlotsDeferredStage_errBound,
    routerCyclesDeferredStage_errBound, rv64iTailStage_errBound,
    show familyDeferred view (plainRv64iShape mirror) = false from rfl]
  simp only [Bool.false_eq_true, ite_false, ENNReal.div_add_div_same]
  congr 1
  ring

/-- **The plain RV64I PIOP is complete**: from its input claims, every honest run accepts and
keeps the committed data. `spartan.outer` runs on its residual claim; `router.slots` on the
output claims of `spartan.outer` and the four claims it binds at `x`; `router.cycles` on the output
claims of `router.slots` and the one-hot claim of the tested address chunks
(`routerCyclesDeferredStage_pre_iff_slots_post`). The output claims of `router.cycles` with
`FinalRowHalts` are the claims before the tail (`routerCyclesDeferred_post_iff_tailPre`), and the
last five lines are the RV64I tail at `tailInputOf mirror w` (`completeAt_rv64iTail`). -/
theorem completeAt_rv64i (agrees : TableAgrees view bitsOf) {x : SpartanOuterInput} {d : O.Data}
    (pre : (rv64iStage admitted view mirror bitsOf oracle).Pre x d) :
    CompleteAt (rv64i admitted view mirror bitsOf oracle x) d
      fun u e => e = d ∧ (rv64iStage admitted view mirror bitsOf oracle).Post u d := by
  obtain ⟨⟨⟨outer, slots⟩, address⟩, halts⟩ :=
    (rv64iPre_iff_frontChain_pre admitted bitsOf x d).mp pre
  rw [rv64i_eq_bind]
  refine (spartanOuterStage_cert admitted bitsOf).bindComplete outer fun y post₁ => ?_
  refine (routerSlotsDeferredStage_cert admitted bitsOf).bindComplete ⟨post₁, slots⟩
    fun s post₂ => ?_
  refine (routerCyclesDeferredStage_cert admitted bitsOf).bindComplete
    ((routerCyclesDeferredStage_pre_iff_slots_post s d).mpr ⟨post₂, address⟩) fun w post₃ => ?_
  exact completeAt_rv64iTail bitsOf view (plainRv64iShape mirror) oracle agrees
    ((routerCyclesDeferred_post_iff_tailPre bitsOf agrees mirror w d).mp ⟨post₃, halts⟩)

/-- **The plain RV64I PIOP is sound**: from false input claims, a run accepts only through a bad
challenge of one of the eight stages. Each of the first three lines carries the claims that later
lines read as its frame: `spartan.outer` carries the four claims of `router.slots` at `x`
(`DeferredSlotInvariants`), the one-hot claim of the tested address chunks and `FinalRowHalts`;
`router.slots` carries the last two; `router.cycles` carries `FinalRowHalts`. After
`router.cycles`, its output claims with `FinalRowHalts` are the claims before the tail
(`routerCyclesDeferred_post_iff_tailPre`), and the last five lines are the RV64I tail at
`tailInputOf mirror w` (`soundAt_rv64iTail`). -/
theorem soundAt_rv64i (agrees : TableAgrees view bitsOf) (x : SpartanOuterInput) (d : O.Data) :
    SoundAt (rv64i admitted view mirror bitsOf oracle x) d
      ((rv64iStage admitted view mirror bitsOf oracle).Pre x d) (fun _ _ => True)
      (rv64iStage admitted view mirror bitsOf oracle).err := by
  rw [rv64i_eq_bind]
  refine (spartanOuterStage_cert admitted bitsOf).bindScope
    (frame := DeferredSlotInvariants admitted (bitsOf d) ∧ AddressChunksOneHot admitted (bitsOf d) ∧
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    (fun ⟨outer, slots, address, halts⟩ =>
      (rv64iPre_iff_frontChain_pre admitted bitsOf x d).mpr ⟨⟨⟨outer, slots⟩, address⟩, halts⟩)
    fun y => ?_
  refine (routerSlotsDeferredStage_cert admitted bitsOf).bindScope
    (frame := AddressChunksOneHot admitted (bitsOf d) ∧
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    (fun ⟨⟨post, slots⟩, rest⟩ => ⟨post, slots, rest⟩) fun s => ?_
  refine (routerCyclesDeferredStage_cert admitted bitsOf).bindScope
    (frame := FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    (fun ⟨pre, halts⟩ => ⟨(routerCyclesDeferredStage_pre_iff_slots_post s d).mp pre |>.1,
      (routerCyclesDeferredStage_pre_iff_slots_post s d).mp pre |>.2, halts⟩) fun w => ?_
  exact (soundAt_rv64iTail bitsOf view (plainRv64iShape mirror) oracle agrees
    (tailInputOf mirror w) d).weaken
    (routerCyclesDeferred_post_iff_tailPre bitsOf agrees mirror w d).mpr fun _ _ h => h

/-- **The plain RV64I PIOP is certified**, with the error `rv64iStage_errBound`, when the trace
view and the bit table read the same committed data (`TableAgrees`). The cells of the view are
arbitrary field elements and the bit table reads each bit as 0 or 1 (`fieldTable`), so
`TableAgrees` also forces every sheet-0 cell of every committed data to be 0 or 1: soundness
covers the provers whose committed sheet 0 is Boolean, which Rust's bit commitment enforces
(`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme`). The theorem holds for
every mirror set; `rv64i_cert_rust` states it at the one Rust tests. The proof runs the block one
line at a time: soundness by `soundAt_rv64i`, completeness by `completeAt_rv64i`. -/
theorem rv64i_cert (agrees : TableAgrees view bitsOf) :
    (rv64iStage admitted view mirror bitsOf oracle).Cert := by
  have tail := rv64iTail_cert bitsOf view (plainRv64iShape mirror) oracle agrees
  refine Stage.Cert.of_inputs (fun x d tr => ?_)
    (fun _ _ pre => completeAt_rv64i admitted view mirror bitsOf oracle agrees pre)
    (soundAt_rv64i admitted view mirror bitsOf oracle agrees) fun path => ?_
  · exact (spartanOuterStage_cert admitted bitsOf).keeps_bind
      (fun _ => (routerSlotsDeferredStage_cert admitted bitsOf).keeps_bind
        fun _ => (routerCyclesDeferredStage_cert admitted bitsOf).keeps_bind
          fun w => tail.keeps (tailInputOf mirror w) d) tr
  · exact ((spartanOuterStage_cert admitted bitsOf).sum_errThen_le
      ((routerSlotsDeferredStage_cert admitted bitsOf).sum_errThen_le
        ((routerCyclesDeferredStage_cert admitted bitsOf).sum_errThen_le tail.bound)) path).trans_eq
      (by simp only [rv64iStage, rv64iTailStage, add_assoc])

/-- **The mirror set that Rust tests**: the chunks whose digit width is not one bit. Rust's chunk
widths lie in `1..=6`, so these are the chunks wider than one bit. The chunk-mirror member keeps a
chunk exactly when `needs_mirror` holds, which is `bits != 1` for the affine digit zero.
`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks` (lines 699-706),
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` (lines 34-36),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
(lines 67-89) -/
def rustMirrorSet (widths : Layout.ChunkWidths) : MirrorSet widths where
  chunks := Finset.univ.filter fun c => digitWidth widths c ≠ 1
  digitWidth_eq_one_of_not_mem c hc := by simpa using hc

/-- **The plain RV64I PIOP is certified at the mirror set Rust tests** (`rustMirrorSet`):
`rv64i_cert` at that set, so the script of `reduce.cycles` tests exactly the chunks that Rust's
chunk-mirror member tests. It fixes only the mirror set: the trace view `view` stays a generic
`TableView`, so the statement covers every sheet count that a view allows. At a view with one
sheet (`logTraceSheets = logCommittedSheets = 0`), `reduce.cycles` sends the `256` column values
of sheet 0 and the `s` term of the error is zero; Rust's plain RV64I layout has `s = 0` (module
docstring).
Its input claims include `FinalRowHalts`, the condition under which
Rust's halt check passes, so its completeness covers the honest runs that Rust's halt check
accepts. Its verifier makes every draw that Rust's makes before the opening of the trace
commitment, the sheet challenges and `ρ_col` included, so the only draws outside the model are
those of the WHIR opening and of Rust's grinding. The module docstring lists the other
differences from Rust: the soundness of the WHIR opening, grinding and the wire format, and the
two public checks of `memory.bytecode` that the model leaves out. -/
theorem rv64i_cert_rust (agrees : TableAgrees view bitsOf) :
    (rv64iStage admitted view (rustMirrorSet admitted.widths) bitsOf oracle).Cert :=
  rv64i_cert admitted view (rustMirrorSet admitted.widths) bitsOf oracle agrees

end BinaryJoltQed.Piop.Stages
