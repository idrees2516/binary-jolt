import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order

/-!
# The stages of the two binary products, in Rust's order

Xgf128 adds the GF product (`GF2MUL`). Zbc adds the carry-less product (`CLMUL`, `CLMULH`,
`CLMULR`). Both run the same verifier code, parameterized by the family. This file lists every
verifier stage where a product draws, checks or contributes a member, in the order Rust runs
them. Inside each stage the GF product runs before the carry-less product
(`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`). Below, $m$ is the
product's record exponent, the bit width of its capacity minus one.

## The stages, in order

1. **`spartan.outer`** (host stage).
   Draw, one phase `PhaseSite::F2`: the lane point, then one point $\tau$ of $m$ coordinates per
   occupied product (`stages/spartan/lane/verify.rs::draw_outer`;
   `crates/binary-jolt-verifier/src/verifier/outer.rs::Outer::draw`). Check: the product member's
   final claim in the outer Sum-check. It reports four values $a, b, v, h$ at the endpoint $\rho$
   (`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductHost::terminal`).
2. **Product registration**, after M's registration.
   Draw, one phase `PhaseSite::BinaryGather` per product: the membership point $\sigma$ of $m$
   coordinates, then five gather coefficients $\lambda$
   (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`;
   called at `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:210-227`, `read_body`).
   Check: the gathers come in the family's source order, five for Zbc and nine for Xgf128
   (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:97`).
3. **`router.slots`** (host stage). The product gathers join the slot batch after M's
   (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:206-230`, `read_body`).
4. **`router.cycles`** (host stage). The prover sends, per product, one weight per gather and the
   reads of its read plan. The GF product also sends three reflected values
   (`crates/binary-jolt-verifier/src/verifier/lanes.rs::Cycles::outputs`).
   The join ends at the cycle point $r_3$ and the word-bit point $r_{\mathrm{bit}}$.
5. **Product reads**, a cycle stage after `router.cycles`, in `read_cycles` before the memory
   stream. Per product: the prover sends the count $C$. The verifier appends it and adds it to
   the advice residual
   (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::residual`;
   `crates/binary-jolt-verifier/src/verifier/lanes.rs:752-762`, `RouterSession::read_cycles`).
   It then builds the column claim of the reads at $r_{\mathrm{bit}}$ (`:763`).
6. **Advice coverage** (host stage), the next cycle stage, still in `read_cycles`. The residual
   with the products' counts enters the advice coverage equation at $r_3$
   (`crates/binary-jolt-verifier/src/verifier/lanes.rs:767-783`, `RouterSession::read_cycles`).
7. **`memory.read`** (host stage). The memory stream runs here as one call: the read batch, the
   image, the advice reduction, then `memory.value`
   (`crates/binary-jolt-verifier/src/verifier.rs:145`). An occupied GF family turns on the
   register pair: the batch reads the high halves of the three register reads
   (`crates/binary-jolt-verifier/src/hosting.rs::Hosting::with_pair_reads`;
   `crates/binary-jolt-verifier/src/proof/router_cycle.rs::LinkPresence::of_families`).
   Xgf128 only.
8. **`memory.value`**, the last batch of the memory stream that stage 7 starts. With the pair
   on, the value batch adds the reflected write and opens the high increment $I$ at
   $(r_{\mathrm{bit}}, r_5)$
   (`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Prepared::claims`, `:391`;
   $r_5$ at `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Output::r_5`,
   `:42`). Xgf128 only.
9. **Product preparation**, before `memory.bytecode`, after Keccak's record phase.
   Draw, one phase `PhaseSite::BinaryRecords` per product: one coefficient per gather, then
   $\beta$, then for GF the write coefficient $\omega$; a point of $m$ coordinates; the mirror
   coefficients of the pointer certificate
   (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:141`,
   `RegisteredProduct::prepare`; called at
   `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:149`).
   No check. The record member's input is $\beta C + \sum_s \mu_s P_s$, plus $\omega I$ for GF
   (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:151`).
10. **`memory.bytecode`** (host stage). The batch runs one record member per product
    (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:193`). At its end
    the member's output claims become tensor claims, with the packed claim of $h$
    (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:227-230`;
    `crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::ProductClaims::finish`).
11. **`reduce.cycles`** (host stage). It reduces the products' tensor claims with every other
    family claim (`crates/binary-jolt-verifier/src/verifier/openings.rs:119`).
12. **Trace opening** (host stage). It opens the committed columns at the reduced point
    (`crates/binary-jolt-verifier/src/verifier/openings.rs:263`, `S::verify_trace_stream` in
    `open`).

The product's own draws are those of stages 1, 2 and 9. Every other stage is a host stage that
carries the product's members or claims.

## The certificates of each stage

A certificate `Checked s data state post err` says: if `state` is false, the step accepts with
`post` true only after a bad draw, at error `err` per challenge. The names below are in the
namespace `Binary`, files under `Piop/Binary/Proofs/`. Both products use the same certificates;
`writes` is true for Xgf128 only. $q$ is the field size.

| Stage | Certificate | Start state | End state | Error |
|---|---|---|---|---|
| 1, draw of $\tau$ | `checked_drawStep` (`Component.lean`), used in `checked_segment_of` | the relation | zero-check claim at $\tau$, membership, encoded digits | $m/q$ (`prob_zeroCheckBad_le`) |
| 1, outer batch | none; premise `BinaryHost.OuterSound` (`HostSteps.lean`) | zero-check claim | `outerOk` and the packed claim | the host's |
| 2 | `checked_gatherPhase` (`Component.lean`) | the outer claims | the join's input: prior plus gather residual is zero | $m/q$, then $1/q$ (`prob_membershipBad_le`, `prob_gatherBad_le`) |
| 3 and 4 | `checked_join_of` (`Component.lean`) with `CycleJoin.checked_outputs_checkingMemory` (`PortChecks.lean`); premises `BinaryHost.CycleJoin`, `CycleJoin.PreSound`, `Router.Cycles.LinkPhaseSound` | the join's input | the record input language at $(r_{\mathrm{bit}}, r_3, r_5)$, the join's outputs, the increment claims and the claims handed on after the join | `CycleStage.joinErrors` |
| 3 and 4, pointer certificate at $r_3$ | `BinaryHost.CycleJoin.checked_certified` (`CycleResidual.lean`) | decoded digits | certified at $r_3$ | the join's own, nothing added |
| 5 | none (`Spine.CarrylessParts.productReads` is a field, not a script); a cycle stage of its own between `router.cycles` and `memory.read`, not part of `CycleJoin.after` (`crates/binary-jolt-verifier/src/verifier/lanes.rs:750-766`, `RouterSession::read_cycles`); the count $C$ is checked by the record draw | | | |
| 6 | none (the spine's coverage block); a cycle stage of its own between `router.cycles` and `memory.read`, not part of `CycleJoin.after` (`crates/binary-jolt-verifier/src/verifier/lanes.rs:767-783`, `RouterSession::read_cycles`) | | | |
| 7 | premise `CycleJoin.PortExit.ReadChecksMemory` (`PortChecks.lean`), over `CycleJoin.after`, the memory stream at `memory.read`; `PortExit.checked_read` adds the join, which keeps the data (`Router.Cycles.configuredProtocol_keeps`); `PortInventory.memoryHolds_checked_through_value` (`PortExit/ValueStage.lean`) is the closest certificate, not composed with the segment | the memory claim | the claims handed on after the join | `CycleJoin.after`'s |
| 8 | inside `CycleJoin.after` and the premise of stage 7; `PortInventory.memoryHolds_checked_through_value` (`PortExit/ValueStage.lean`) composes the pair value batch with stage 7's pair read batch, without the image, advice and continuation steps between them and without the memory stream's genesis term | the pair read output | the value stage's claims | the value batch's |
| 9 | `checked_recordPhase` (`Component.lean`) | the record input language and the join's facts | the bytecode batch's final claims | $(m + 1)/q$ |
| 9, Xgf128 write term | `checked_recordPhase_highCertified` (`WriteTerm.lean`) | the high increment certified at $(r_{\mathrm{bit}}, r_5)$ | the same | $(m + 1)/q$ |
| 10 | `BinaryHost.BytecodeBatch.checked_of_input` (`HostSteps.lean`), from the batch's own soundness; premise `BytecodeBatch.HostsPorts` (`PortChecks.lean`) for the port families | the record member's claim, the increment claims and the claims handed to the batch | `BytecodeBatch.Done` with `CycleJoin.CheckedClaims` | the batch's |
| 11 and 12 | none for the product's claims (`ProductSegment.Lifts`, fact 3); `checked_through_opening` (`OpenedExit.lean`) covers the port exit only | `CycleJoin.CheckedClaims` and the batch's output claims | | |

Stages 1 to 4, 9 and 10 are already composed into one certificate of the segment:
`checked_segment_of` (`Component.lean`), with `writes` free and any claims beside the join's
outputs. `checked_segment_checkingPorts` (`PortChecks.lean`) instantiates it with the port exit's
claims checked inside the segment, under the premises of stages 7 and 10, and it is the form that
`ProductSegment.Lifts` lifts. Its typed forms are `checked_zbcSegment` (`ZbcComponent.lean`),
`checked_canonicalZbcSegment` and `checked_canonicalGfSegment` (`Canonical.lean`), and the
stored, placed, tiled, column, core, hosted and scheduled forms built on the canonical ones. All
of them end in `CycleJoin.CheckedClaims`, without the port exit's claims. The Xgf128 high increment on the Boolean cube
needs `BinaryView.HighCubeFromPoint` (`BooleanIncrement.lean`), a named premise.

## Main definitions

* `Stage.productStages`: the stages above, as constructors of `Stage`.

## Main results

* `Stage.productStages_sublist`: they appear in `Stage.all` in the same order.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Schedule.Stage

/-- **The stages where a binary product draws, checks or has a member**, in Rust's order. The
module docstring says what the product does in each.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def productStages : List Stage :=
  [spartanOuter, productRegistration, routerSlots, routerCycles, productReads, coverage,
    memoryRead, memoryValue, productPreparation, memoryBytecode, reduceCycles, traceOpening]

/-- **The product's stages keep the full verifier's order.** They form a sublist of
`Stage.all`. -/
theorem productStages_sublist : productStages.Sublist all := by
  decide

end BinaryJoltQed.Piop.Composition.Full.Schedule.Stage
