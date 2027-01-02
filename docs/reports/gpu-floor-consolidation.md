# The GPU-floor consolidation queue

Date: 2027-01-02. The thirty-eight `quang/gpu-floor-*` branches are
thirty-eight parallel waves of the CUDA floor work, and they conflict —
with each other and with today's main (they forked before the
upstream merges main has since taken). A mechanical consolidation merge
is not possible: the octopus strategy refuses, and every wave conflicts
with the first one merged. The consolidation is therefore a *review
queue*, and this pull request is its tracking artifact.

## The queue, in review order

The order follows the dependency: the engine core first (everything
else builds on it), then the deletions and fixtures it unlocks, then the
speed waves.

| Order | Wave | Its subject (from the branch's own log) |
|---|---|---|
| 1 | `gpu-floor-p2-engine-core` | the batch engine core, round-1 review addressed, wave-1 hooks |
| 2 | `gpu-floor-p2-engine-spike` | the engine spike's T26 benchmark, clippy satisfied |
| 3 | `gpu-floor-poolstack` | the pool stack (merges clean against main) |
| 4 | `gpu-floor-ingest-replay` | ingest-replay review round 1 findings |
| 5 | `gpu-floor-fix-cutplan-vram` | streaming arena growth cap simplified, the `cfg(not(cuda))` branch dropped |
| 6 | `gpu-floor-del-wave2-schedule-ir-tests` | schedule IR test removal, wave 2 |
| 7 | `gpu-floor-del-wave2-bigint-and-bytecode-tests` | bigint and bytecode test removal, wave 2 |
| 8 | `gpu-floor-del-wave3-remaining-ir-tests` | the remaining IR tests, wave 3 |
| 9 | `gpu-floor-del-ir-mock-tests` | the mock-driver tests |
| 10 | `gpu-floor-del-registers-and-bitz-orphans` | register and BitZ orphan removal |
| 11 | `gpu-floor-del-registers-fake-tests` | the fake register tests |
| 12 | `gpu-floor-del-host-only-tests` | host-only test removal (`sha2` marked used by the nvcc cache module) |
| 13 | `gpu-floor-del-host-twins` | dead compact-pack and backed helpers removed |
| 14 | `gpu-floor-del-cuda-fixtures-and-preloads` | the CUDA fixtures and preloads |
| 15 | `gpu-floor-del-cfg-sweep-keccak-whir` | early device types kept public for the hosted link interface |
| 16 | `gpu-floor-revert-router-slots-fold` | the router slots fold reverted |
| 17 | `gpu-floor-revert-reduce-156` | reduce 156 reverted |
| 18 | `gpu-floor-replay-dead` | replay-dead removal |
| 19 | `gpu-floor-scoutspeed` | the scout speed run |
| 20 | `gpu-floor-scout` | the scout |
| 21 | `gpu-floor-speed-router-cycles-run` | the router-cycles speed run |
| 22 | `gpu-floor-speed-router-cycles` | router cycles |
| 23 | `gpu-floor-speed-router-slots` | router slots |
| 24 | `gpu-floor-speed-family-router-prep` | family router prep |
| 25 | `gpu-floor-speed-reduce-cycles-v2` | reduce cycles v2 |
| 26 | `gpu-floor-speed-reduce-cycles` | reduce cycles |
| 27 | `gpu-floor-speed-hosted-projection` | the hosted projection speed run (main's hosted CPU claim model removal taken) |
| 28 | `gpu-floor-speed-whir-open` | the WHIR open speed run |
| 29 | `gpu-floor-speed-bitz-tick` | the BitZ tick |
| 30 | `gpu-floor-speed-compact-ports` | compact ports |
| 31 | `gpu-floor-speed-memory-read` | memory reads |
| 32 | `gpu-floor-speed-recursion-pipeline` | the recursion pipeline |
| 33 | `gpu-floor-node-guest` | the node guest |
| 34 | `gpu-floor-devtests` | the device tests |
| 35 | `gpu-floor-tooling` | the tooling |
| 36 | `gpu-floor-pinbump` | the pin bump |
| 37 | `gpu-floor-warm` | the warm-up |
| 38 | `gpu-floor-cutplan` | the cut plan |

## The resolution process

1. Rebase each wave onto main in the queue's order (the engine core
   first); resolve the conflicts against main's upstream merges — the
   CUDA files the waves touch moved under the `admission` restructure.
2. One pull request per *group* (the deletion waves 6–15 are one PR;
   the speed waves 19–32 are one PR per family), each gated by the
   battery's release profile.
3. This branch is the queue's home: the table's status column fills as
   waves land. The queue closes when the table is all green and the
   `gpu-floor-*` branches delete.
