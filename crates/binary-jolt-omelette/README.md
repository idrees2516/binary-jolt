# The Omelette lane

Hash-based aggregate signatures without polynomial commitments, after IACR ePrint
2026/1102: the batch argument for computationally unique witnesses — the power-sum
sketch, the circuit reduction to one linear claim, the column and row contractions with
the exact pairing-loss schedule, the terminal Vandermonde head-solve, the sample and the
recursion with inherited equations — over `F2^128`, with the carry-less multiply on the
SIMD registers and every fast path differential-tested against its scalar reference.

See `docs/reports/omelette-lane.md` for the design, the marked divergences from the
paper's truncated sections, the test battery, and the benchmark parity run against the
paper's headline configuration.
