# binary-jolt-codec

The Kestrel wire-codec lane: the Table 17 canonical encodings and the
streaming-hygiene disciplines of the flat-lattice frontier read
(`docs/reports/kestrel-deep-dive.md`), brought to our stack as wire-only
levers with zero soundness content.

- **ZigZag + optimal-shift Golomb-Rice** on concentrated signed vectors
  (the Kestrel-Tucked tail).
- **Minimal-width two's-complement bit-packing** on uniform-width
  vectors (the Fanned/KestrelF2 lane).
- **Degree-0 lift elision**: determined coefficients omitted on the
  wire, reconstructed by the verifier.
- **The leaf-chunk digest**: one 32-byte shake256 binding replacing
  multi-KiB final-layer node tables, verifier-recomputed.
- **Narrow-witness streaming** and **active-prefix compaction** — the
  memory-hierarchy hygiene.
- **The audit pass**: prices the three levers over a serialized-field
  table.

Deserialization is canonical at every boundary: decoded values strictly
inside their range, unused high bits zero, unary runs bounded, trailing
bytes rejected.
