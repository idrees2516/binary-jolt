# binary-jolt-cuda

The CUDA prover for Binary Jolt. It runs the prover on an NVIDIA GPU and produces the same proof
bytes as the CPU prover. The book's [CUDA backend](../../docs/book/src/implementation/cuda.md)
chapter describes what runs on the device, the supported configurations, and the device memory plan.

## Requirements

- Linux and a CUDA toolkit of release 13.3 or newer, the first release with the carry-less
  multiply-add instruction that the field kernels use.
- One of the qualified devices: the B200 (`sm_100`), the RTX 5090 and RTX PRO 6000 (`sm_120`), or
  the GB10 (`sm_121`).

Without the `cuda` feature, the crate builds without a CUDA toolkit and exposes the same types,
and opening a device reports that no device exists.

## Build

```sh
cargo build --locked --release -p binary-jolt-cuda --features cuda
```

By default the build compiles kernel images for `sm_120` plus `compute_120` PTX, which covers
RTX 5090, RTX PRO 6000, and `sm_121`. To run on another GPU architecture (such as `sm_100` on
B200 or `sm_89`), select the matching architecture at build time by setting `BINARY_JOLT_CUDA_ARCHS`
to a comma-separated subset of `sm_89`, `sm_100`, and `sm_120`, for example
`BINARY_JOLT_CUDA_ARCHS=sm_100,sm_120`.

## Supported configurations

The CUDA prover does not yet cover every configuration. It proves the production configuration
and several smaller ones, and it refuses an unsupported configuration before doing any device
work. The refusal names the missing capability.

## Tests

The `conformance` and `bench` test targets need the `cuda` feature and a GPU:

```sh
cargo nextest run --locked -p binary-jolt-cuda --features cuda,test-utils
```
