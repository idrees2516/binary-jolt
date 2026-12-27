# binary-jolt-cuda

The CUDA prover for Binary Jolt. It runs the prover on an NVIDIA GPU and produces the same proof
bytes as the CPU prover. The book's [CUDA backend](../../docs/book/src/implementation/cuda.md)
chapter describes what runs on the device, the supported configurations, and the device memory plan.

## Requirements

- Linux and a CUDA toolkit of release 13.3 or newer, the first release with the carry-less
  multiply-add instruction that the field kernels use.
- One of the qualified `sm_120` devices: the RTX 5090 or RTX PRO 6000.

Without the `cuda` feature, the crate builds without a CUDA toolkit and exposes the same types,
and opening a device reports that no device exists.

## Build

```sh
cargo build --locked --release -p binary-jolt-cuda --features cuda
```

The build compiles kernel images for `sm_120` plus `compute_120` PTX, which targets RTX 5090 and
RTX PRO 6000.

## Supported configurations

The CUDA prover does not yet cover every configuration. It proves the production configuration
and several smaller ones, and it refuses an unsupported configuration before doing any device
work. The refusal names the missing capability.

## Tests

The `conformance` and `bench` test targets need the `cuda` feature and a GPU:

```sh
cargo nextest run --locked -p binary-jolt-cuda --features cuda,test-utils
```
