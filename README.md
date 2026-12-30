# Whisky

Whisky is a general-purpose systems programming language. Its compiler,
Still, can mathematically prove at compile time that a function satisfies
its contract. Still generates native code through LLVM and supports
[PyTorch](#native-pytorch-support) through LibTorch.

Whisky was designed with low-latency systems and machine learning in
mind. Its contracts can describe the result of a computation, the
state a function leaves behind on failure, or whether any of the
functions it calls can allocate memory. Still can also compare two
versions of a library's interface and detect changes that invalidate
assumptions made by existing callers.

[Install Whisky](INSTALL.md) · [`wky` commands](docs/tools/wky.md) · [First program](docs/learn/first-program.md) ·
[Manual](docs/README.md) · [Safety rules](docs/verification/rules.md) ·
[Library reference](docs/api/README.md)

## Contracts in a large codebase

Consider an ML platform where training, inference and data preparation
share a scheduler. A training job needs four GPUs and 64 GiB of RAM.
The first machine has four GPUs but only 32 GiB free, so the scheduler
tries a second machine and the job starts there.

An integration test that checks whether the job starts would pass even
if the reservation library had marked all four GPUs on the first machine
as busy before discovering the shortage of memory.

The scheduler relies on a property of the reservation library. A
successful reservation deducts exactly the resources requested. A failed
one leaves the machine's available capacity unchanged.

```wky
pub struct Capacity {
    u32 gpus;
    u32 ram_gib;
}

@boundary, strong_fault_rollback
pub fn i32 reserve(mut Capacity free, u32 gpus, u32 ram)
    ok => gpus <= old(free.gpus) && ram <= old(free.ram_gib) &&
          free.gpus == old(free.gpus) - gpus &&
          free.ram_gib == old(free.ram_gib) - ram
    err => gpus > old(free.gpus) || ram > old(free.ram_gib)
{
    if (gpus > free.gpus || ram > free.ram_gib) { return err(1); }
    free.gpus -= gpus;
    free.ram_gib -= ram;
    return 0;
}
```

Still proves this property for every possible starting capacity and
request in the function's input types. The proof covers the in-memory
update, including every error return. The scheduler can therefore try
the next machine without having to know whether the library checks
availability up front or rolls back a partial reservation.

Now suppose a new version of the library requires every job to request
at least one GPU. The implementation can satisfy that contract perfectly
while excluding every CPU-only job the data preparation team runs.

Whisky's [compatibility check](docs/verification/compatibility.md)
catches the break by comparing the two contracts, even if the affected
callers live in another repository. For an intentional change, Still
can verify that the inputs excluded or guarantees weakened match
exactly what the maintainers declared. Projects can also keep the
[specification and implementation in separate packages](docs/tools/projects.md#project-manifests).

## Memory and performance

Still checks ownership and borrowing in ordinary builds. A parser can
return [views into a receive buffer](docs/ownership/views.md) without
copying the payload. Even if the caller stores those views in a
collection, Still tracks which buffer backs them and rejects an overwrite
while the views are still in use.

In a [high-frequency trading system](docs/performance/quotes.md), a
quote handler can require that its entire call path be free of heap
allocation, blocking operations and system calls. A change to a helper
or a destructor can then fail the build at the point where it breaks
that guarantee. The language also supports [SIMD vectors and masks](docs/performance/simd.md),
[structured parallelism](docs/concurrency/intro.md) and [C and C++ interop](docs/interop/c.md).

## Native PyTorch support

Whisky has language support for tensor shapes, indexed equations and
differentiable kernels. The optional LibTorch runtime lets a native
Whisky executable train and run models without a Python interpreter.

```wky
import torch;

@kernel
fn f32 swish(f32 x) {
    return x * sigmoid(x);
}

pub fn tensor[B, 2] project(tensor[B, 3] input, tensor[3, 2] weights) {
    ein scores[b, c] = input[b, f] * weights[f, c];
    return swish(scores);
}
```

Here the batch size can vary, while each sample has three input features
and two output scores. Still checks dimensions it knows at compile time
and emits checks for dynamic shapes. The scalar definition of `swish`
also supplies the tensor operation and its backward pass for PyTorch
autograd.

[Models and kernels](docs/ml/reference.md) · [Training and checkpoints](docs/ml/training.md) ·
[Exchanging data with Python](docs/ml/training.md#bring-in-a-dataset-from-python)

## Verification and its scope

`wky check` asks Still to prove trap freedom and termination across
ordinary functions, including functions without handwritten contracts.
Still can [infer what a private helper needs](docs/verification/inference.md)
and check the condition at its callers. An executable [`math fn`](docs/language/math.md)
can also appear in a contract, so a reference calculation can specify
what an optimized implementation must return.

Still translates a function's contracts into proof obligations over
[MIR](docs/compiler/mir.md), the compiler's intermediate representation.
For each obligation it asks Z3 whether a violation is possible under
the assumptions of the contract.
A proof can also affect the generated code. For example, Still can
[omit a bounds check](docs/performance/measurement.md) where it has
proved the index is in range.

The verifier currently models a [subset of MIR](docs/compiler-and-toolchain/coverage-matrix.md).
The [verification inventory](docs/verification/review.md#read-the-inventory)
records which properties were proved for each function and which
external implementations were trusted. [Strict certificate mode](docs/verification/modes.md)
requires independent checking of applicable solver proofs.

You can also [extract a Lean 4 model](docs/verification/lean-model.md)
of a Whisky implementation. For example, a function can lend a caller
a writable field of a price level. In Lean you can prove that writing
through that reference changes the quantity and preserves the price,
for every possible input.

This repository includes [Lean 4 soundness proofs](lean/WhiskyVir) for
selected parts of the [Vir verification model](docs/compiler/vir.md).
The compiler's lowering, LLVM, the linker and runtime libraries including
LibTorch remain [trusted](docs/compiler/status.md).

## Build from source

Follow the [platform setup](INSTALL.md) for LLVM and Clang 21, CMake,
Ninja, Python and Z3. With submodules initialized, a source build looks like this.

```sh
cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build-cmake --parallel
export PATH="$PWD/build-cmake:$PATH"
wky version
wky run examples/hello.wky
```

A project created with `wky init replay` has its own entry point, so
`wky run` needs no filename inside `replay/`. The
[Still command line](docs/tools/commands.md) is available for direct
compiler use.

CMake looks for LibTorch by default. The [installation notes](INSTALL.md)
cover optional dependencies and release builds.

[Compiler source map](docs/compiler/source.md) · [Tests](tests/README.md) ·
[Benchmarks](bench/README.md) · [Contributing](CONTRIBUTING.md)

Whisky is licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and
[the timbr license](third_party/timbr.LICENSE) for attribution.
