# Whisky

Whisky is a general-purpose systems programming language with
**automatic verification by default**. Its compiler, Still, can find
inputs that make ordinary code fail before you write a single test or
contract. When you specify what a function should do, Still can
mathematically prove at compile time that it satisfies its contract
for every input the contract allows.

The average of two prices always fits between them. So what could go
wrong with this function?

```wky
pub fn u64 midpoint(u64 bid, u64 ask) {
    return (bid + ask) / 2;
}
```

Still finds and replays a [counterexample](docs/performance/quotes.md).
With `bid = 1` and `ask = 18446744073709551615`, the answer fits in
a `u64`, but the sum overflows before the division.

An ordinary `wky build` asks Still to prove that functions terminate
and that checked operations such as arithmetic and indexing cannot
trap. The proof can even cross function boundaries. Still can infer
what a private helper requires, prove it at each call and use that
proof to remove a runtime check.

Whisky compiles to native code through LLVM. It was designed with
low-latency systems and machine learning in mind. In a trading system,
a single heap allocation deep in a quote handler's call path can be
a compile-time error. In a neural network, a scalar function written
in Whisky can supply both a tensor operation and its backward pass
for [PyTorch](#native-pytorch-support).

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

fn void debit(mut u32 available, u32 amount) {
    available -= amount;
}

@boundary, strong_fault_rollback
pub fn i32 reserve(mut Capacity free, u32 gpus, u32 ram)
    ok => gpus <= old(free.gpus) && ram <= old(free.ram_gib) &&
          free.gpus == old(free.gpus) - gpus &&
          free.ram_gib == old(free.ram_gib) - ram
    err => gpus > old(free.gpus) || ram > old(free.ram_gib)
{
    if (gpus > free.gpus || ram > free.ram_gib) { return err(1); }
    debit(mut free.gpus, gpus);
    debit(mut free.ram_gib, ram);
    return 0;
}
```

Still proves this contract for every starting capacity and request
representable by the input types. Moving the RAM check below the first
call to `debit` reintroduces the original bug. The
[rollback guarantee](docs/verification/state.md) gives Still enough
information to say exactly what went wrong.

```text
@strong_fault_rollback violated: 'free.gpus' not restored to entry state on fault exit
```

There is no handwritten contract on `debit`. From the subtraction
alone, Still [infers](docs/verification/inference.md) that
`amount <= available` must hold on entry. It proves this at both calls.
The branch that refuses a job stays in the program. The two
[underflow checks](docs/performance/measurement.md) can go.

What if `debit` simply sets `available` to zero? The arithmetic is
perfectly safe, but a job that asks for one GPU can now tie up eight.
The contract on `reserve` catches that mistake too.

Now suppose a new version of the library requires every job to request
at least one GPU. The implementation can satisfy that contract perfectly
while excluding every CPU-only job the data preparation team runs.

Whisky's [compatibility check](docs/verification/compatibility.md)
catches the break by comparing the two contracts, even if the affected
callers live in another repository. For an intentional change, Still
can verify that the inputs excluded or guarantees weakened match
exactly what the maintainers declared. Projects can also keep the
[specification and implementation in separate packages](docs/tools/projects.md#project-manifests).

## An executable specification

An exchange simulator and a live matching engine have to agree on the
rules of the market. The simulator can calculate the size of a trade
with a single [`math fn`](docs/language/math.md).

```wky
math fn u64 allowed(u64 left, u64 requested) =
    if (requested <= left) { requested } else { left };
```

The matching engine updates the order in place. Its contract can say
`ensures result == allowed(old(left), requested)`. The same function
the simulator runs specifies what the engine must return. If the
exchange switches to all-or-nothing orders, updating `allowed` gives
the simulator its new behavior and the engine a new proof obligation.

For recursive specifications, Whisky supports
[proofs by induction](docs/verification/induction.md) directly in the
language. For example, a `proof fn` can establish that appending two
lists adds their lengths, however long the lists are. Still also
supports strong induction, lexicographic induction over several
arguments and proofs about mutually recursive definitions. Proof
functions disappear from the executable.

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
that guarantee. Still also [inspects the generated machine code](docs/performance/measurement.md#which-function-did-the-object-check-inspect)
for violations such as a stack budget overrun.

Suppose we want the sum of the squares of a million `u16` samples.
We can write a [pipeline](docs/sequences/pipelines.md) with one
[lambda](docs/language/lambdas.md) to square each sample and another
to add it to the running total. Still fuses the map and fold into one
loop. There's no array of a million squares, and an invariant on the
fold lets Still prove that the total fits in a `u64`.

The language also supports [SIMD vectors and masks](docs/performance/simd.md),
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

Still can follow shapes through a [model's layers](docs/ml/reference.md#which-head-did-we-call).
For example, an object detector might have one head that returns three
class scores and another that returns four box coordinates. Both accept
the same input. If a method promises three scores but calls the box
head, Still can catch the mistake before the first training batch.

[Models and kernels](docs/ml/reference.md) · [Training and checkpoints](docs/ml/training.md) ·
[Exchanging data with Python](docs/ml/training.md#bring-in-a-dataset-from-python)

## Verification and its scope

By default, `wky check`, `wky build`, `wky run` and `wky test` request
proofs for every non-extern function. A function marked `@partial` may
run indefinitely. Still generates proof obligations from the
[operations it models](docs/compiler-and-toolchain/coverage-matrix.md)
in [MIR](docs/compiler/mir.md), its intermediate representation.
It asks Z3 whether any input satisfying the assumptions can violate
an obligation.

The [verification inventory](docs/verification/review.md#read-the-inventory)
from `wky verify` records what Still proved for each function and which
external implementations it trusted. In [strict mode](docs/verification/modes.md),
Still requires independently checked evidence for applicable solver
proofs.

Still can also [translate a Whisky implementation into pure Lean 4 functions](docs/verification/lean-model.md).
Consider a price level whose price and quantity are both `u32`. A
function that lends a writable reference to the wrong field would
still have the right type.

Following [Aeneas](https://github.com/AeneasVerif/aeneas), the Lean
model represents the loan by the current quantity and a function that
rebuilds the price level when the caller finishes writing. A Lean
theorem can then state that **every** replacement updates the quantity
and preserves the price. Still checks the theorem against the model
extracted from the current implementation.

This repository includes [Lean 4 soundness proofs](lean/WhiskyVir) for
selected parts of the [Vir verification model](docs/compiler/vir.md).
The compiler's lowering, LLVM, the linker and runtime libraries including
LibTorch remain [trusted](docs/compiler/status.md).

## Build from source

The [platform setup](INSTALL.md) covers LLVM and Clang 21, CMake,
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
