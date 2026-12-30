# Whisky

Whisky is a general-purpose systems programming language with
**automatic verification by default**. The compiler can find
an input that breaks ordinary code and replay the failure before
you've written a single test or contract. Whisky can also mathematically
prove at compile time that a function satisfies its contract for every
permitted input.

An ordinary `wky build` asks the compiler to prove that functions
terminate and that checked operations such as arithmetic and indexing
cannot trap. Whisky can infer what a private helper requires, prove
it at every call and use that proof to remove a runtime check.

Those guarantees can extend across releases. If a new version of a
library quietly rules out inputs your application depends on, Whisky
can [catch the change](#contracts-in-a-large-codebase) without access
to your application's source.

Whisky compiles to native code through LLVM. It was designed with
low-latency systems and machine learning in mind. A trading system can
[prove an exact pricing rule](#the-midpoint-of-two-prices) and forbid
heap allocation throughout the calculation. A [PyTorch model](#native-pytorch-support)
can use a custom activation written as a scalar Whisky function.
The compiler generates its backward pass.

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

Whisky proves this contract for every starting capacity and request
representable by the input types. Moving the RAM check below the first
call to `debit` reintroduces the original bug. The
[rollback guarantee](docs/verification/state.md) lets the compiler
pinpoint the error.

```text
@strong_fault_rollback violated: 'free.gpus' not restored to entry state on fault exit
```

There is no handwritten contract on `debit`. From the subtraction
alone, Whisky [infers](docs/verification/inference.md) that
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
callers live in another repository. For an intentional change, Whisky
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
lists adds their lengths, however long the lists are. The language also
supports strong induction, lexicographic induction over several
arguments and proofs about mutually recursive definitions. Proof
functions disappear from the executable.

## The midpoint of two prices

A market data feed quotes a bid of 100 ticks and an ask of 103.
The midpoint, rounded down to a whole tick, is 101. An average
always fits between its inputs. What could go wrong?

```wky
pub fn u64 midpoint(u64 bid, u64 ask) {
    return (bid + ask) / 2;
}
```

With no annotations at all, Whisky finds and replays a counterexample.
For `bid = 1` and `ask = 18446744073709551615`, the sum is one more
than a `u64` can hold. The division comes too late.

What if we halve the spread before adding it to the bid?

```wky
@no_abort
pub fn u64 midpoint(u64 bid, u64 ask) {
    return bid + (ask - bid) / 2;
}
```

This time `wky check quote.wky` points to the **subtraction**.
On a crossed quote such as `bid = 103`, `ask = 100`, the spread is
negative. We had ordered prices in mind, but the function accepts
every pair of unsigned integers.

The [quote handler](docs/performance/quotes.md) can decide what to do
with crossed quotes. Once it has established that `bid <= ask`, we can
use the original formula as the specification, with enough room for
the sum.

```wky
@noalloc, no_abort, no_blocking, no_syscall
pub fn u64 midpoint(u64 bid, u64 ask)
    requires bid <= ask
    ensures (u128)result == ((u128)bid + (u128)ask) / 2
{
    return bid + (ask - bid) / 2;
}
```

Whisky proves that the 64-bit implementation agrees with the 128-bit
calculation for **every ordered pair of prices**, including odd
spreads and prices at the top of the range. The wider arithmetic
appears only in the contract. At each verified call site, the compiler
also checks that the caller has established `bid <= ask`.

## Memory and performance

Whisky checks ownership and borrowing in ordinary builds. A parser can
return [views into a receive buffer](docs/ownership/views.md) without
copying the payload. Even if the caller stores those views in a
collection, the compiler tracks which buffer backs them and rejects
an overwrite while the views are in use.

In a [high-frequency trading system](docs/performance/quotes.md), a
quote handler can require that its entire call path be free of heap
allocation, blocking operations and system calls. A change to a helper
or a destructor can then fail the build at the point where it breaks
that guarantee. Whisky also [inspects the generated machine code](docs/performance/measurement.md#which-function-did-the-object-check-inspect)
for violations such as a stack budget overrun.

Suppose we want the sum of the squares of a million `u16` samples.
We can write a [pipeline](docs/sequences/pipelines.md) with one
[lambda](docs/language/lambdas.md) to square each sample and another
to add it to the running total. Whisky fuses the map and fold into one
loop. There's no array of a million squares, and an invariant on the
fold lets the compiler prove that the total fits in a `u64`.

The language also supports [SIMD vectors and masks](docs/performance/simd.md),
[structured parallelism](docs/concurrency/intro.md) and [C and C++ interop](docs/interop/c.md).

## Native PyTorch support

A scalar function in Whisky can become a differentiable PyTorch
operation. Here `swish` sits between a learned projection and a linear
layer. The compiler generates both the tensor operation and its
backward pass for PyTorch autograd. The whole program trains and runs as a
native executable through LibTorch, without a Python interpreter.

```wky
import torch;
import torch.nn as nn;
import torch.nn.functional as F;
import torch.optim as optim;

@kernel
fn f32 swish(f32 x) {
    return x * sigmoid(x);
}

model Classifier {
    param weights = torch.randn(3, 8);
    output = nn.Linear(8, 2);

    tensor[B, 2] forward(tensor[B, 3] input) {
        ein hidden[b, h] = input[b, f] * weights[f, h];
        return output(swish(hidden));
    }
}

pub fn i32 main() {
    torch.manual_seed(7);
    auto net = Classifier();
    auto opt = optim.AdamW(net, lr: 0.05);
    auto x = torch.tensor([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]);
    auto y = torch.tensor([0, 1]);

    for (step in 0..20) {
        auto loss = opt.step { F.cross_entropy(net(x), y) };
    }
    infer (net) {
        auto classes = net(x).argmax(dim: 1);
        println("{classes[0].item()} {classes[1].item()}");
    }
    return 0;
}
```

Each row has three features. The `ein` equation sums over `f` to
produce eight hidden values per row. Whisky can [follow the shapes
through the model](docs/ml/reference.md#which-head-did-we-call) even
when the batch size `B` is unknown. Changing the output layer to
`nn.Linear(8, 4)` breaks the promise of two scores per row. The
compiler catches that before the first training batch.

```text
return tensor shape mismatch at axis 1: expected 2, got 4
```

With the original layer, `wky run --contracts train.wky` prints
`0 1`, the predicted classes for the two training rows. Each
`opt.step` computes the loss, propagates gradients through `swish`
and updates both the projection weights and the linear layer.
The `infer` block switches the model to evaluation mode and suspends
gradient recording for the prediction.

[Models and kernels](docs/ml/reference.md) · [Training and checkpoints](docs/ml/training.md) ·
[Exchanging data with Python](docs/ml/training.md#bring-in-a-dataset-from-python)

## Verification and its scope

By default, `wky check`, `wky build`, `wky run` and `wky test` request
proofs for every non-extern function. A function marked `@partial` may
run indefinitely. The compiler generates proof obligations from the
[operations it models](docs/compiler-and-toolchain/coverage-matrix.md)
in [MIR](docs/compiler/mir.md), its intermediate representation.
It asks Z3 whether any input satisfying the assumptions can violate
an obligation.

The [verification inventory](docs/verification/review.md#read-the-inventory)
from `wky verify` records what Whisky proved for each function and which
external implementations it trusted. In [strict mode](docs/verification/modes.md),
the compiler requires independently checked evidence for applicable solver
proofs.

The compiler can also [translate Whisky code into pure Lean 4 functions](docs/verification/lean-model.md).
Consider a price level whose price and quantity are both `u32`.
A function meant to lend a writable reference to the quantity could
return a reference to the price by mistake. Both have the same type.

Following [Aeneas](https://github.com/AeneasVerif/aeneas), the Lean
model represents the loan by the current quantity and a function that
rebuilds the price level when the caller finishes writing. A Lean
theorem can then state that **every** replacement updates the quantity
and preserves the price. Whisky checks the theorem against the model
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
[compiler command line](docs/tools/commands.md) gives direct access
to individual compilation stages.

CMake looks for LibTorch by default. The [installation notes](INSTALL.md)
cover optional dependencies and release builds.

[Compiler source map](docs/compiler/source.md) · [Tests](tests/README.md) ·
[Benchmarks](bench/README.md) · [Contributing](CONTRIBUTING.md)

Whisky is licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and
[the timbr license](third_party/timbr.LICENSE) for attribution.
