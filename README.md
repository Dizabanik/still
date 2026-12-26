# Whisky

Whisky is a native systems language for writing formally verified programs.
Its compiler, Still, proves function contracts over supported MIR and
ships with Lean 4 soundness proofs for parts of that verification model.
Still also has anti-gaming checks for human- and LLM-written code. A patch
that passes the tests can still be rejected for weakening a public
guarantee, shrinking the accepted input domain or leaving a proof
obligation unmet.

## Where Whisky fits

A service that decodes binary messages needs to handle untrusted lengths
and offsets without copying every field. It also needs to keep accepting
valid messages from older clients as the decoder evolves.

Whisky tracks which receive buffer backs each decoded view, even when
the decoder stores those views in a container. A caller cannot recycle
the buffer while a view is still in use. Contracts can express which
formats the decoder accepts, what it returns on failure, and how its
offsets stay within bounds. When Still proves a bounds check redundant,
it can omit that check on the verified path. LLVM 21 is the trusted
native backend. [Ownership and views](docs/language-guide/memory-and-errors.md) ·
[Verification](docs/compiler-and-toolchain/verification.md)

Whisky has built-in tensor syntax for PyTorch through an optional LibTorch
runtime, including shape annotations, indexed tensor equations and
differentiable kernels. SIMD vectors and masks are language types. The
standard collections use Abseil for some ordered containers and Kama
for some hash containers. [Tensors](docs/language-guide/tensors.md) ·
[SIMD](docs/language-guide/simd.md) · [Collections](docs/stdlib/collections.md)

## Example code in Whisky

```wky
import torch;

default device = cpu, dtype = f32;

fn f32 rms([4]f32 reference) {
    f32x4 lanes = reference[0..];
    return sqrt((lanes * lanes).sum() / 4.0f32);
}

@kernel
fn f32 gate(f32 x) {
    return x * sigmoid(x);
}

pub fn i32 main() {
    [4]f32 reference = {1.0f32, 2.0f32, 2.0f32, 1.0f32};
    f32 scale = rms(reference);

    tensor[2, 4] readings = torch.tensor([
        [0.2, 1.0, -0.5, 0.4],
        [1.5, 0.3,  0.7, 0.1],
    ]);
    tensor[4, 2] weights = torch.tensor([
        [ 0.5, -0.2],
        [ 0.1,  0.8],
        [-0.3,  0.4],
        [ 0.2,  0.5],
    ]);

    auto normalized = readings / scale;
    ein projected[b, k] = normalized[b, f] * weights[f, k];
    auto scores = gate(projected);
    println("scores: {scores[0][0].item():.4f}, {scores[0][1].item():.4f}");
    return 0;
}
```

## Checking the specification

Suppose a decoder patch makes the proof easier by excluding an older
message format. The new implementation may pass its tests and satisfy
its narrower contract while existing clients still depend on that format.
An anchor check compares the accepted inputs and guarantees with the
previous contract. An intentional compatibility break can be described
as a delta and checked against the actual difference.

Whisky can check implementation boundaries against a separately maintained
specification. Genesis checks look for supported cases of ambiguous
results, gaps in the input domain and specifications that admit stubs.
Strict certificate mode requires independent checking of solver proofs
where applicable. The release workflow combines proof and policy checks
with inspection of the emitted object and can tie the results to that
artifact in a manifest. [Specification checks](docs/compiler-and-toolchain/verification.md#compare-public-specifications) ·
[Release checks](docs/compiler-and-toolchain/verification.md#build-for-release)

## Build and explore

The source build uses LLVM and Clang 21, CMake and Python. See
[installation](INSTALL.md) for platform setup and release archives.
Once the toolchain and submodules are available, build Still from the
repository root.

```sh
cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build-cmake --parallel
./build-cmake/still --version
```

- [Language and toolchain documentation](docs/README.md)
- [`src/mir`](src/mir) and [`src/verify`](src/verify) for MIR analysis, contract checking and release checks
- [`lean/WhiskyVir`](lean/WhiskyVir) for soundness models and [`lean/WhiskyProof`](lean/WhiskyProof) for reusable lemmas
- [Test harness](tests/README.md) and [contributing](CONTRIBUTING.md)

Whisky is licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and
[the timbr license](third_party/timbr.LICENSE) for attribution.
