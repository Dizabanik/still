# Which dimension goes where?

[Whisky manual](../README.md) / [Machine learning](../README.md#machine-learning)

Each sample has three measurements. We'll turn them into four scores
by multiplying a batch by a matrix of ones. What should the first
score be?

With `wky run --contracts scores.wky`, Still checks the shapes
it knows before the first tensor operation executes. The library uses native
operations that the full trap-freedom proof cannot discharge. Review
[the runtime assumptions](../verification/release.md#which-dependencies-do-we-trust)
before relying on a particular operation.

## Enable LibTorch

Configure the source build with `-DSTILL_WITH_TORCH=ON`. CMake looks for
a Torch installation, including the CMake prefix reported by `import torch`
in the configured Python interpreter. You can also supply LibTorch through
`CMAKE_PREFIX_PATH`. Look for the CMake message confirming the runtime was
enabled. `wky still --torch-ldflags` prints link options for code that links
Whisky tensor objects separately. Keep the matching LibTorch shared
libraries available at runtime.

On Linux, a CUDA build of Torch needs a matching CUDA toolkit to configure.
If the optional runtime cannot be configured, Still builds without it.
See `CMakeFiles/torch-probe.log` in the build directory for the reason.
`-DSTILL_WITH_TORCH=OFF` skips Torch discovery.

## Rows are samples

<!-- run: 3 -->
```wky
import torch;

pub fn i32 main() {
    tensor[2, 3] input = torch.ones(2, 3);
    tensor[3, 4] weights = torch.ones(3, 4);
    auto output = input @ weights;
    println("{output[0][0].item()}");
    return 0;
}
```

There are two samples, each with three features. Each score is a sum
of **three** products, so we print `3`. The output has two rows and four
columns. We've deliberately asked for four scores here so that you can
tell the output width apart from the batch size.

Change both occurrences of `3, 4` in the weights line to `5, 4`.

<!-- reject: tensor matmul shape mismatch -->
```wky
import torch;

pub fn i32 main() {
    tensor[2, 3] input = torch.ones(2, 3);
    tensor[5, 4] weights = torch.ones(5, 4);
    auto output = input @ weights;
    return 0;
}
```

```text
tensor matmul shape mismatch: inner dimensions 3 and 5 do not match
```

Making the initializer agree with the annotation is only half the job.
Still also knows what `@` needs from its operands. Use `*` when you
mean elementwise multiplication.

## Leave the batch size open

<!-- run: 8 -->
```wky
import torch;
import torch.nn as nn;

default device = cpu, dtype = f32;

model Projection {
    linear = nn.Linear(3, 2);

    tensor[B, 2] forward(tensor[B, 3] x) {
        return linear(x);
    }
}

pub fn i32 main() {
    auto model_instance = Projection();
    infer (model_instance) {
        auto output = model_instance(torch.ones(4, 3));
        println("{output.numel()}");
    }
    return 0;
}
```

Now there are two scores per sample. Four samples give `8` elements.
Inside a `model`, a method omits `fn`. Calling the model calls `forward`.
The letter `B` lets a later call use a different number of rows.

Still rejects a call when the known argument shapes disagree with the
parameter shapes. For dynamic arguments, it checks rank and literal
extents on entry to the function or model method. Equal symbols in
parameter shapes must have equal extents within the same call.
Runtime matmul and tensor subscript errors report the Whisky source
location of the operation.

## Name the axes

<!-- run: 6 -->
```wky
import torch;

pub fn i32 main() {
    auto x = torch.tensor([[1.0, 2.0, 3.0]]);
    auto weights = torch.ones(3, 2);
    ein scores[b,c] = x[b,f] * weights[f,c];
    println("{scores[0][1].item()}");
    return 0;
}
```

The indices on the left survive. The feature index `f` disappears, so
we sum over it. Write `weights[c,f]` on the right if the weights are
stored one row per class instead. For attention, `ein score[b,h,i,j] =
q[b,h,i,d] * k[b,h,j,d];` sums over head depth. Group axes with `(h,d)`
when writing the output of a second equation to merge heads.

An axis name can have up to 63 characters. Reusing the same name
requires matching known dimensions across operands. If a mismatch
occurs further into a network, follow the shapes through the
[submodules and output heads](reference.md#which-head-did-we-call).

[Train a classifier](training.md) · [Models, layers and kernels](reference.md)
