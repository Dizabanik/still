# What's in a model?

[Whisky manual](../README.md) / [Machine learning](../README.md#machine-learning)

Consider a layer that keeps a running mean of its inputs. We'd like to
restore that mean when loading a saved model. We wouldn't want the
optimizer to adjust it to reduce the loss. Here's how to express that
difference.

```wky
import torch;

model Center(u64 width = 3) {
    param scale = torch.ones(width);
    buffer mean = torch.zeros(width);
    cache last = torch.zeros(width);

    forward(x) {
        if (training) {
            last = x.mean(dim: 0);
            mean = mean * 0.9 + last * 0.1;
        }
        return (x - mean) * scale;
    }
}
```

| Field | Updated by optimizer | Saved | What to put there |
| --- | --- | --- | --- |
| `param` | Yes | Yes | Trainable weights. Don't assign a new tensor to the field in `forward`. |
| `buffer` | No | Yes | Running statistics and persistent masks |
| `cache` | No | No | Derived data you can recreate after loading |

Constructor parameters can include integer dimensions, floats, booleans
and byte strings. `Center()` uses the default. `Center(width: 8)` picks
a different size. `infer (net)` switches the named model to evaluation
for a scope. Check `training` before updating persistent statistics.

`wky check --contracts model.wky` checks the declarations alone.
With a `main`, `wky run --contracts model.wky` also executes the
[LibTorch program](tensors.md).

## Combining layers

```wky
import torch;
import torch.nn as nn;

model Classifier(u64 depth, u64 width) {
    stem = [nn.Linear(8, width), nn.ReLU(), nn.LayerNorm(width)];
    blocks = [for i in 0..depth: nn.Linear(width, width)];
    heads = { small: nn.Linear(width, 2), large: nn.Linear(width, 4) };

    forward(x) {
        x = stem(x);
        for (layer in blocks) { x = layer(x); }
        return heads.small(x);
    }
}
```

Call a sequence like a single layer. Iterate a module list yourself,
which also lets you skip a layer or reuse its output. A dictionary names
each alternative. These names and indices are part of checkpoint keys.

You can derive a model with `model Child(u64 n) : Base(4)`. Mark
replacement fields and methods `override`. Use `super.forward(x)` to
call a base method and `load_base(path)` to load base weights into a
derived model. Check the names and shapes of the layers you're keeping.

## Which head did we call?

A detector has two outputs. Each example gets three class scores
and four box coordinates. Both heads accept the same features. Can
we catch a call to the wrong one before we run a training batch?

The two heads in `detector.wky` share a sequence of layers.

```wky
import torch;
import torch.nn as nn;

model Classifier {
    trunk = [nn.Linear(4, 6), nn.ReLU(), nn.Linear(6, 8)];
    heads = { cls: nn.Linear(8, 3), box: nn.Linear(8, 4) };

    tensor[B, 3] forward(tensor[B, 4] x) {
        return heads.cls(trunk(x));
    }
}
```

Follow one row through `trunk`. The first linear layer turns four
features into six. ReLU preserves six and the last layer produces
eight. The named entry `heads.cls` in the module dictionary maps
eight to three. `B` can stay symbolic throughout.

Try `heads.box(trunk(x))`. The call accepts eight features, but
`wky check --contracts detector.wky` reports a mismatch at axis 1
on return. Now restore `cls` and
change the second linear layer to `nn.Linear(5, 8)`. This time the
mismatch is **inside** the sequence, where six features reach a layer
that expects five.

Still propagates known dimensions through supported submodules,
including sequential layers, named dictionary entries, embeddings,
convolutions and user models with a typed `forward`. It can check a
known output width even when a hidden width is a constructor parameter.
For dimensions only known at runtime, keep the
[input shape checks](tensors.md#leave-the-batch-size-open).

## Differentiating a scalar function

```wky
import torch;

@kernel
fn f32 swish(f32 x) {
    return x * sigmoid(x);
}
```

You can call `swish` on one `f32` or on a tensor. The lifted operation
has a backward implementation for the supported scalar expression.
Try it between two linear layers. Keep file operations, data-dependent
control flow and unrelated calls outside a kernel. The [kernel
tests](../../scripts/test_pytorch.py) compare gradients as well as outputs.

## Looking inside a pass

How can we inspect the gradient of an intermediate result without
changing the model? Register two hooks on the layer we care about.

<!-- run: 2 2 -->
```wky
import torch;
import torch.nn as nn;

model Project {
    layer = nn.Linear(3, 2);
    forward(x) { return layer(x); }
}

pub fn i32 main() {
    auto net = Project();
    auto feats = torch.zeros(0);
    auto grads = torch.zeros(0);
    hook after net.layer (x, out) { feats = out; }
    hook grad net.layer (g) { grads = g; }
    net(torch.ones(1, 3)).sum().backward();
    println("{feats.numel()} {grads.sum().item()}");
    return 0;
}
```

The first hook saves the output of the layer. The second saves the
gradient with respect to that output. We sum two scores, so each score
contributes a derivative of one. That's why we see `2 2` regardless of
the initial weights. Try replacing `sum()` with `mean()`.
A tensor gradient hook can also return a replacement gradient.
Hooks go away on scope exit. Run the backward pass inside the scope
and outside `infer` if you want to observe it.

## Device and precision

Use `default device = cpu, dtype = f32;` for a reproducible starting
configuration. Other device names include `cuda` and `mps`. Availability
depends on the linked Torch build and hardware. Use `.to(dtype: f64)`
for an explicit conversion. Tensor types also include `f16`, `bf16`,
`i8`, `u8`, `i16`, `i32`, `i64` and `bool`. Preserve integer labels and
boolean masks when changing the precision of the features.

The compiler can reject a known shape mismatch. LibTorch still handles
dynamic shapes, device and dtype compatibility, allocation and numerical
operations. A successful source proof doesn't establish the accuracy of
a prediction. Compare against known inputs and check for nonfinite
values when changing precision.

[Operation families](operations.md) · [Training and checkpoints](training.md)
