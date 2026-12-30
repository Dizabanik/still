# Train, save and reload a classifier

[Whisky manual](../README.md) / [Machine learning](../README.md#machine-learning)

We'll teach a two-output layer to classify four rows. With so little
data we can put the entire training set in the program. This makes a
useful test of a training loop. It tells us nothing about generalization.

Running `wky run --contracts train.wky` writes `tiny.safetensors`
in the working directory. A scratch directory keeps this checkpoint
separate from any trained models you want to keep.

<!-- run: 1\nfalse\ntrue -->
```wky
import torch;
import torch.nn as nn;
import torch.nn.functional as F;
import torch.optim as optim;

default device = cpu, dtype = f32;

model Tiny {
    fc = nn.Linear(3, 2);
    tensor[B, 2] forward(tensor[B, 3] x) {
        return fc(x);
    }
}

pub fn i32 main() {
    torch.manual_seed(7);
    auto x = torch.tensor([[1.0, 0.0, 0.0], [2.0, 0.0, 0.0],
                           [0.0, 1.0, 0.0], [0.0, 2.0, 0.0]]);
    auto y = torch.tensor([0, 0, 1, 1]);
    auto net = Tiny();
    auto opt = optim.AdamW(net, lr: 0.05);
    for (step in 0..40) {
        auto loss = opt.step { F.cross_entropy(net(x), y) };
    }
    net.save("tiny.safetensors");
    auto restored = Tiny();
    restored.load("tiny.safetensors");
    infer (net, restored) {
        println("{net(x).allclose(restored(x))}");
        println("{torch.is_grad_enabled()}");
    }
    println("{torch.is_grad_enabled()}");
    return 0;
}
```

The three answers should be `1` (the tensors agree), `false` and `true`. The first is a
check on the **round trip**. If we'd compared just the predicted class,
a fairly large change in a score could have gone unnoticed. The other
two tell us that `infer` disables gradient recording and restores the
previous setting when we leave. This also works on an early return.

## Did it actually learn?

A model with random weights would pass our round-trip test too. Print
`loss.item()` inside the loop at steps 0 and 39. With these rows, loss
should fall. Try giving two identical rows different labels and see what
happens. Shapes can't catch that mistake.

`F.cross_entropy` takes the two raw scores for each row and one integer
class index per row. Leave off the softmax. To inspect gradients or
change them before the update, replace the step block with the following
statements inside the loop.

<!-- fragment -->
```wky
opt.zero_grad();
auto loss = F.cross_entropy(net(x), y);
loss.backward();
opt.step();
```

## Bring in a dataset from Python

With PyTorch and the Python `safetensors` package installed, write
features under `x` and class indices under `y`.

```python
import torch
from safetensors.torch import save_file

x = torch.randn(256, 3)
y = (x[:, 0] > x[:, 1]).long()
save_file({"x": x, "y": y}, "rows.safetensors")
```

Remove the definitions of `x` and `y` from `main`. Keep `net` and `opt`.
Replace the `for (step in 0..40)` loop with this code, leaving the
checkpoint and reload test in place.

<!-- fragment -->
```wky
auto data = torch.load_data("rows.safetensors", batch: 32, shuffle: true);
for (epoch in 0..8) {
    for (features, labels in data) {
        auto loss = opt.step { F.cross_entropy(net(features), labels) };
    }
}
auto x = torch.ones(4, 3);
```

The last line supplies a probe for the reload check. To read our trained
layer back in the same Python session, use the field name from `Tiny`.

```python
from safetensors.torch import load_file
import torch.nn.functional as F

state = load_file("tiny.safetensors")
scores = F.linear(x, state["fc.weight"], state["fc.bias"])
assert scores.shape == (256, 2)
```

Keep the architecture and preprocessing with the checkpoint. Recreating
a model with the same shapes and a different feature order can silently
change every prediction. [Model state, hooks and custom activations](reference.md)
