# Finding a Torch operation

[Whisky manual](../README.md) / [Machine learning](../README.md#machine-learning)

`import torch;` enables the tensor surface. The names below are Whisky
bindings. A Python PyTorch call can have additional overloads or keyword
arguments. Put the arguments you depend on in a small test before
porting the rest of a model.

## Tensor expressions

| Task | Starting points |
| --- | --- |
| Construct | `torch.tensor([[1.0, 2.0]])`, `zeros`, `ones`, `empty`, `full`, `arange`, `linspace`, `eye`, `zeros_like`, `ones_like` |
| Sample | `manual_seed`, `rand`, `randn`, `randint`, `randperm`, `multinomial`, `bernoulli`, `poisson` |
| Inspect | `x.ndim`, `x.dtype`, `x.numel()`, `x.requires_grad`, `x.grad`, `item()`, `item_i64()` |
| Change shape | `reshape`, `view`, `transpose`, `permute`, `unsqueeze`, `squeeze`, `flatten`, `cat`, `stack` |
| Reduce | `sum`, `mean`, `prod`, `argmax`, `any`, `all`, `count_nonzero`. Supply `dim:` and, where supported, `keepdim: true`. |
| Compare | Elementwise comparisons, `equal`, `allclose`, `isnan`, `isinf`, `isfinite` |
| Multiply | `@`, `matmul`, `mm`, `bmm`, `dot`, `outer`, `addmm`, `einsum`, [indexed equations](tensors.md#name-the-axes) |
| Linear algebra | `torch.linalg` includes determinant, inverse, pseudoinverse, Cholesky, rank, norms and solve operations |
| Frequency domain | `torch.fft` includes forward and inverse transforms, real transforms, 2D variants, frequencies and shifts |

Use `item()` on a single element. Pulling individual scalars to the host
inside a device loop can force synchronization. Keep reductions on the
device until you need to inspect a value. Methods such as `copy_`,
`add_` and `zero_` mutate their receiver. Take particular care with
values a backward pass still needs.

## Neural networks

Import `torch.nn as nn` for stateful modules and `torch.nn.functional as F`
for calls such as `F.relu(x)`. For example, `nn.Linear(8, 2)` owns
weights. `F.linear` takes them as arguments.

| Family | Modules and operations |
| --- | --- |
| Dense and sparse inputs | Linear, Bilinear, Embedding, EmbeddingBag, one-hot encoding |
| Spatial | Conv and ConvTranspose in 1D, 2D and 3D, max/average and adaptive pooling, padding, interpolation, unfold/fold, pixel shuffle |
| Normalization | BatchNorm, InstanceNorm, GroupNorm, LayerNorm, RMSNorm |
| Activations | ReLU, GELU, SiLU, Mish, ELU, PReLU, Tanh, Sigmoid, Softplus, Softmax, LogSoftmax |
| Regularization | Dropout, spatial dropout, AlphaDropout. Compare training and inference on identical input. |
| Sequences | RNN, GRU, LSTM and their cells, MultiheadAttention, scaled dot-product attention, Transformer encoder and decoder layers |
| Losses | `cross_entropy`, `nll_loss`, `mse_loss`, `l1_loss`, `smooth_l1_loss`, `huber_loss`, `bce_with_logits`, `kl_div`, `ctc_loss` |

## Updating weights

`torch.optim` includes SGD, Adam, AdamW, Adagrad, RMSprop and LBFGS.
Inspect or change the learning rate with `get_lr()` and `set_lr(rate)`.
In `torch.optim.lr_scheduler`, StepLR, MultiStepLR, ExponentialLR,
CosineAnnealingLR and LinearLR advance on `step()`. Pass a metric to
`ReduceLROnPlateau.step(metric)`.

For scaled gradients import `torch.amp as amp`. Given a scaler created
with `amp.GradScaler(...)`, clear gradients, call `scaler.scale(loss).backward()`,
then `scaler.unscale_(opt)` before inspecting or clipping gradients.
Finish with `scaler.step(opt)` and `scaler.update()`. A nonfinite
gradient can cause a skipped update and a smaller scale.

For exact call forms, the [layer and operator comparisons](../../scripts/test_pytorch_full.py)
include concrete input shapes and expected results from Python. The
compiler dispatches [core](../../src/mir/mir_build/torch_build.c)
and [additional operations](../../src/mir/mir_build/torch_build_full.c)
separately.
