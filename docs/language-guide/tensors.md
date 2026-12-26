# Tensors and models

A matrix product needs the number of columns on the left to equal the
number of rows on the right. With the optional LibTorch integration, a
Whisky program can put that shape information in the types. Still reports
a contradiction when it knows the dimensions involved. LibTorch performs
the computation and handles checks that depend on runtime information.

## Enable LibTorch

Configure the source build with `-DSTILL_WITH_TORCH=ON`. CMake looks for
a Torch installation, including the CMake prefix reported by `import torch`
in the configured Python interpreter. You can also supply LibTorch through
`CMAKE_PREFIX_PATH`. Look for the CMake message confirming the runtime was
enabled. `still --torch-ldflags` prints link options for code that links
Whisky tensor objects separately. Keep the matching LibTorch shared
libraries available at runtime.

On Linux, a CUDA build of Torch needs a matching CUDA toolkit to configure.
If the optional runtime cannot be configured, Still builds without it.
See `CMakeFiles/torch-probe.log` in the build directory for the reason.
`-DSTILL_WITH_TORCH=OFF` skips Torch discovery.

## Shapes at a call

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

The output has shape `[2, 4]`, and its first element is `3`. With
weights of shape `[5, 4]` in both the declaration and initializer, the
error appears at `input @ weights`.

```text
tensor matmul shape mismatch: inner dimensions 3 and 5 do not match
```

Only the outer dimensions survive a matrix product. The common inner
dimension is the number of terms in each output element.

A model often knows the feature width but accepts batches of different
sizes. In the model member signature
`tensor[B, 4] forward(tensor[B, 16] x)`, the repeated `B` relates the
input and output even when the batch size is unknown. Use a
shape tuple with `tensor[s]` when you already have the dimensions together.

Still rejects a call when the known argument shapes disagree with the
parameter shapes. For dynamic arguments, it checks rank and literal
extents on entry to the function or model method. Equal symbols in
parameter shapes must have equal extents within the same call.
Runtime matmul and tensor subscript errors report the Whisky source
location of the operation.

Use `ein` when an equation is easier to read by naming its axes. For
appropriate rank-two inputs, `ein scores[i,j] = query[i,d] * key[j,d];`
keeps the `i` and `j` axes and sums over `d`. The two operands must agree
on the size of `d`. [Shape and equation cases](../../scripts/test_pytorch.py)

## A model with a variable batch size

The `Projection` model has a linear layer with three inputs and two
outputs per item. Within a `model`, a method starts with its
result type and omits the `fn` keyword.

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

The block prints `8`. `infer (...)` scopes inference to a region of
the program and restores gradient mode on exit, including an early return.
For training, import `torch.optim`, create an optimizer such as
`optim.AdamW(net, lr: 0.003)`, and use `opt.step { loss_expression }`
or the explicit zero-grad, backward and step calls. Model `.save(...)`
and `.load(...)` support SafeTensors checkpoints. See the [training
example](../../scripts/test_pytorch.py) for dataset iteration and reloading
a checkpoint into a new instance.

## Differentiate a custom activation

An activation such as swish is naturally defined on a single number.
The `@kernel` annotation gives this scalar definition a lifted tensor call
and lets the tensor runtime differentiate supported operations.

```wky
import torch;

@kernel
fn f32 swish(f32 x) {
    return x * sigmoid(x);
}
```

The scalar function takes an ordinary `f32`. A tensor call applies it
elementwise and participates in backward computation. The kernel subset
restricts calls and control flow. The [differential fixtures](../../scripts/test_pytorch.py)
exercise the supported operations, model metadata, parameter and buffer
fields, model lists and dictionaries, inheritance, and scoped hooks.
