# Does changing the quantity leave the price alone?

[Whisky manual](../README.md) / [Writing safe programs](../README.md#writing-safe-programs)

In [the price level example](../ownership/mutable-views.md), the caller
can edit exactly one `u32`. There are two of them in a `Level`. What
would happen if `quantity` returned a reference to the wrong field?

We want a guarantee for **every** price, old quantity and replacement.
Here is the complete implementation in `level.wky`.

```wky
struct Level { u32 price; u32 size; }

pub fn mut ref<u32> quantity(mut Level level) from(level) {
    return mut level.size;
}

pub fn u32 replace_size(mut Level level, u32 value) {
    auto slot = quantity(mut level);
    *slot = value;
    return level.price;
}
```

## Read the extracted program

Adding `--emit-lean-model` to the usual safety check gives us a
second way to read the function.

```sh
wky check --emit-lean-model Level.lean level.wky
```

`Level.lean` contains pure Lean definitions translated from the
supported [MIR](../compiler/mir.md). Reading the generated file
doesn't require a Lean installation.

Near the end of `Level.lean`, the definition of `replace_size` in
`Whisky.Model` has result type
`WResult ((BitVec 32) × Level)`. On success we get both the price it
returned and the level it left behind. A `u32` becomes a `BitVec 32`,
so its width is part of the model.

How can `quantity` lend a writable field in a pure function? On success
it returns two things.

* The current size.
* A function that takes the final size and rebuilds the level.

This second function is called a **backward function**. Look for
`{ level with size := _ret' }` in the definition of `quantity`.
When `replace_size` writes through `slot`, its model applies the
backward function to `value`. It reads the price from the resulting
level. No pointer arithmetic appears in the theorem.

## State the property

The theorem belongs in `Proof.lean`. Still appends it to a fresh
extraction when checking the proof, so there's no `import Level`.

```lean
open Whisky.Model

theorem replace_preserves_price (price size value : BitVec 32) :
    replace_size (.mk price size) value =
      .ok (price, .mk price value) := by rfl
```

With `lean` on the path, `--verify-lean-model` checks the theorem
against the current Whisky definitions. These examples use Lean 4.37.0.

```sh
wky check --verify-lean-model Proof.lean level.wky
```

The first `lean-model-verified` line ends in `(checked)`. Here `rfl`
works because evaluating the definitions gives exactly the pair
on the right. Try changing
`return mut level.size;` to `return mut level.price;` in the Whisky
file. The borrow still has the right type. The theorem now fails.
Restoring `level.size` brings us back to the original model.

The cache key includes the model, proof text, MIR checker version and
Lean version. A matching receipt gives `(cache-hit)`. Adding
`--no-cache` repeats the check. The verifier rejects warnings,
proof holes, new axioms and shortcuts including `native_decide` and
`bv_decide`. It checks reported axiom dependencies against
`propext`, `Classical.choice` and `Quot.sound`.

## What happens to the other channel?

The `left` function from [the stereo example](../ownership/mutable-views.md#every-other-element)
borrows six samples and returns a view of three. How does the model
put them back in the right places?

Here `channel.wky` contains only `left`. The theorem in `AudioProof.lean`
examines both the three samples we read and all six after the write.

```lean
open Whisky.Model

theorem silence_left :
    (do
      let (samples, put) ← left #v[1, 2, 3, 4, 5, 6]
      let updated ← put [0, 0, 0]
      .ok (samples, updated)) =
    .ok ([1, 3, 5], #v[0, 2, 0, 4, 0, 6]) := by rfl
```

```sh
wky check --verify-lean-model AudioProof.lean channel.wky
```

`samples` contains the values we read. Applying `put` to three zeros
replaces positions 0, 2 and 4 and preserves the other three samples.
The resulting `Vector` still has length six. A replacement of the
wrong length gives an error. This theorem checks one concrete input.
The price theorem above quantified over all the fields.

## When Still asks for a proof

So far we've chosen what to prove about a function. Still can also
ask for a Lean proof while checking [induction](induction.md) or
nested recursion. This is called the **Lean fallback**.

Consider this lemma in `zero.wky`.

```wky
@induction(n)
proof fn void add_zero(u64 n)
    ensures n + 0 == n
{}
```

Ordinarily the built-in checker handles it. With
`wky check --lean-fallback=require zero.wky`, Still requests a Lean
theorem named `add_zero_spec`. If there's no proof, the command fails
and reports the paths of an extracted model and a `.proof.stub.lean`
file. The stub gives the statement to prove, with `sorry` in place of
the proof. Lean checks the completed theorem against the statement
Still derived from the Whisky declaration.

Here is the corresponding theorem in `zero.proof.lean`. The induction
checker treats the parameter as a nonnegative mathematical integer.

```lean
theorem add_zero_spec (n : Nat) : n + 0 = n := Nat.add_zero n
```

What if the Whisky declaration changes to `ensures n + 1 == n`?
The Lean theorem above still holds, but it no longer proves the claim
in `zero.wky`. Still rejects it. A `cache-hit` requires the same
statement and theorem name as well as the same model and proof.

For this source, Still looks first for an explicit `--verify-lean-model`
path, then `zero.proof.lean`, then `zero.lean` beside the source.
For a nested recursive executable function `f`, it requests
`f_terminates`. For a model that takes fuel, the theorem says that
for every input allowed by the contract there is enough fuel to
finish the call. Different inputs can require different amounts.

For a nested recursive integer specification, the stub asks for a
function satisfying the defining equations and a natural number that
decreases at each recursive call. In `f(f(n + 11))` both calls must
decrease relative to the original call. A proof about a proposed
closed form also has to establish that it satisfies those equations.

## What does the model represent?

| Whisky | What to look for in Lean |
| --- | --- |
| A checked operation | `WResult α` is `Except WError α`. Errors include overflow, division by zero, an out-of-bounds access and panic. |
| A typed failure | A returned `err` is part of the program result. The outer `WResult` can still be successful. |
| An array, slice or stride | Fixed arrays use `Vector`. Slices and strides use lists in traversal order. The backward function writes replacements into the selected positions. |
| A vector | The model tracks elements and capacity. Edits can use a range computed at runtime. |
| Nested borrows | Field and element updates rebuild the enclosing values. A branch can select which original argument an update reaches. |
| Recursive data | Supported generic enums become inductive types. Recursive owners describe subvalues. Mutually dependent types can be emitted together. |
| A boxed function or callback | For supported targets, constructors store the captures and a dispatcher selects the function body. |
| An atomic update | The value and the updated state for that execution. A proof about a single call leaves [ordering between threads](../concurrency/checks.md#when-the-flag-publishes-a-value) to separate checks. |
| A loop or recursive call | Look for a `fuel : Nat` argument. Exhausting it yields `.error .diverge`. Supported `@decreases` definitions can instead use Lean termination proofs. |

Exhausting ten units of fuel doesn't establish that the Whisky
program loops forever. Try increasing the bound or supplying a
[decreasing measure](loops.md#helping-inference).

The extractor works on the whole module. Operations such as
floating-point computations or unsafe foreign calls can prevent
extraction. The [model tests](../../scripts/test_lean_model.py)
compare selected evaluations with native executions. The proof covers
the stated property of the extracted definition. The translator and
native backend remain part of the [trusted implementation](../compiler/status.md).

If you already have a boundary specification and want to check a
candidate against a fixed statement, use a [Lean challenge](certificates.md#export-and-check-lean-obligations).
