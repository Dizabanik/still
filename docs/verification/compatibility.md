# What happens to existing callers?

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

## Compare public specifications

Save [the two functions with the guard](intro.md#check-a-function-contract)
as `increment-base.wky`. Copy the file to `increment.wky`. In the copy,
tighten the precondition of `inc` to `x < 2147483646` and change the
caller's guard to `x >= 2147483646`.

The body proof still succeeds. Can a caller use the new specification
in every situation covered by the old one? Compare the two files with
`--anchor-base` to find out.

```sh
still --verify-contracts --check increment.wky
still --anchor-base increment-base.wky increment.wky
```

The anchor check exposes the dropped input `2147483646`. If that is the
intended change, describe it in an `increment.wdelta` file and pass it
with the anchor.

```text
function: inc;
drop_inputs: |x| x == 2147483646;
```

```sh
still --anchor-base increment-base.wky --delta-file increment.wdelta increment.wky
```

`--anchor-release` compares against a release as well. The delta
checker checks that the specified change agrees with the actual change in
both directions. Use `--spec-bind spec.wky` on implementation source
when the specification lives in a separate package.
[Spec and implementation manifests](../tools/projects.md#project-manifests)

Genesis can check whether a supported specification admits a unique
result, accounts for its excluded inputs, and rejects degenerate
implementations. For the original increment contract, the complete
excluded domain is the single overflow input. Here is that projection in
the `.wgen` sidecar format.

```text
function: inc;
excluded_inputs: |x| x == 2147483647;
```

```sh
still --check-genesis --genesis-file increment.wgen increment-base.wky
```

Review the excluded inputs and result obligations against what the API is
supposed to do. A passing shape check still leaves the implementation
proof to do. [Genesis fixtures](../../scripts/test_phase2.py) · [Delta fixtures](../../scripts/test_anti_gaming.py)

## Public enums

A library can break a caller without changing a single function
signature. Suppose the caller handles both errors in this interface.

```wky
pub enum ReadError { Empty, Truncated }
pub fn result<u8, ReadError> first([]u8 bytes) {
    if (bytes.len == 0) { return err(ReadError.Empty); }
    return ok(bytes[0]);
}
```

Save the original as `base.wky`. In `next.wky` add a third variant,
`BadChecksum`. Run `still --anchor-base base.wky next.wky`. The
existing exhaustive matches would miss a case, even if `first` never
returns the new error.

The comparison starts from the old API. It checks public enums and
enums exposed through parameters or results of public or `@boundary`
functions, even when the enum declaration itself omits `pub`. That
includes errors inside `result`, callback signatures and record fields.
It rejects removal of an enum, addition, removal or renaming of a
variant, and changes to a variant's tag, payload count, payload types
or [`@from` marker](../language/propagation.md). Reordering variants
can change their implicit tags. A `drop_inputs` clause doesn't authorize
a change to an enum.

## Effect changes

An anchor comparison can report a wider declared allowance or a wider
set of effects inferred through calls. For example, a formerly silent
operation that starts printing can produce a change from `none` to
`stdout`. Review both the [public bound](../language/effects.md) and
the implementation. A helper can widen the inferred set without
changing the caller's signature.

## Two easy mistakes

* A delta that excludes too **few** inputs hides a break. One that
  excludes too **many** would let a future change slip through. That's
  why the checker asks for equality.
* Comparing implementations with the same weak postcondition won't
  tell you whether the specification was adequate to begin with. Try
  a constant implementation, a boundary value and two different
  acceptable outputs. If the last case is intentional, document which
  outcomes are equivalent.

Changes to [compile-time arguments](../generics/values.md) can exclude
entire specializations. Use `drop_instances` for those. [Review a change](review.md)
