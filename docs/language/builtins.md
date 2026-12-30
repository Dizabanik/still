# Names supplied by Still

[Whisky manual](../README.md) / [The language](../README.md#the-language)

Looking for `vec_push` in the [library index](../api/README.md)?
Still knows about some names before you import anything. For example,
the implementation of `std_vec_pop` checks for an empty vector before
calling the built-in `vec_pop`. Picking the wrong one changes what
happens on an empty vector.

## Storage and values

| Family | Forms |
| --- | --- |
| [Ownership](../ownership/reference.md) | `own(n)`, `heap(n)`, `try_own(n)`, `try_heap(n)`, `allocated(x)`, `move(x)`, `release(x)`, `drop(x)` |
| [Views](../ownership/views.md) | `read_ref(x)`, `read_view(x)`, `mut_view(x)`, `prefix(s)`, `with (mut x as y)` |
| [Vectors](../library/collections.md) | `vec_new()`, `vec_with_capacity(n)`, `vec_push(v,x)`, `vec_pop(v)`, `vec_len(v)`, `vec_capacity(v)`, `vec_empty(v)`, `vec_reserve(v,n)`, `vec_try_reserve(v,n)` |
| [Functions](../generics/functions.md) | `Fn(T) -> R` and `lambda<R(T)>` bounds, [`box_lambda<R(T)>`](../generics/boxes.md), [`callback<R, T>`](../interop/c.md#callbacks) |
| [Pipelines](../sequences/pipelines.md) | `\|>`, `map`, `keep`, `zip`, `fold`, `scan`, `all`, `any`, `map_reuse`, `par_fold` |
| [Iteration and reductions](../sequences/reference.md) | `enumerate`, `zip`, `try_zip`, `zip_shortest`, `sum`, `min`, `max`, `dot` |
| [Outcomes](errors.md) | `some(x)`, `none()`, `ok(x)`, `ok()`, `err(e)`, [`try(expr)` and `expr else (e) { ... }`](propagation.md) |
| [Layout](../interop/c.md) | `sizeof(T)`, `alignof(T)`, `offsetof(T, field)` |
| [Numeric](numbers.md) | `checked_add`, `checked_sub` and `checked_mul` trap on overflow. `wrap_` and `sat_` variants wrap and saturate. Saturating aliases include `qadd`, `qsub`, `qmul`. Explicit lossy conversions include `lossy_u8`. |

## Runtime operations

* `print` and `println` support [interpolation](printing.md).
  [`std.process`](../library/processes.md) supplies `arg_count`, `arg_at`
  and `exit`. [`std.io`](../library/streams.md) has C-string helpers.
  [`stdc`](../interop/libc.md) provides native declarations.
* [Concurrency](../concurrency/intro.md) includes `shared`, `atomic_shared`,
  `freeze`, `thread_send`, `request_cancel`, `cancel_check` and `task_cancelled`.
  Use [mutexes and atomics](../concurrency/checks.md) for `mutex_new`,
  `atomic_new`, `atomic_fence`, `atomic_is_lock_free<T>` and
  `atomic_always_lock_free<T>`. Low-level verification examples also
  use `lock_acquire`, `lock_release` and `linearize()`.
* [Vector intrinsics](../performance/vectors.md) and [Torch calls](../ml/operations.md)
  have dedicated lowering. Their availability depends on the target and
  runtime configuration.

The [attribute index](attributes.md) lists the promises you can attach
to these operations' callers.
