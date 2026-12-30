# What can this call do?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

The signature `fn i32 next(i32 n)` tells us the types going in and
coming out. Can a call print something? Can it allocate? A caller
might care about both, even if the answer is always `n + 1`.

<!-- reject: next calls trace -->
```wky
fn void trace(i32 n) { println("{n}"); }

@effects(none)
pub fn i32 next(i32 n) {
    trace(n);
    return n + 1;
}
```

`wky check` rejects this program. The relevant part of the message
is the path from the promise to the operation that broke it.

```text
function `next` declares @effects(none) but transitively performs undeclared effects (stdout)
  next calls trace
  trace calls __wky_print_i64
```

The last name is Still's printing helper. If output is part of the API,
`@effects(stdout)` admits it. If this function runs on a path that must
stay silent, move the print to the caller. Removing the print leaves a
separate question about overflow. [A first contract](../verification/intro.md)
deals with that.

## An upper bound

Still infers effects from the body, including calls and destructors.
An ordinary function with no annotation gets its effects from this
analysis. An explicit `@effects(...)` sets an upper bound even on a
private helper. A function may use fewer effects than it lists.
For a `@boundary` function, the default budget is empty.

For example, `@effects(io)` on `trace` would allow logging to either
stream. As long as its body only uses stdout, an ordinary Whisky caller
with `@effects(stdout)` can still call it. If the helper starts writing
to stderr as well, the caller's check fails.

## Effect names

| Name | Permission |
| --- | --- |
| `none`, `pure` | Empty set when used alone. Neither adds a permission to a list. |
| `alloc` | Heap allocation, including operations that may grow a vector |
| `stdout`, `stderr` | Output to the respective standard stream |
| `fs`, `net` | File system or network operations |
| `io` | Shorthand for `stdout, stderr, fs, net` |
| `clock`, `metrics` | Clock access or metrics reporting |
| `global` | Reading or writing mutable module globals, including through a helper |
| `sync` | Synchronization, including atomic operations. `concurrency` is a source alias. |
| `blocking` | Potential waits, including joining workers and waiting on an atomic |
| `syscall` | System calls |
| `ffi` | Foreign interface operations, including unbounded indirect calls and certain raw memory writes |

One operation can require several permissions. `io` alone does **not**
include allocation, blocking or system calls. A modeled file operation
may need both `fs` and `syscall`. Unknown effect names are errors.
In diagnostics `all` means the full set of tracked effects.

Still tracks `sync`, `blocking` and `syscall` separately. When comparing
a function's body with a declaration containing `sync`, Still permits
`syscall` implicitly unless `@no_syscall` is present. The inferred
system call effect still matters to [release policy](../verification/release.md).
A join can block even when both workers do nothing. See
[parallel calls](../concurrency/intro.md) and
[blocking under a lock](../concurrency/checks.md#blocking-under-a-lock).

## Can a pure function allocate?

Yes. The call to `own` is legal in a pure function. Here
`wky run --contracts answer.wky` prints `42`.
Why does `wky check answer.wky` reject the same program?
Allocation can fail, and `own` traps on failure.

<!-- run: 42 -->
```wky
const i32 BASE = 41;

pure fn i32 answer() {
    owner<i32> cell = own(1);
    *cell = BASE + 1;
    return *cell;
}

pub fn i32 main() {
    println("{answer()}");
    return 0;
}
```

An ordinary `pure fn` can allocate private scratch storage and
read constants. Change `const i32 BASE` to `i32 BASE` and the read
becomes a `global` effect, even if this program never changes `BASE`.

Replace `pure fn` with `@effects(none)` followed by `fn` and the
allocation itself is rejected. `@effects(pure)` also gives an empty
effect set. If all you need is to keep the allocator out of a call
path, `@noalloc` leaves the other effects open. [Proof and specification
functions](../verification/loops.md#naming-a-fact) have stricter rules
and cannot allocate or access module globals.

## Effects on interface methods

A caller using an interface needs a limit that every implementation
respects. Here a console is one possible sink. A second implementation
could discard the ticks and perform no I/O at all.

<!-- run: 101 -->
```wky
interface Sink {
    @effects(io)
    fn void send(self, u64 ticks);
}

struct Console {}
impl Console : Sink {
    @effects(stdout)
    fn void send(self, u64 ticks) { println("{ticks}"); }
}

pub fn i32 main() {
    Console out = Console {};
    out.send(101);
    return 0;
}
```

The implementation can narrow the interface's allowance. An explicit
wider declaration fails method matching. Omitting the method annotation
still leaves the body subject to the interface's limit. In this example,
changing the interface to `@effects(none)` and removing `@effects(stdout)`
from the implementation exposes the print.

## When Still cannot see the body

Still assumes an ordinary unannotated foreign function can perform
**all** effects. An explicit bound on an extern is a claim about code
outside Whisky. Only declare it after checking the native implementation.
A standalone `@noalloc` on an extern excludes allocation and leaves the
remaining effects possible.

```wky
@effects(none)
extern "c" fn i32 native_score(i32 x);

@effects(none)
pub fn i32 score(i32 x) {
    i32 value = 0;
    unsafe { value = native_score(x); }
    return value;
}
```

The declaration gives `wky check --contracts score.wky` enough
information to check the effects. Linking needs the native definition.
The effect annotation doesn't establish memory safety,
trap freedom or a particular answer. [Native boundaries](../interop/c.md)
describe the other obligations.

For a [generic function argument](../generics/functions.md), Still
can follow the call into the supplied function. Write
`where F: @effects(none) lambda<bool(i32)>` to restrict every
implementation of a price test. This also covers [named functions](../generics/functions.md#passing-a-named-function).
For a [boxed function](../generics/boxes.md#which-part-allocates)
or [callback](../interop/c.md#callbacks), put the bound on the type.
An effect limit on a box governs the call. Creating the box can itself
allocate.
