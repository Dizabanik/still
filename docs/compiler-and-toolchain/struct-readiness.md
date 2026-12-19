# Struct and impl readiness

The original struct/impl audit exposed 19 failing requirements. Those cases
now pass and run in CI. The table below describes the contracts the suite
checks. A stable struct ABI still needs separate design and validation.

## Reproduce the checks

```sh
python3 scripts/audit_structs.py --still build-cmake/still --json build-cmake/struct-readiness.json
ctest --test-dir build-cmake --output-on-failure
```

`tests/struct-readiness.json` contains independent programs, each checked at
O0, O2, and O3 with bounds checking enabled. CTest runs this checklist as
`structs-and-impls`. Run cases require independently specified output. Invalid
programs must fail with the requested diagnostic. Crashes, timeouts, unexpected
stderr, and wrong output fail. There are no expected-failure exemptions.
Reports record compiler and checklist hashes.

Additional fixtures under `tests/structs/` exercise reentrant invalidation,
argument evaluation, owned temporaries, moving owned fields, returning checked
views, pin counts, and index reads or writes during invalidation. The sanitized
`compiler-arena` test verifies alignment,
zero initialization, pointer stability while growing, cleanup, and overflow.

## Implemented contracts

| Area | Behavior |
| --- | --- |
| Declarations | Function and method signatures precede body analysis and emission. Impl blocks may precede their structs. Duplicate types, fields, parameter names, signatures, and associated constants are errors. |
| Layout | By-value struct/enum/array/result/option cycles are rejected before LLVM layout. Recursive pointers remain valid. Named structs retain nominal identity. |
| Initialization | Named/positional fields, defaults, and one spread base are supported. Initialization and destructuring respect privacy. A foreign spread can preserve hidden fields but cannot explicitly replace them. |
| Embedding | Only `Inner;` promotes members. `Inner member;` remains ordinary composition. Direct members win; otherwise minimum depth wins, and equal-depth alternatives require qualification. Privacy is checked along the complete path. |
| Overloads | Complete receiver and argument types select a method. The selected declaration supplies named parameters, return type, and visibility. Index methods use overload and visibility checks, and compound assignment evaluates its receiver and index once. |
| Generics | Struct/impl specialization preserves field defaults, visibility, embedding, and associated constants. Symbolic applications in fields and method signatures specialize recursively. Template declarations and concrete value layouts receive separate checks. |
| Interfaces | Explicit conformance checks signatures, effects and associated types. Static dispatch supports multiple bounds, generic functions and strictly more constrained inherent specializations. Dynamic dispatch supports owning boxes and copyable views over checked storage. |
| Lifecycle | Named constructors, single struct destructors, and external resource callbacks integrate with affine moves, replacement, typed errors, scope exit and managed array shrink. |
| C layout | Natural and packed layouts, opaque C handles, typed callbacks, and size, alignment and offset queries. CTest exercises pointer and by-value calls between Whisky and native code, including generated headers and bindings. |
| Receivers | `self` passes a value; ordinary `self*` borrows a live value for the call. Explicit `ref<Point> self` supports `view.change(...)` and associated-call spelling. Const inline storage cannot bind a mutating receiver. |
| Capacity | Struct fields, declaration/signature/impl registries, template registries and instance lists grow. Stress cases cover 180 structs, 620 signatures, 320 methods, 70 templates and 96 instances. Generated names and embedding paths are not truncated into fixed buffers. |

The initial 2026-10-06 audit had 48 passing and 57 failing optimization-level
cases. All original 105 cases now pass; subsequent cases extend that coverage.

## Borrowed `self*`

```wky
struct Counter { i32 value; }
impl Counter {
    fn void add(self*, i32 amount) { self.value += amount; }
}
fn main() {
    Counter local = {};
    local.add(7);
    owner<Counter> items = own(1);
    items[0].add(11);
    println("{local.value} {items[0].value}");
    return 0;
}
```

The receiver expression is evaluated once and bound by address. A temporary
remains alive for the call and is cleaned up afterward. Borrowed addresses
cannot escape through a return, a stored pointer, or a retaining callee. This
contract is verified on generated LLVM instructions, including forwarded calls.
A borrow addresses one value. Arbitrary pointer indexing still needs an unsafe
context. Checked references returned from owned fields carry an independent
descriptor identity. A borrowed pointer binding can hold another borrow of the
same pointee type. Taking the address of the binding itself is a compile error.

Managed receivers are validated and pinned across calls that may invalidate
storage, including later argument evaluation. Reentrant release fails before
freeing the payload. Scalar leaf bodies proven to preserve storage avoid the
pin. Stack receivers need no descriptor
or pin. Mutable aliases are allowed and receive no inferred LLVM `noalias`.
Coroutines must use a checked reference rather than suspend a `self*` borrow.

An `unsafe fn` can preserve the borrowed receiver contract with
`@borrow self*`. Use `@borrow Counter* other` to apply the same rules to a
named parameter. A plain `self*` on an `unsafe fn` uses the raw-pointer
contract.

## Performance verification

```sh
python3 scripts/bench_semantics.py --still build-cmake/still --workload struct_methods --rounds 50000000 --samples 9 --warmups 2 --json build-cmake/struct-methods-benchmark.json
```

This compares a mutating method over a nested generic struct in checked storage with an equal-policy
C implementation using the same descriptor runtime. A closed-form Python model
checks partial sums and final state independently of both programs. Untimed
instrumented runs require equal allocation/free/live/peak/check counters and
zero pins for the leaf method. Boundary runs cover O0/O2/O3 and a separate C
ASan/UBSan build. Timed runs exclude counters and sanitizers and retain raw
samples, mean, median/MAD, RSS, inputs, toolchain versions, and artifact hashes. The
result measures the whole process for this workload. At O2 and O3, Still
reuses lifetime validation in loops whose body, condition, and step are proven
to preserve descriptor storage. Invalid or out-of-range accesses take the
ordinary checked path at the source access. Instrumentation counts the
original checks. The C benchmark uses the same descriptor runtime.

Use `--workload interface_views` for alternating dispatch through two
different concrete record types. The C twin uses the same dispatch table
shape and descriptor runtime. Both perform one pin per call and allocate
two records at startup. The oracle verifies the two accumulators and the
sum of their partial results.

## Remaining language design and implementation scope

* Dynamic interfaces require safe, non-coroutine `self*` methods. Callers
  give associated types in the dynamic type. Stack views cover mutable
  struct bindings (locals, parameters, globals, `match`, `dregs`, and
  `select` bindings), subobjects via `.field` and fixed-array `[i]`,
  and lifecycle- or owner-bearing values, as well as `owner<T>`/`ref<T>`
  elements and subobjects.
* C++ class bindings support owning returns and call-scoped reference arguments
  for selected classes. Returned references, class parameters by value,
  C++ virtual overrides in Whisky, native unions, and bit-fields remain open.
* Current explicit parser limits are eight struct type parameters, sixteen
  tuple elements or enum payload fields, and thirty-two destructured bindings.
  Exceeding them produces a diagnostic, never silently discarded entries.
* Structs (including destructor active flags), fixed arrays, recursive
  pointers, enums, `option<T>`, `result<T, E>`, slices, callbacks,
  channels, sets, dynamic interfaces, managed descriptors, locals, and
  parameters have DWARF metadata. Separate compilation and broader ABI
  stability remain open.

## Layout contract: `@c_layout` vs ordinary Whisky types

Only `@c_layout` records (and `@c_abi` functions) expose a public binary
layout contract:

* **Guaranteed for `@c_layout`**: declaration field order; target C natural
  alignment (or 1-byte alignment with `@packed`); `sizeof`, `alignof`, and
  `offsetof` matching the host C target; allowed fields restricted to named
  C scalars (`bool`, `char`, `i8..i64`, `u8..u64`, `f32`, `f64`), raw C
  pointers, supported `callback<...>` pointers, positive-length fixed
  arrays of `@c_layout` elements, and nested complete `@c_layout` records;
  no field defaults, embedding, destructors, or managed descriptors. Opaque
  `@c_layout` forward declarations may only be passed, returned, or stored
  by pointer.
* **Not yet part of `@c_layout`**: unions, bit-fields, C enum
  representations, flexible array members, and nondefault calling conventions.
* **Ordinary Whisky layouts may evolve**: ordinary structs, tuples, enums,
  `option<T>`, `result<T, E>`, `[]T` slices, `set`, `chan<T>`, `dyn<I>`,
  `view<I>`, destructor active bytes, and managed descriptors (`owner<T>`,
  `ref<T>`, `arena`, `handle`, `resource`) carry no stable foreign ABI. The
  compiler may reorder fields, change tag widths, or reshape internal
  metadata across releases. Extern declarations reject managed
  representations, and DWARF output describes whichever concrete layout the
  current compiler emits.
