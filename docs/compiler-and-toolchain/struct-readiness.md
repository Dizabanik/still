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
| Interfaces | Explicit conformance checks signature, effect and associated type requirements. Conditional impls and projections resolve at compile time, with an error on overlapping applicable implementations. |
| Resources | Affine external resource fields call a typed cleanup callback on scope exit, replacement, release, and typed errors. Moves transfer the obligation. |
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

An explicitly `@unsafe`/`unsafe fn` pointer receiver retains its raw-pointer
contract. Its caller establishes the preconditions inside an unsafe context.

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
samples, median/MAD, RSS, inputs, toolchain versions, and artifact hashes. The
result measures the whole process for this workload.

## Remaining language design and implementation scope

* Constraints currently apply to generic impls, with one interface bound per
  type parameter. Generic impls are instantiated on use. Specialization by
  priority, interface values with dynamic dispatch, and bounds on free
  functions remain open.
* A stable foreign ABI needs alignment and packing controls, aggregate calling
  convention rules, and C/C++ platform tests. The interoperability proposal
  remains deferred.
* Custom cleanup uses an affine `resource` field with a typed callback.
  General struct-level constructor and destructor hooks remain open.
* Current explicit parser limits are eight struct type parameters, sixteen
  tuple elements or enum payload fields, and thirty-two destructured bindings.
  Exceeding them produces a diagnostic, never silently discarded entries.
* Composite debug information, separate compilation, and public API/ABI
  compatibility still need broader coverage before a stability promise.
