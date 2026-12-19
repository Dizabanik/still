# C and C++ interoperability

## What exists today

Whisky uses `extern "c"` for C imports and `@c_abi pub` for exports. Clang
lowers supported fixed signatures, including plain structs, unions, and
aligned/packed records, to the native ABI.
`still-import-header` generates selected C declarations (functions, records,
and enums) and bindings for global C-linkage functions from C++ headers. Use
`--emit-c-header` to emit a C/C++-compatible header for exports, and
`--emit-cpp-header` to add a `namespace wky` C++17 convenience facade. The
driver supports `-c -o`, `--shared -o`, `--static-library -o`, and
`--link-object`.

Use `@c_layout pub struct Context;` for a native record whose definition is
private to the library. You can pass, return, and store a `Context*`. Layout
queries, pointer arithmetic and operations that access a `Context` value
require a complete definition. The importer recognizes C forward declarations
and their typedefs, and generated C headers preserve the forward declaration.

### Unions, bit-fields, enums, and aligned records

- **Unions (`@c_layout @c_union`)**: Imported from C unions using Clang's
  target size and alignment. Member access and generated `get_<m>`/`set_<m>`
  accessors require `unsafe` because active-member tracking is not enforced;
  safe untagged union access is rejected. `offsetof(U, m)` is `0`.
  Generated C/C++ headers emit the real `union` declaration so Clang lowers
  by-value register classification accurately.
- **Bit-fields**: Structs containing bit-fields (or field-level `aligned(N)`)
  are imported using Clang's target layout (`-fdump-record-layouts-simple`) as
  byte-array storage with exact size and `@align(A)`. Generated safe getters
  and setters perform endian-aware masked reads and writes with sign extension
  for signed fields and preserve neighboring bits across byte boundaries.
  Non-scalar ordinary fields in the same struct expose `unsafe` accessors.
- **Enums (`--enum NAME`)**: Named C/C++ enums and typedef'd anonymous enums
  are imported as `pub alias Name = <int>;` plus `pub const Name CONST = val;`,
  using Clang's fixed underlying type or target size/signedness probe.
- **Packed and aligned records (`@packed`, `@align(N)`)**: `@align(N)` enforces
  power-of-two alignment (`1..4096`) on locals, globals, ABI adapter allocas,
  and nested `@c_layout` structs (inserting explicit LLVM padding when a field
  requires alignment exceeding LLVM's natural ABI alignment).
- **Rejections**: Flexible array members, opaque C unions, nondefault calling
  conventions (e.g., `preserve_most`, `stdcall`, `fastcall`, `regparm`,
  `swiftcall`), and variadic callbacks are rejected by the importer until
  explicit contracts cover them.

### C function pointers

`callback<R, A, B>` is a native function pointer returning `R` and taking
`A` and `B`. Use `callback<R>` for a function with no arguments.

```wky
extern "c" fn i32 run_job(callback<i32, i32> function, i32 input);

@c_abi pub fn i32 increment(i32 input) {
    return input + 1;
}

fn main() {
    callback<i32, i32> function = &increment;
    unsafe {
        return run_job(function, 41) == function(41) ? 0 : 1;
    }
}
```

Callbacks can appear in arguments, returns, and C-layout record fields.
The header importer recognizes fixed C function-pointer types, and exported
headers include the corresponding typedefs. A callback invocation requires
`unsafe` and traps on null before the native call. Foreign calls can retain
pointer arguments, so Still rejects passing an address backed by a local
Whisky stack slot through a callback. Callback signatures support `void` (returns only), all C scalars (`bool`,
`char`, `i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`),
C pointers, nested callbacks, and complete `@c_layout` structs and unions by
value. `void`, 32/64-bit scalars, and C pointers take the direct zero-adapter
call path. Narrow scalars, nested callbacks, and `@c_layout` records by value
route through a compiler-internal Clang-lowered adapter and typed trampoline so
calling conventions, extension attributes, and escape checks match the native
ABI.

**Separate contracts not covered by plain `callback<...>`:**
- **Variadic callbacks**: `callback<...>` requires a fixed arity (`<= 16`).
  Variadic C function pointers require a fixed-signature C shim wrapper.
- **Asynchronously retained callbacks**: A registered callback and its context
  pointer may outlive the registration call. The caller must keep the context
  storage alive (e.g., global, heap `owner`/`resource`, or pinned stable
  storage), guarantee thread compatibility, and call an explicit unregister
  function before destroying or reclaiming the context.

### Buffers and callback-context ownership

Foreign raw pointers remain `unsafe` because headers do not encode ownership,
bounds, nullability, retention, or allocator identity:
- **Ownership & matching deallocation**: Memory returned by C (`malloc` or a
  library allocator) must be released by the matching C deallocator (wrapped via
  `adopt_resource` so scope exit and error returns free exactly once), never by
  Whisky's allocator.
- **Extent & nullability**: Carry explicit length alongside the data pointer
  (e.g., `{ uint8_t *data; size_t len; }`), treat `len == 0` with `data == NULL`
  as empty, and validate `data != NULL` whenever `len > 0` before indexing or
  passing to native code.
- **Retention**: Assume an unregistered foreign API may retain any raw pointer
  passed to it; Still therefore rejects local Whisky stack addresses passed
  through callbacks (including adapted callback trampolines).

`scripts/bench_callback.py` compares Whisky and C loops calling the same
separately compiled callback at `-O3`. Both runs are checked against a
closed-form result. The timed Whisky variant includes the null-check contract.

### C++ classes

Select a fully qualified class from its C++ header. The importer generates a
Whisky binding and an object compiled by Clang against the real C++ definition.

```sh
still-import-header counter.hpp --class metrics::Counter \
  --cpp-object counter-bindings.o -o counter.wky
still --link-c++ --link-object counter-bindings.o --link-object counter.o app.wky
```

```wky
import "counter.wky";

fn main() {
    Counter counter = Counter.create(12);
    counter.add(5);
    println("{counter.total()}");
    return 0;
}
```

The class value owns one native heap object. `move` transfers that ownership,
and scope exit or `release` invokes the C++ destructor exactly once. The
supported surface includes public constructors, static methods, and instance
methods. Overloads match the Whisky argument types. Clang chooses the
corresponding C++ method and handles virtual dispatch and calls unambiguous
methods inherited through public bases.
Use `--class metrics::Counter=AppCounter` to give the binding a
different Whisky name. The generated source lists omitted member signatures.
Select a concrete class template instance with
`--class 'metrics::Box<int>=IntBox'`. Clang resolves and instantiates the
specialization, and the same scalar signature rules apply to its members.

When a method returns a selected class by value, Whisky receives a new owning
value. The native adapter constructs the result directly into its heap
allocation using C++17 copy elision. Classes with private constructors can be
bound through a selected factory that returns them by value. A parameter
declared as `T&` or `const T&` can accept a Whisky variable of the selected class. The adapter
pins that object's resource for the call. Call these methods inside
`unsafe`, where the caller must ensure the C++ method does not retain the
reference beyond the object's lifetime. Returned C++ references still require
an explicit wrapper with a lifetime contract.

The generated signatures use `@borrow T* value` to accept a struct variable by
address. Still verifies that the address of the Whisky struct itself cannot
escape. The native resource lives separately from that struct.

### Returned references, by-value parameters, free functions, and overrides

- **Returned references (`T&` / `const T&`)**: Selected classes that own or
  supply returned references carry a private heap `owner<u64> ref_epoch`
  (initialized to `1`). Returned `<Alias>Ref` (mutable) and
  `Const<Alias>Ref` (const-only methods) store a private raw pointer, a
  checked `ref<u64>` to the owning object's epoch, and the captured epoch
  value. Destroying or move-replacing the owner invalidates the checked
  `ref<u64>` (trapping in the memory runtime); calling any non-const method on
  the owner increments `ref_epoch` (trapping prior subobject references with
  `"Whisky: trap: stale C++ reference"`). Const methods do not bump the epoch.
  Static and free functions returning a reference match the returned address
  against reference arguments via `std::addressof` and attach the matching
  argument's epoch (trapping if untracked).
- **Class parameters by value**: Selected classes accepted by value require an
  explicit `move(x)` ownership transfer in Whisky. Clang `std::is_move_constructible_v`
  and `std::is_copy_constructible_v` probes determine exact C++17 accessibility
  and deletedness: move-constructible types invoke `std::move(*raw)`, copy-only
  types invoke `*raw`, and immovable types omit by-value signatures with a
  comment. Publicly copy-constructible classes also expose `copy(self*)`.
  Moved-from/copied-from husks are destroyed on wrapper exit even if a C++
  constructor or method throws; exceptions remain inside the native adapters.
- **Free functions, overload sets, and concrete template members**:
  `--cpp-function QUALIFIED[=NAME]` binds non-`extern "C"` C++ free functions
  and overload sets (including concrete template functions such as
  `ns::triple<int>=triple_int`). `--cpp-member CLASS::METHOD<ARGS>=NAME`
  instantiates and binds concrete member function templates via Clang.
- **Build metadata (`--metadata PATH`)**: Writes JSON recording the generator
  version, compiler path and version, target triple, language, standard,
  header path, include directories, defines, `--cpp-errors` policy, and
  selected classes/members/functions.
- **C++ facades and virtual overrides**: `--emit-cpp-header` emits a C++17
  `namespace wky` facade wrapping `@c_abi` exports as `inline ... noexcept`
  functions and `using` aliases for exported `@c_layout` records. Virtual
  overrides from C++ into Whisky use an explicit C++ subclass shim holding a
  `@c_abi` callback and context pointer with an explicit `unregister()` guard
  to prevent dangling callbacks after Whisky state ends.
- **Stack storage and integrated imports**: Arbitrary non-trivially-relocatable
  C++ classes remain heap-owned through `resource` because Whisky moves
  structs bitwise rather than running C++ move constructors; inline native
  stack storage requires pinned immovable locals or trivially relocatable
  lowering. Integrated `import c` / `import cpp` syntax depends on Section 4
  build dependency tracking and cache invalidation.

The default exception policy terminates at the C++ boundary. Use
`--cpp-errors result` to make constructors and methods return
`result<T, i32>`. Error code `1` denotes `std::bad_alloc` and `2` denotes
another C++ exception. Destruction retains the terminating policy. Use
`--clang` to select the same Clang toolchain that built the C++ library, with
matching headers and ABI settings. Apple Clang and upstream Clang can use
different calling conventions for the same class return.

Use `--cpp-bitcode counter-bindings.bc` and
`--link-bitcode counter-bindings.bc` to make the adapters available to Still's
LLVM optimization passes. Use matching LLVM/Clang 21 bitcode.

Measure the class boundary with `python3 scripts/bench_cpp.py`. The two Whisky
builds and the native C++ build call the same separately compiled method and
create the same C++ object. Whisky also validates and pins the resource. The
runner checks a closed-form result, interleaves whole-process samples, and can
write raw timings and artifact hashes with `--json`. Use `--class-exchange`
to benchmark a class returned by value and passed by reference on each call.
An untimed build verifies that every call pins both native objects.

The examples and sequence below describe the planned expansion, including inline
header imports, stack-resident native objects and more general template APIs.

## Intended experience

Import a header and use its declarations without maintaining a second signature
list. Keep the foreign API in an explicit namespace.

```c
/* geometry.h */
typedef struct Point {
    double x;
    double y;
} Point;

double point_length(const Point *point);
```

```wky
// Proposed syntax, not supported yet.
import c "geometry.h" as C;

fn f64 measure() {
    C.Point point = {x: 3.0, y: 4.0};
    return C.point_length(&point);
}
```

Calling an unverified pointer-taking function requires a foreign/unsafe context
or a checked binding contract. This example shows name and type mapping; it
does not establish such a contract. Importing a header does not establish that
the function keeps no pointers or obeys their bounds.

For C++, import the existing header and retain its namespaces, classes, methods,
and overloads:

```cpp
// geometry.hpp
namespace geometry {
class Vec2 {
public:
    Vec2(double x, double y) noexcept;
    double length() const noexcept;
private:
    double x_;
    double y_;
};
}
```

```wky
// Proposed syntax, not supported yet.
import cpp "geometry.hpp" as cpp;

fn f64 measure() {
    cpp.geometry.Vec2 point = cpp.geometry.Vec2(3.0, 4.0);
    return point.length();
}
```

The imported class keeps its C++ representation. Construction, copying, moving,
and destruction follow its actual C++ rules; an automatic object receives its
destructor at scope exit. No heap allocation is required simply to cross a
language boundary. A later template import could allow
`cpp.std.vector<i32> values;`, with Clang selecting and instantiating the real C++
specialization. Its iterator and element invalidation rules still apply.

Export Whisky functions explicitly:

```wky
// math.wky; proposed export syntax.
export "c" fn i32 wky_math_add(i32 a, i32 b) {
    return a + b;
}
```

```c
/* C caller; header generated by still. */
#include "math.h"

int main(void) {
    return wky_math_add(20, 22) == 42 ? 0 : 1;
}
```

The same header must be valid in C++ and wrap declarations in `extern "C"`.
A generated C++ convenience header can additionally expose names such as
`wky::math::add(20, 22)` and RAII classes for explicit opaque-handle APIs.
Whisky's managed `owner<T>` and `ref<T>` layouts are not exported as raw C/C++
structs. Foreign code uses declared operations on opaque handles, or an explicit
borrowed-buffer interface with length and retention contracts.

Tentative build commands:

```sh
still -c math.wky -o build-cmake/math.o \
  --emit-c-header build-cmake/math.h \
  --emit-cpp-header build-cmake/math.hpp
clang++ main.cpp build-cmake/math.o -Ibuild-cmake -o build-cmake/app
```

The driver will also accept C/C++ sources, existing objects, archives, `-I`,
`-D`, `-L`, and `-l`, and offer static/shared library output. Required system and
Whisky runtime link inputs must be supplied through generated build metadata or
a CMake target. The simple command above illustrates an export that needs no
managed runtime. Conventional object output requires migrating current `-c`
users and providing explicit bitcode/IR output options.

## Implementation sequence

1. **Library foundation and bidirectional C.** Implement explicit exported
   symbols, object/static/shared library builds without an application `main`,
   generated C headers, linker inputs, callbacks, and separate compilation.
   Start with integers, floats, raw pointers, enums, and verified C records.
   Define runtime initialization/finalization, symbol visibility, and a single
   program-wide managed runtime. Independent Whisky objects must not silently
   create incompatible allocation registries. Reject unsupported signatures
   rather than emitting plausible but incorrect prototypes.

2. **Header import through Clang.** Use Clang's preprocessor, AST, semantic
   analysis, record layouts, and code generation. The compiler can remain C;
   a small C++ component exposes a C interface to these facilities. A libclang
   name extractor alone is insufficient for C++ overload resolution and template
   instantiation. Reuse the target triple, defines, include paths, language mode,
   packing flags, and ABI settings used to build the foreign library. Cache
   header state with dependency and option invalidation. Import constants where
   meaningful; diagnose unsupported macros explicitly.

3. **C++ objects and templates in both directions.** Add namespaces, overloads,
   references, const qualification, constructors/destructors, deleted copy/move
   operations, and template instantiation through Clang. Use Clang-generated
   adapters initially, linked as LLVM IR when optimization permits. Then emit
   direct ABI calls where validated. Imported C++ records retain their exact
   layout and access rules. Generate C++ facades for exported Whisky APIs;
   materialize requested generic specializations rather than pretending a
   precompiled Whisky generic is already a C++ template. Inheritance, virtual
   dispatch, RTTI, and advanced template APIs need explicit later coverage.

These stages provide useful two-way integration early while keeping the final
goal broader than a manually maintained collection of C wrappers.

## Safety and errors at the boundary

- Scalars and plain records can cross by value without marshaling or allocation.
  Strings, slices, and buffers need explicit encoding, length, ownership, and
  retention rules. A C string is not automatically a Whisky `str`.
- Foreign raw pointers and references remain foreign. They cannot silently
  become checked `ref<T>` values. A C++ owner or RAII destructor alone cannot
  prove that a retained pointer stays valid after mutation or reallocation.
- Checked adapters can cover APIs with known lifetime/effect contracts. Unknown
  foreign effects remain unverified. Bounds, retention, thread-safety, allocator
  compatibility, and invalidation must not be inferred from a header alone.
- Destruction uses the original allocator and destructor. `free`, `delete`, and
  Whisky owner cleanup are not interchangeable.
- C++ exceptions must not unwind through Whisky frames. Proven `noexcept` calls
  can use the direct path. Potentially throwing calls need generated adapters
  that catch and translate exceptions into a documented status/error value,
  suitable for Whisky's error handling. Callbacks need the same rule in reverse.
- Exported Whisky failures must have an explicit error-result or trap policy;
  a C/C++ caller must never receive an undocumented representation or unwinding
  behavior. Foreign code can still contain undefined behavior.

## Performance requirements and verification

Clang supplies C/C++ ABI lowering, including aggregate coercion, alignment,
hidden return pointers, and mangled names. Match compiler/standard-library ABI
settings before accepting a foreign object; a shared LLVM backend alone is not
an ABI guarantee. Clang is a build-time dependency, not a runtime parser.

Prefer direct calls and stack-resident values. Use LLVM optimization and optional
LTO to remove eligible adapters. Do not promise that every adapter disappears or
that every boundary has zero cost; inspect emitted code and measure it. Cache
header analysis, and report cold and warm import times separately.

Tests must compile real C/C++ callers and callees, then compare independent
expected results in both directions at O0/O2/O3 on Linux x86-64 and macOS ARM64.
Cover mixed-width scalars, booleans, floats, structs by value and return, packing,
callbacks, varargs promotions, multiple modules, and runtime lifecycle. C++ cases
must include overloads, templates, copy/move/destructor counts, exception
translation, and invalidated views. Negative tests cover incompatible target/ABI
settings and forbidden managed-layout exports. Sanitizers check applicable
foreign implementations.

Benchmarks should compare equivalent pure-C++ and mixed-language programs with
runtime inputs: ordinary and inlineable calls, callbacks, records, object
lifetimes, and bulk buffer operations. Use separate compile/import measurements,
balanced repeated runs, and independent output oracles. Include adapter counts,
allocations, and emitted IR/assembly alongside timing results.

## References

- [Carbon's interoperability approach](https://docs.carbon-lang.dev/docs/project/faq.html#how-will-carbons-bidirectional-c-interoperability-work):
  header AST import and template instantiation through Clang.
- [Clang LibTooling](https://clang.llvm.org/docs/LibTooling.html): embedding the
  frontend's parsing and semantic infrastructure.
- [Carbon's C++ interoperability adapters](https://docs.carbon-lang.dev/toolchain/docs/check/cpp/thunks.html):
  relevant implementation architecture, subject to that project's evolution.
