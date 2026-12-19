# Language evolution implementation ledger

The acceptance scope is `tests/future-contracts.json` (56 contracts) and
`bench/future-contracts.json` (13 workloads). Existing passing tests do not
establish that these future contracts are implemented.

Work order:

1. Managed allocation identity, bounds, owners, arenas, stable access and
   explicit raw boundaries. Separate runtime and lowering from existing files.
2. Effects and ownership across calls, containers and concurrency protocols.
3. Typed errors, integer policies, text/bytes/C strings and numerical policies.
4. Diagnostics, check/format/reproducibility and optimization reporting.
5. Executable acceptance tests and independently checked, instrumented benchmarks.

## Implemented foundation

- Type-first explicit declarations for locals, globals, parameters, fields,
  and typed error handlers: `int x`, `owner<T> x`, `ref<T> p`, `arena pool`,
  `chan<T> queue`, arrays/slices, tuples, aliases and generic struct instances.
  `let name = expression` is inference-only and needs an initializer.
  Suffix type annotations and `let Type name` are rejected with E0001.
  Destructuring infers binding types; field labels and renames retain colons.
  Boolean literals carry bool types rather than falling back to integers.
  Comma declarations initialize in source order; inferred bindings need their
  own initializers. Array literals accept positional variables as well as literals.
- Const is enforced for local/global bindings, inline fields and arrays,
  consuming operations, mutable view/address creation and pointer receivers.
  Const owner/ref bindings do not freeze their referents. Orbit expressions
  reevaluate in their declaration environment on every read, including after
  alias writes/calls and under lexical shadowing. Side effects/owned results
  are rejected, including impure custom index getters; LLVM may reuse reads
  it proves unchanged.
- Raw pointer access/arithmetic/casts, foreign calls, raw slice construction,
  inline assembly and unchecked blocks require an unsafe context. `unsafe fn`
  and `@unsafe` require callers to establish preconditions. Vetted scalar
  math and standard-library wrappers retain their existing contracts.
  Source calls cannot gain privileges from a private runtime name. Formatted
  byte arrays/slices use their length, preserve embedded null bytes and evaluate
  once; raw C-string pointer printing requires unsafe.
  Large field widths stream padding in bounded chunks; high float precision
  uses a correctly sized temporary. Minimum signed integers and negative zero
  format without signed overflow or loss of their sign.
  This migrates existing raw programs with explicit annotations, without
  changing their output contracts or disabling managed checks.
- Managed allocation identity: zero-initialized owner/ref/arena allocations,
  byte extents, checked indexing/slicing/forward offsets, process-lived pooled
  descriptors, thread confinement, and generation retirement. The reference
  ABI is 32 bytes. Empty allocations have distinct, non-null identities.
- Affine owner bindings: explicit move/clone, implicit copy rejection, branch
  and loop state tracking, reassignment, and LIFO scope cleanup through return,
  break, continue, filter/press, and ordinary exits.
  Global owning values register reverse-declaration cleanup at normal program
  exit, including cancellation of started global coroutine handles.
- Stack owning values: nested structs/fixed arrays/tagged enums use compact static ownership
  layouts for move, deep clone, replacement and scope cleanup. Whole-value heap
  transfers register/detach their owned fields. Owned spreads release replaced
  fields; implicit aggregate copies and borrowing an owned temporary are rejected.
  Clone failure rolls back all new allocations and produces an all-zero value.
- Typed option<T>/result<T,E>: inline Some/None and Ok/Err values, constructors,
  exhaustive matching, `try` across typed functions or compatible dregs handlers,
  result-returning `press`, owned success/error payload transfer, void payloads,
  and structural generic/overload keys including both T and E. Failure paths
  run LIFO cleanup without unwinding. Fallible functions cannot silently
  synthesize success on a reachable fallthrough. Partial literal construction
  and owning arguments already evaluated before a later failure are guarded.
- Coroutine handles share managed identity and ownership metadata: affine moves,
  nested aggregate/channel/result storage, automatic cancellation, cleanup at
  initial/intermediate/final suspension, completed promise retention, and pins
  preventing active-frame destruction. LLVM computes exact frame size and may
  perform proven frame elision; no fixed frame buffer or unconditional claim
  of elision remains. Owning handles and aggregates containing them cannot be
  cloned; borrowed handle views can be copied as aliases.
- Cooperative chan<T>: managed ring, exact positive requested capacity with
  power-of-two physical backing, owned FIFO transfers, queued/pending message
  cleanup, closed-channel traps, discard/select cleanup, and single evaluation
  of channel/message expressions. Suspended operations revalidate managed
  containing storage before accessing metadata. Select supports eight cases
  and polls in declaration order; operating-system thread messaging is deferred.
- Typed filter/dregs payloads also own their fields: handlers clean up on
  fallthrough or return, or transfer the payload with move. Handler bindings
  remain local to the catch body and participate in affine state checking.
- Heap ownership trees: owner elements and owned fields in heap structs/fixed
  arrays, replacement and extraction, cycle prevention, independent deep clone,
  partial-clone rollback, and iterative cleanup/clone for unbounded depth.
  Runtime drop preflights the complete affected tree before any mutation.
- Subobject references: ref_of on managed scalar/struct fields and fixed arrays
  shares the enclosing allocation's identity while narrowing its byte extent.
  Fixed arrays produce element references; empty arrays have zero extent.
  Stack/raw addresses cannot acquire managed identity.
- Stable and optional access: stable(r) / try_stable(r) with transitive pins.
  Ordinary mutable aliases remain allowed. A protected descriptor cannot be
  freed, removed, relocated, or replaced indirectly through a callback.
- Resize: geometric capacity, generation invalidation on every length change,
  allocation failure preserving data and identity, zero initialization on
  growth, and recursive cleanup of removed owner elements. Retained child
  allocations preserve their independent identities and can remain pinned.
- Numeric policies: checked signed arithmetic, wrapping unsigned arithmetic,
  explicit checked_/wrap_/sat_ operations, division/shift guards, checked
  conversions, lossy conversions, and independent floating-point permissions.
  Comptime evaluation respects widths, short circuiting, and typed rounding.
- Effects: transitive pure, noalloc, and nocapture checking before optimization,
  including memory copies, reachable pointers, and indirect/unknown calls.
  Pure functions can perform checked reference reads and view construction;
  runtime validation/instrumentation is separated from application mutation in
  the analysis copy without changing production inlining or managed guards.
  Handle/arena cleanup and arena-object removal conservatively reject noalloc
  because destruction can invoke user callbacks with unknown allocation effects.
  Plain owning-buffer transfers and cleanup still satisfy noalloc.
  Address provenance follows scalar encoding, enum payload words, selected
  aggregate fields and helper return values. Recursive field permutations join
  conservatively; scalar reads and slice lengths remain ordinary values.
- Aggregate initialization: typed SSA construction, zero omitted elements,
  declared defaults only for missing fields, source-order explicit expressions,
  nested arrays, and checked duplicate/excess fields and spread types.
- Generic specialization: independent concrete AST instances, structural keys,
  nested and recursive helper calls, multiple widths, named-argument inference,
  managed signatures, slice inputs and cleanup scopes. Specialization never
  rewrites the shared template or replaces its caller's type environment.
- Nominal enum checks: matching binary layouts cannot convert distinct enum
  types or forge a managed payload. Unqualified patterns use their target enum.
- Tooling: check-only mode, idempotent token-preserving formatter, stable error
  codes, JSON diagnostics and explanations, byte spans, import-aware source
  locations, canonical cyclic/diamond imports, literal linker arguments,
  and repeatable artifacts with a hash of the emitted bitcode.
- Optimization reports: --optimization-report[=path] records function-level
  IR facts before/after optimization, tagged operations, retained guard
  predicates, and constant checks omitted during lowering. Missing tags/calls
  do not establish runtime elimination. Reports are deterministic, preserve
  native object bytes, and reject input/import/artifact path collisions.

Managed lowering, ownership analysis, numeric policies, effects, aggregate
literals, optimization reporting, import expansion, and formatting have
separate source files.
Local builds optimize the embedded runtimes for the native CPU at O3.
Distribution builds use STILL_NATIVE_CPU=OFF so the compiler and embedded
bitcode do not require the build runner's CPU features. Both I/O and memory
runtime headers are generated with LLVM 21 during the build.
Reserved compiler runtime helpers have internal linkage for specialization
and removal of unused entry points. Public source functions keep their ABI.

## Ownership semantics

Allocation and scope cleanup are explicit; the runtime never implicitly copies
an owner. Assigning a new owner drops the old tree before installing the new
one. Moves preserve allocation identity, so existing views remain valid until
an actual lifetime/length change. Heap owning slots are nullable after a move
or failed allocation and can be inspected with allocated.

The runtime records acquisition order in each allocation's ownership list and
drops children in reverse acquisition order. Cloning preserves that order,
deep-copies every owned allocation, and copies ordinary ref fields as aliases
to their original targets. It does not retarget borrowed graph edges.

Stack aggregates drop fields in reverse declaration order and fixed arrays in
reverse index order; each owned allocation drops its children in reverse
acquisition order. Scope bindings and explicit defers retain LIFO order.
Aggregate cleanup/replacement checks every affected ownership tree before
changing any payload. Duplicate roots are detected in linear time using
temporary descriptor marks. Resource descriptors also carry destruction state
and an optional callback for coroutine cancellation.
A fixed array contributes one repeated layout entry rather than one entry per
element. Aggregate layout glue allocates no heap storage; explicit clone allocates
only the owned allocations it copies. Embedded arenas support move/drop and
are rejected by clone.

Ownership cycles are rejected at the attaching operation. Cyclic graphs use
ordinary refs, including arena objects; those edges do not retain resources.
Shrinking an owning buffer drops removed trees. Growing/relocating its headers
updates their ownership metadata. Views into that buffer become stale; views
into retained, separately allocated children remain valid.

A managed assignment resolves its target once and revalidates the allocation
after evaluating the right-hand side. A callback cannot cause a later store
through an address from freed/recycled storage. Stable scalar writes reuse the
guard instead of repeating lifetime validation.
Ordinary scalar stores also reuse their earlier validation when their
right-hand side consists of built-in expressions that cannot invalidate
storage. Calls, overloaded arithmetic and user indexing require revalidation.
The optimization report records this lowering proof; indexed lifetime/bounds
checks remain in place.
Nested array reads also revalidate after evaluating an index that can invoke
a callback. A callback cannot leave a previously validated array address
unchecked after removing its allocation.

## Evidence and measurement

The strict regression runner checks successful execution, exact output,
diagnostics, IR contracts and deliberate traps at O0, O2 and O3. Managed safety
failures must be checked aborts, never segmentation faults. New semantic,
fallible and concurrency fixtures cover comma declarations, const through
aliases/views, orbit dependencies, single evaluation, owned enum layouts,
propagating partial construction/calls, nested handles, cancellation, blocked
owned sends/receives/selects, close/drain, and stale channel containers.

The sanitized C runtime suite checks two-bit generation retirement, byte budgets
for clone failure, 50,000-node iterative clone/drop, pins/cycles, conditional
active-tag layouts with garbage inactive payloads, resource adoption, nested
cleanup and reentrant replacement/destruction. Metadata is retired before a
resource callback runs. Callback-capable trees temporarily protect their
containing storage; plain leaf allocations retain a fast path. Opaque LLVM
coroutine frame bytes are excluded from payload metrics; adopted handles count
as resources and occupy descriptor storage.

All nine CTest suites also cover check mode, formatting, artifact repeatability,
branding, optimization reports, smoke and harness behavior. Final validation on
macOS ARM64 and Linux x86-64 passes the same 1,202 regression combinations across
412 fixtures at O0/O2/O3, with no expected failures or skips. This adds 106
Whisky fixtures. The sanitized runtime suite passes 38 success/trap cases.
Four sanitized print-runtime cases independently check exact bytes for minimum
integers, buffer boundaries, large widths/precision, negative zero and binary data.
The native run passes all nine CTest suites. Linux checks the final rebuilt
compiler with four independent fixture workers and runs the other eight suites.
The emulated unit timeout is configurable
with STILL_UNIT_TEST_TIMEOUT; the default remains 600 seconds.
Result JSON and logs stay in ignored build directories. Thirty-nine complete
programs from nine guides are compiled and run, including the deliberate process
exit example's status and stderr. Earlier fragment checks retain their recorded
results.

Existing matched/historical comparison programs explicitly annotate raw access.
Their algorithms and independent/differential output policies are preserved.
Compound assignment evaluates its target once; C counterparts reuse the same
validated address, and managed validation-count formulas reflect this behavior.
Scalar pointer difference remains a count for provenance checking; encoded raw
addresses retain their taint.

`bench_semantics.py` adds three equal-policy Whisky/C comparisons: typed result
propagation, owned enum clone/consuming match, and owned FIFO channel transfer.
It builds O0/O2/O3 pairs, instrumented O3 pairs and untimed C ASan/UBSan binaries.
Independent closed-form Python equations check checksums, error/owned/message
counts, allocations, frees, peak/cloned/live bytes and indexed validations.
The normal gate verifies 120 edge runs, 15 sanitized runs and six full-input
instrumented runs. Timing uses fresh uninstrumented processes, balanced random
order, warmups, raw samples, median/MAD, peak RSS, executable sizes, source/runtime/
oracle/binary hashes and compiler versions. CI runs correctness without speed
thresholds. These whole-process workloads establish no general language ranking.

`bench_memory.py`, `bench_owners.py`, `bench_tools.py` and the six matched/17
historical triples remain correctness gates. The runtime/oracle policies and
benchmark interpretation are in bench/README.md. Prior recorded timings refer
to earlier sources and are not claimed for this implementation. New measurements
must use a fresh report. Compiler checks and runtime metrics remain independent:
a missing IR call/tag alone is not proof that a runtime check was eliminated.
The fresh native semantics report uses 100 million scalar iterations and two
million iterations for each owning workload, seven samples and two warmups.
Builds, sanitizers and instrumented runs are separate from timing. Native timing
runs after the Linux validation completes, so its compiler work does not compete
with measured programs.

Repository CI runs Linux x86-64 and macOS ARM64. Native ELF objects use PIC for
PIE linkers; libc math is linked after the generated object. Distribution builds
use STILL_NATIVE_CPU=OFF and freshly generate both embedded runtimes with LLVM21.

## Remaining scope

The future-contract manifests still describe the full design scope; their
planned status is not used as a passing-test count. Several concrete contracts
now have executable coverage, but no entire future feature is claimed complete.

The remaining design scope includes shared regions and cross-thread channel
handoff, UTF-8 str versus bytes and C-string contracts, full C/C++ interoperability,
shaped numerical/complex library work, and optimization-report refinements.
Reports currently expose static IR facts and conservative source associations,
not complete LLVM proof traces or executed-operation counts. References stay
thread-confined. Coroutine promises are currently i32, brew does not implicitly
capture locals. Automatic global cleanup does not run on process abort. Void errors
propagate through result returns; typed dregs bindings require a payload.
Raw pointer operations remain programmer-checked inside their explicit boundary.

Attributes now use `@name`; the former hash syntax is rejected. C-style raw
pointer null checks (`!ptr`, `ptr == 0`, and `if (ptr)`) are supported without
managed metadata. The separate
[struct/impl readiness audit](docs/compiler-and-toolchain/struct-readiness.md)
records repaired visibility, collision, method-resolution, and capacity defects,
alongside the remaining language and ABI work. No stable struct ABI is promised.

Design constraints: reference identity cannot depend on an allocation's address;
descriptor storage survives its payload; exhausted generations retire; checking
cannot itself read freed memory; a stable guard prevents invalidation before any
mutation, including reentrant calls. Ordinary references permit mutable aliases
and must never acquire LLVM `noalias` solely from their type.

## Native callback ABI

Whisky can pass and receive typed C function pointers using
`callback<Return, Args...>`. A callback may point to a public `@c_abi`
function. Still emits direct indirect calls with matching signatures and a
null check, and applies its stack address escape rules to callback arguments.
The Clang header importer and export generator preserve callback prototypes
and C record fields. The `c-callbacks` CTest group exercises native linking
in both directions with C and C++ consumers. The callback benchmark
compares loops dispatching the same separately compiled target.

Opaque C records retain their native tag and can cross the boundary by pointer.
Still rejects value operations that need their layout. C++ bindings can return
selected classes as owned values and accept references to selected classes
through pinned resources. Whisky's `@borrow` parameters extend the existing
receiver escape analysis to named struct arguments.

Pinned native resources validate thread ownership, generation, and resource
identity once. Still saves the descriptor for cleanup. Its pin count prevents
retirement until the guard exits, so cleanup can decrement that count directly.
Nested guards keep independent pins, including when a C++ receiver and argument
refer to the same object.

## Source architecture refactor

Compiler code is organized under `src/driver`, `src/frontend`, `src/backend`,
and `src/support`, with shared interfaces in `include/still`. The parser is
split by grammar feature; backend lowering, analysis, type handling, concurrency,
and managed value operations have dedicated directories. Whole-program setup
and LLVM optimization/emission are separate. The
[source architecture](docs/compiler-and-toolchain/source-architecture.md)
maps the modules and their dependency boundaries.

CMake and Make consume the same explicit `src/sources.list`. Both release and
debug variants compile each module independently, with token helpers remaining
inline. `source-layout` checks manifest coverage and stage dependencies in CTest.
The embedded runtime sources and generated bitcode are unchanged.

Structural validation preserves the bodies of 148 extracted functions and 26
moved source files; comparisons expand extracted branches back into their
original callers. Native macOS ARM64 passes all ten CTest suites, including
1,226 language-test variants. Linux x86-64 passes the same variants and the
remaining suites. `compare_compilers.py` compares all 1,226 variants on each
platform against the original compiler: diagnostics, status, LLVM IR, bitcode,
and object bytes match exactly. Independent runtime and benchmark oracles remain
separate from this comparison.

`bench_compilers.py` adds interleaved compiler-process measurements over the
verified tooling corpora. It records raw samples and median/MAD for checking,
formatting, and full builds, requiring identical outputs before timing.
An interleaved native run with 15 samples and three warmups per case rebuilt
the original compiler with the same C toolchain, release flags, and runtime
headers. Full-build medians changed by 0.2–0.7% over the four corpora, within
the measured variation. Check/format processes were below 50 ms and noisier;
these measurements establish no compiler speedup or general performance bound.

At the structural checkpoint, the separate struct audit retained its original
48 passing and 57 failing optimization-level cases. The historical `b5_strings`
benchmark also failed on both compilers because it wrote read-only string-view
metadata. This was an invalid benchmark operation, not an ordinary struct-field
failure. The subsequent work below repairs the audit defects and constructs
the benchmark view with a slice while preserving its algorithm.

## Struct and impl correctness

Declarations and function bodies are now separate parser phases; LLVM function
headers precede body emission. Forward methods, overload selection and return
inference no longer depend on source order. Shared breadth-first member lookup
uses explicit embedding, checks every visibility boundary, chooses minimum
depth and rejects equal-depth ambiguity. Ordinary named fields do not promote.
Duplicate declarations and non-finite layouts are diagnosed before LLVM layout.
Generic specialization preserves defaults, embedding, visibility and associated
constants, including constants used from multiple function bodies.

Ordinary `self*` binds a non-escaping pointer to one live receiver value. Calls
evaluate the receiver once and clean up borrowed owned temporaries afterward.
SSA retention checks reject returning, storing or forwarding that address to
a retaining callee. Checked descriptor identities loaded from owned fields are
independent of the borrowed storage slot, permitting returned checked views and
explicitly moved owner fields. Heap receivers are pinned across potentially
invalidating calls and later arguments; verified scalar leaf bodies avoid that
pin. Stack receivers need no descriptor. Explicitly unsafe pointer receivers
retain their raw contract. This introduces no exclusive-alias or `noalias`
assumption.

Parser registries, overload/method lists, generic instance lists and struct field
storage grow rather than silently truncate. Arena chunks preserve old pointers
while growing and provide C maximum alignment. Remaining fixed parser limits
produce explicit diagnostics. Generated names and promotion paths avoid fixed
buffers. The checklist grows from 35 to 91 programs (273 O0/O2/O3 cases), with
nine additional receiver fixtures (27 variants) in the ordinary corpus.

The index lowering shares visibility and overload rules with method calls.
It evaluates the base and index once for a compound write and protects the
receiver across callbacks. A borrowed pointer binding cannot accept a raw
pointer or have its own address taken.

The readiness guide records remaining scope explicitly: symbolic nested generic
applications, generic constraints and associated types, a stable foreign struct
ABI, and general user-defined resource protocols are not claimed complete.

## Section 1 struct, lifetime, and debug contracts

Stack-backed `view<I>` borrows now cover mutable struct bindings across
locals, parameters, globals, `match`, `dregs`, and `select` bindings,
subobjects through `.field` and fixed-array `[i]`, owner-bearing and
lifecycle-bearing values, and managed `owner<T>`/`ref<T>` elements and
subobjects (narrowed through `__wky_mem_view`). Pooled root stack descriptors
and deduplicated byte-range subobject descriptors track exact `(address, size,
value layout)` identity without incrementing heap allocation metrics:

- Direct whole-binding replacement, `move`, or `release` invalidates the root
  and all child views (`__wky_mem_stack_invalidate`).
- Direct subobject replacement, `move`, or `release` invalidates only
  contained child views while preserving disjoint siblings and enclosing views
  (`__wky_mem_stack_invalidate_range`).
- Indirect replacement, `move`, or clear of lifecycle- or owner-bearing values
  (including through `self*` or `@borrow`) invalidates matching/contained
  stack views through a thread-local active root list that stays empty when no
  stack views are live. Root descriptors record their `owner_slot` so
  invalidation clears the lexical slot, and `value_layout` distinguishes a
  single-field wrapper from its inner field.
- Scope exit (fallthrough, `return`, `break`, `continue`, `press`, `try`
  failure, and loop reentry) drops stack identities LIFO before destructors
  run. `errors.c` now drains all `dregs`-scoped defers on fallthrough so
  borrowed `dregs` bindings are invalidated reliably.
- Dynamic interfaces now reject `unsafe` and `drip` methods.
  `wky_concrete_type` resolves type arguments (fixing aliases inside dynamic
  interfaces and callbacks for equality, overloads, and generic
  specialization), and `resolve_overload` uses `wky_concrete_type`.
- `struct-readiness.md` documents the public `@c_layout` contract versus
  evolving ordinary Whisky layouts, and `structs-methods-and-impls.md`
  documents stack-view identity, invalidation, receiver, `const`, and aliasing
  rules.
- `debug.c` now emits cached, cycle-safe DWARF descriptors for enums,
  `option<T>`, `result<T, E>`, managed references (`owner<T>`, `ref<T>`,
  `arena`, `handle`, `resource`), slices, dynamic interfaces, channels, sets,
  callbacks, and destructor active flags (`__wky_active`).

The sanitized `memory-runtime` suite adds stack-view identity, deduplication,
generation-exhaustion, layout-aware wrapper replacement, indirect move/store,
and pin/OOB/invalid-op trap cases. `structs-and-impls` grows with 13 new run
and reject cases, `tests/structs/` adds 12 new trap fixtures covering every
invalidation and pinning path, and `branding` verifies DWARF validity for enums
and managed values at `-O0`, `-O2`, and `-O3`.

## Section 2 C boundary contracts

- Added `@c_union` and `@align(N)` (power-of-two `1..4096`) on `@c_layout`
  structs across parser, AST, struct lowering (including explicit padding for
  over-aligned nested fields via `StructField.llvm_index`), stack/global/ABI
  adapter alignment, `alignof`/`offsetof`, DWARF (`DW_TAG_union_type` and
  alignment), and C/C++ header emission (`--emit-c-header` and
  `--emit-cpp-header`).
- Enforced `unsafe` on `@c_union` member access and zero-initialized union
  literals (at most one initializer, no spread syntax). Rejected flexible array
  members, opaque C unions, nondefault calling conventions, and variadic
  callbacks in `scripts/import_c_header.py`.
- Extended `scripts/import_c_header.py` to query Clang target layouts
  (`-fdump-record-layouts-simple`) and enum representations for C unions,
  signed/unsigned bit-fields (endian-aware byte-storage accessors preserving
  adjacent bits, plus non-scalar/field-aligned struct members), and enums
  (`--enum`, named, and typedef'd anonymous).
- Extended `callback<R, Args...>` to narrow scalars (`bool`, `char`, `i8`, `u8`,
  `i16`, `u16`), nested callbacks, and complete `@c_layout` structs and unions
  by value using compiler-internal Clang-lowered helpers and typed trampolines
  (`__wky_c_cb_tramp_*` / `__wky_c_cb_call_*`) so safety escape checks see
  only user arguments and direct 32/64-bit/pointer callbacks remain zero-adapter.
- Updated `docs/design/c-cpp-interop.md` with union/bit-field/enum/aligned
  rules, narrow-scalar/record callbacks, separate contracts for variadic and
  retained callbacks, and buffer + callback-context ownership, extent,
  nullability, retention, and matching-deallocation contracts.
- Expanded `scripts/test_c_struct_layout.py` and `scripts/test_c_callbacks.py`
  to cover enums, unions, bit-fields, packed/aligned/nested-aligned records,
  `--emit-cpp-header` C++17 consumers, flexible-array/calling-convention/variadic
  rejections, narrow-scalar and record/union callbacks at `-O0`/`-O2`/`-O3`,
  length-carrying buffer round trips with matching C deallocation, and
  callback-with-context plus explicit unregister.

## Section 3 bidirectional C++ classes

- Added returned reference bindings (`T&` / `const T&`) tied to a receiver or
  argument via a private heap `owner<u64> ref_epoch` on participating classes
  and `<Alias>Ref` / `Const<Alias>Ref` wrappers storing a private `u64 addr`,
  checked `ref<u64> origin`, and captured epoch value (pinned with
  `stable(origin)` across native calls). Destruction and owner replacement trap
  through the checked `ref<u64>`; non-const owner methods bump `ref_epoch` to
  trap stale subobject references; const methods preserve sibling references;
  `Const<Alias>Ref` exposes only `const` methods; static/free ref returns match
  arguments via `std::addressof`.
- Added class parameters by value using Clang `std::is_copy_constructible_v`
  and `std::is_move_constructible_v` probes: explicit `move(x)` transfers in
  Whisky, `std::move(*raw)` for move-constructible types, `*raw` for copy-only
  types, explicit `copy(self*)` only when publicly copy-constructible, omitted
  signatures preserving deleted/private operations, and husk cleanup on C++
  exceptions (exceptions remain inside native adapters).
- Added `--cpp-function` (free functions, overload sets, and concrete template
  functions), `--cpp-member` (concrete template member functions), and
  `--metadata` JSON build metadata recording generator version, compiler,
  version, target triple, language, standard, headers, include dirs, defines,
  error policy, and selections.
- Extended `scripts/test_cpp_classes.py` across both `--cpp-object` and
  `--cpp-bitcode` paths for const vs mutable ref returns, destruction/replacement/
  mutation/arg-tied invalidation traps, exact ctor/copy/move/dtor counts,
  deleted/private operations, exception cleanup, overloads, concrete template
  members, build metadata, and a virtual override proof invoking a `@c_abi`
  Whisky callback with context pointer and explicit unregister from C++ virtual
  dispatch.
- Integrated `import c` / `import cpp` syntax and general non-trivially-
  relocatable inline stack storage remain deferred pending Section 4 build
  dependency tracking and pinned/move-ctor lowering respectively.

## Section 4 reproducible builds, modules, caching, and tooling

- Added explicit artifact and dependency outputs in `src/driver/main.c`,
  `src/driver/imports.c`, `src/backend/emission.c`, and `src/backend/report.c`:
  `--emit-obj`, `--emit-bc`, `--emit-ir`, `--emit-deps` (Make/Ninja depfile
  with dynamic import list and escaped spaces/`\`/`#`/`$`), and
  `--emit-interface` (JSON module interface with `still_version`, `target`,
  `source_hash`, `runtime`, `dependencies`, `public_functions`,
  `public_structs`, and `public_enums` — fixed `parser_enum` `is_pub`
  propagation in `src/frontend/parser/program.c` and human-readable primitive
  type names in interface JSON). Legacy `output.*` defaults remain when no
  explicit `--emit-*` flag is given; isolated builds use a unique temporary
  directory when linking without `--emit-obj`.
- Added `--runtime-mode=<embed|external>` (`src/backend/program.c`), static
  PIC libraries `libwky_runtime.a` and `libwky_runtime_metrics.a` plus
  installed `include/whisky/wky_memory.h` (`CMakeLists.txt`), and changed
  `wky_trap` in `src/backend/lower/traps.c` to `LLVMLinkOnceODRLinkage` so
  separately compiled Whisky libraries link cleanly without duplicate symbol
  errors or altering `call void @wky_trap` calling conventions.
- Added `--cache-dir <dir>` to `scripts/import_c_header.py` keyed on
  `generator_version` (`3`), compiler/version, target triple, flags, selected
  declarations, and SHA-256 hashes of every transitive `#include` resolved via
  Clang `-M -MT wky`.
- Added `src/driver/tooling.c` (registered in `src/sources.list`) providing
  `--symbols` and `--definition <[file:]line:col>` JSON output without
  writing artifacts or linking. Added per-site `delta` counts to
  `--optimization-report`.
- Added `docs/compiler-and-toolchain/projects-and-modules.md` and
  `scripts/test_reproducible_build.py` (CTest `reproducible-build`) covering
  parallel isolated builds, depfile escaping, module interface JSON, shared
  runtime allocation identity across two separately compiled Whisky libraries
  called from C, transitive header cache invalidation, `--symbols`/`--definition`,
  and `cmake --install` artifact verification.

## Section 5 library APIs, execution contracts, and numerical oracles

- Added pure inline `ref_overlaps(a, b)` builtin in
  `src/frontend/parser/postfix.c`, `src/backend/analysis/semantics.c`, and
  `src/backend/memory/operations.c` (overflow-safe byte-extent overlap test on
  `WkyRef` headers without raw pointer decay or runtime calls).
- Added portable library modules installed to `share/whisky/std`:
  - `lib/std/text.wky`: `ByteBuf`, strictly validated RFC 3629 `Utf8String`
    (rejects lone continuations, overlong encodings, UTF-16 surrogates,
    `> U+10FFFF`, and truncated sequences), explicit byte vs codepoint
    indexing, and `utf8_to_cstr` rejecting embedded NUL.
  - `lib/std/fs.wky`: `path_join`, `file_write_bytes`, `file_read_bytes`, and
    `file_read_utf8` with explicit `max_bytes` bounds, typed `FsErr` errors,
    binary embedded-NUL preservation, and temporary C buffers allocated/freed
    on every exit path (no managed-to-raw decay).
  - `lib/std/math.wky`: `@c_layout` `Complex64`/`Complex32` (Smith's scaled
    division and overflow-safe magnitude) and `@noalloc` row-major `i-k-j`
    `matmul_into` with `stable` pins on `c`, `a`, and `b`, shape checking,
    overflow-safe `mem_len` checks, and `ref_overlaps` destination overlap
    rejection (permitting `A * A`). On 128×128 (50 rounds, 5 samples, 1 warmup,
    checksum `1350.956200`), adding `stable` pins lowered Whisky mean time from
    `78.43` ms (`75.22` ms median) to `15.30` ms (`15.30` ms median, `0.18` ms
    MAD) vs C `-O2` `14.46` ms (`14.77` ms median).
- Documented contracts and OS-thread ownership handoff prerequisites in
  `docs/stdlib/text-fs-math.md` and `docs/design/concurrency-and-threads.md`.
- Added `scripts/test_stdlib_section5.py` (CTest `stdlib-section5`) covering
  UTF-8/C-string validation, binary/UTF-8 file I/O and paths, Python-oracle
  verification of `matmul_into` and `Complex64` (including `1e200 + 1e200i`
  and zero heap allocations), and coroutine/channel cancellation cleanup at
  initial, intermediate, and final suspension points with zero leaks.
