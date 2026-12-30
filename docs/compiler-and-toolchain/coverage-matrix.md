# What the MIR verifier models

[Whisky manual](../README.md) / [Inside Still](../README.md#inside-still)

An operation can pass MIR's structural checks even when the solver has
no precise model of the value it produces. For instance, an intrinsic
can yield an opaque value, which the checker can carry through later
operations without being able to prove the value's exact result. The
table records both the applicable checks and the model used for the result.
The [soundness suite](../../scripts/test_contract_soundness.py) checks the
inventory against the [MIR opcodes](../../include/still/mir.h) and the
[coverage declaration](../../src/verify/contract_check/coverage_and_loops.c).

- `verified` means a checker models the operation or conservatively
  forgets affected state while checking the applicable safety obligations.
- `rejected_in_verified` means the contract checker rejects the operation
  under the indicated verified modes.
- `erased` means the marker is used before native emission.

| Opcode | Status | Check or obligation | Model |
| --- | --- | --- | --- |
| `MIR_OP_NOP` | `verified` | none | no state change |
| `MIR_OP_CONST_INT` | `verified` | none | exact bit-vector literal |
| `MIR_OP_CONST_FLOAT` | `verified` | none (float BV math forbidden) | opaque IEEE-width sort |
| `MIR_OP_CONST_BOOL` | `verified` | none | exact `Bool` literal |
| `MIR_OP_CONST_NULL` | `verified` | none | zero-initialized scalar/struct fields |
| `MIR_OP_CONST_STR` | `verified` | none | static origin, unmodeled bytes |
| `MIR_OP_COPY` | `verified` | array index bounds on src/dst paths | value/field copy |
| `MIR_OP_MOVE` | `verified` | ownership move + bounds on paths | value/field transfer |
| `MIR_OP_FIELD_MOVE` | `verified` | partial move + bounds | unmodeled/field value |
| `MIR_OP_REINIT` | `verified` | bounds on dst path | updated local/field state |
| `MIR_OP_ALLOC` | `verified` | `@fallible_alloc`/`@noalloc`/`@space` (`mir_verify`) | fresh opaque handle |
| `MIR_OP_FREE` | `verified` | ownership live check (`mir_ownership`) | none |
| `MIR_OP_DROP` | `verified` | destructor call-graph edges (`@no_abort`/`@total`) | none |
| `MIR_OP_LOAN_READ` | `verified` | borrow/origin rules (`mir_origins`) | read-only alias |
| `MIR_OP_LOAN_MUT` | `verified` | exclusive borrow from writable storage | tracks loans across control flow and invalidates affected facts on writes, including through [returned views](../ownership/mutable-views.md) |
| `MIR_OP_END_LOAN` | `verified` | none | loan released |
| `MIR_OP_SUBVIEW` | `verified` | origin bounds (`mir_origins`) | view of the selected range when tracked |
| `MIR_OP_ORIGIN_JOIN` | `verified` | origin monotone join (`mir_origins`) | none |
| `MIR_OP_VEC_NEW` | `verified` | `@noalloc` (`mir_verify`) | empty vec (`len=0`, `cap=0`) |
| `MIR_OP_VEC_PUSH` | `verified` | `@noalloc`/`@fallible_alloc` | tracks length and appended value on supported paths with proved capacity |
| `MIR_OP_VEC_POP` | `verified` | prove nonempty under `@no_abort` | decrements tracked length and can recover a [pushed value](../library/collections.md#do-we-still-need-the-check-before-a-pop) |
| `MIR_OP_VEC_RESERVE` | `verified` | forbid trapping reserve under `@no_abort`/`@strong_fault_rollback` | `bool` ok; tracks `cap` on `try_reserve` |
| `MIR_OP_VEC_CAPACITY` | `verified` | none | tracked vec capacity or opaque `i64` |
| `MIR_OP_LOAD` | `verified` | array index bounds on src path | loaded local/field/element |
| `MIR_OP_STORE` | `verified` | array index bounds on dst path | updated local/field/element |
| `MIR_OP_CHECKED_BINOP` | `verified` | overflow/underflow/div0/`INT_MIN % -1` (int); none (float) | exact BV op; `BitVec.umod_lt` tautology; opaque float |
| `MIR_OP_WRAP_BINOP` | `verified` | shift count `< bit width` | exact wrapping/bitwise BV op |
| `MIR_OP_UNOP` | `verified` | none (BV/`Bool`/opaque float) | exact BV/`Bool` unop; opaque float |
| `MIR_OP_CMP` | `verified` | none (BV/`Bool`/opaque float) | exact BV/`Bool` cmp; opaque `Bool` for float |
| `MIR_OP_CAST` | `verified` | range fits on checked casts (fail closed on float-to-int) | exact BV cast; opaque float cast |
| `MIR_OP_FUNC_ADDR` | `verified` | reject non-runtime-evaluable `@requires`/param `@inv` targets | points to checked entry wrapper |
| `MIR_OP_SIZEOF` | `verified` | none | fresh opaque integer |
| `MIR_OP_ENUM_CONSTRUCT` | `verified` | none | `option` tag and `try_zip` pair lengths, modeled `result` alternatives, otherwise opaque enum |
| `MIR_OP_ENUM_TAG` | `verified` | none | branch condition for modeled `option` and `result` values |
| `MIR_OP_ENUM_PAYLOAD` | `verified` | none | supported scalar and aggregate payload facts for the selected arm |
| `MIR_OP_SLICE_LEN` | `verified` | none | length of a tracked slice, tuple-pair view, vec, or fixed array |
| `MIR_OP_SLICE_SUB` | `verified` | endpoint bounds (including reusable `range` values; `step == 1` contiguous) under `@no_abort` | symbolic length and `QF_AUFBV` offset view for tracked read-only source |
| `MIR_OP_SLICE_COPY` | `verified` | equal lengths under `@no_abort` (fallible `try_copy_from` trap-free); requires `@no_abort` custom destructors | supported copies preserve source values and untouched elements, impure destructors invalidate global facts, `option<i64>` tracks outcome |
| `MIR_OP_SLICE_FILL` | `verified` | none | filled value in the covered range and unchanged elements outside supported subranges |
| `MIR_OP_SLICE_SPLIT` | `verified` | split index and UTF-8 boundary under `@no_abort` (`try_split_at` trap-free) | symbolic lengths and `QF_AUFBV` offset views |
| `MIR_OP_SLICE_COMPARE` | `verified` | none | comparison result is an unknown boolean |
| `MIR_OP_SLICE_QUERY` | `verified` | none | supported `find` and `count` establish presence or absence facts |
| `MIR_OP_SLICE_SORT` | `verified` | none | [sorted range and preserved counts](../library/sorting.md#did-we-keep-every-score) for supported slices |
| `MIR_OP_RANGE_GUARD` | `verified` | boolean guard under `@no_abort` | no state change |
| `MIR_OP_VEC_EDIT` | `verified` | fallible `try_*` trap-free; infallible proves bounds and cap (`drain` needs bounds only, incl. strided); requires `@no_abort` custom destructors | updates tracked `len`/`cap` (exact strided drain count), `option<i64>`, read-only element origins; impure destructors havoc globals |
| `MIR_OP_INTRINSIC` | `verified` | none (saturating/math intrinsics) | fresh opaque result |
| `MIR_OP_CALL` | `verified` | callee `@requires`, arg & global `@inv`, SCC `@decreases`, extern/`@partial` bans | invalidate affected storage, apply postconditions including quantified facts and [outcome-specific clauses](../verification/state.md) |
| `MIR_OP_CALL_INDIRECT` | `rejected_in_verified` | indirect target has no modeled contract | rejected inside verified functions |
| `MIR_OP_BOX_LAMBDA_NEW` | `verified` | rejects allocating `box_lambda` under `@noalloc`/`@no_abort` without `@fallible_alloc` | havocs `mut`-borrowed capture origins |
| `MIR_OP_BOX_LAMBDA_CALL` | `rejected_in_verified` | type-erased indirect closure call not statically resolved | rejected inside verified functions; havocs `mut`/`out` args and origins |
| `MIR_OP_SEND` | `verified` | `@secret`/origin==empty (`mir_verify`/`mir_origins`) | none |
| `MIR_OP_GLOBAL_STORE` | `verified` | global `@inv` after store | updated global state |
| `MIR_OP_LOOP_INDEX` | `verified` | canonical counted loop rules | induction var entry snapshot |
| `MIR_OP_GHOST` | `erased` | none (erased before LLVM) | none |
| `MIR_OP_ASSERT` | `erased` | verification marker | none |
| `MIR_OP_ASSUME` | `erased` | internal marker only (never user-writable) | none |
| `MIR_OP_LINEARIZE` | `erased` | checked by `concurrency_check.c` | none |
| `MIR_OP_FAULT_CREATE` | `verified` | non-zero code on `fault_ret` | fresh opaque fault |
| `MIR_OP_END_SCOPE` | `verified` | none (drops elaborated explicitly) | none |
| `MIR_OP_MUT_PAIR` | `verified` | `i != j` disjointness under `@no_abort` | none |
| `MIR_OP_LOCK_ACQUIRE` | `verified` | lock-level ordering (`concurrency_check.c`) | none |
| `MIR_OP_LOCK_RELEASE` | `verified` | lock balance (`concurrency_check.c`) | none |
| `MIR_OP_ATOMIC_LOAD` | `verified` | memory order rules (`concurrency_check.c`) | fresh opaque value |
| `MIR_OP_ATOMIC_STORE` | `verified` | memory order rules (`concurrency_check.c`) | none |
| `MIR_OP_ATOMIC_CAS` | `verified` | canonical lock-free CAS rules (`concurrency_check.c`) | fresh opaque bool |
| `MIR_OP_ATOMIC_RMW` | `verified` | memory order & progress rules (`concurrency_check.c`) | fresh opaque value |
| `MIR_OP_ATOMIC_FENCE` | `verified` | memory order rules (`concurrency_check.c`) | none |
| `MIR_OP_ATOMIC_WAIT` | `verified` | blocking/syscall rules (`concurrency_check.c`) | none |
| `MIR_OP_ATOMIC_NOTIFY` | `verified` | syscall/blocking rules (`concurrency_check.c`) | none |
| `MIR_OP_FINISH_STRUCT` | `verified` | check struct `@inv` (including nested fields) | destructor flag / verified `@inv` |
| `MIR_OP_TASK_SCOPE_BEGIN` | `verified` | structured task scope balance & no lock held (`concurrency_check.c`) | opaque scope handle |
| `MIR_OP_TASK_SPAWN` | `verified` | no detached spawn, `Send`/origin==empty, `Shareable` read args, sibling disjointness (`concurrency_check.c`) | havoc shared state |
| `MIR_OP_TASK_SCOPE_JOIN` | `verified` | mandatory join on all exits & no lock held (`concurrency_check.c`) | havoc shared state; fresh `i32` status |
| `MIR_OP_CANCEL_CHECK` | `verified` | cooperative cancellation point (`concurrency_check.c`) | havoc shared state; fresh opaque `bool` |
| `MIR_OP_REQUEST_CANCEL` | `verified` | cooperative cancellation request (`concurrency_check.c`) | havoc shared state |
| `MIR_OP_CHAN_RECV` | `verified` | forbidden under lock / `@total` (`concurrency_check.c`) | havoc shared state; fresh opaque `u64` |
| `MIR_OP_FREEZE` | `verified` | origin==empty & `Send`/freezable check (`mir_origins`) | fresh immutable `atomic_shared<T>` |
| `MIR_OP_SIMD_SPLAT` | `verified` | none | splatted SIMD vector |
| `MIR_OP_SIMD_IOTA` | `verified` | constant lane range (`mir_build`) | iota SIMD vector |
| `MIR_OP_SIMD_LOAD` | `verified` | lane bounds check (`simd_verify.c`) | loaded SIMD vector |
| `MIR_OP_SIMD_MASKED_LOAD` | `verified` | zero passthru masked by live lanes | masked SIMD vector |
| `MIR_OP_SIMD_STORE` | `verified` | lane bounds check (`simd_verify.c`) | none |
| `MIR_OP_SIMD_MASKED_STORE` | `verified` | active lane bounds check (`simd_verify.c`) | none |
| `MIR_OP_SIMD_BINOP` | `verified` | per-lane overflow/shift/div interval proof (`simd_verify.c`) | lane-wise SIMD result |
| `MIR_OP_SIMD_CMP` | `verified` | none | SIMD mask vector |
| `MIR_OP_SIMD_UNOP` | `verified` | none | lane-wise SIMD result |
| `MIR_OP_SIMD_SELECT` | `verified` | none (branchless blend) | blended SIMD vector |
| `MIR_OP_SIMD_WIDE` | `verified` | none (exact widening) | widened SIMD vector |
| `MIR_OP_SIMD_NARROW` | `verified` | per-lane range proof or saturating (`simd_verify.c`) | narrowed SIMD vector |
| `MIR_OP_SIMD_SHUFFLE` | `verified` | compile-time lane index bounds (`mir_build`) | shuffled SIMD vector |
| `MIR_OP_SIMD_TBL` | `verified` | per-lane table index proof (`simd_verify.c`) | table-lookup SIMD vector |
| `MIR_OP_SIMD_GATHER` | `verified` | per-lane gather bounds check (`simd_verify.c`) | gathered SIMD vector |
| `MIR_OP_SIMD_SCATTER` | `verified` | per-lane scatter bounds check (`simd_verify.c`) | none |
| `MIR_OP_SIMD_REDUCE` | `verified` | ordered float reduction (no reassoc) | reduced scalar |
| `MIR_OP_SIMD_UNZIP` | `verified` | interleaved load bounds proof (`simd_verify.c`) | deinterleaved SIMD vector |
| `MIR_OP_SIMD_TARGET_INTRIN` | `verified` | `@target` feature gate (`simd_verify.c`) | target intrinsic result |

## Where assumptions come from

Entry requirements are assumed inside a callee and proved at modeled call
sites. Runtime-evaluable entry guards protect applicable exported and
address-taken functions. The caller may use a verified callee's result
contract after accounting for mutation and global effects. Recursive edges
need an established termination measure before their result facts can
support a proof.

The checker also derives facts from branch conditions, counted loop
bounds, explicit invariants and supported struct invariants checked across
construction, calls and exits. Internal assume markers have no source
syntax. Extern and unsafe operations have separate verification policies.
[Track a proof into code generation](../verification/modes.md#follow-facts-into-code-generation)
