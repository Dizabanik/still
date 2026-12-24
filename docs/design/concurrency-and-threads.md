# OS-thread concurrency checks

Use `still --check-concurrency source.wky` to check annotated concurrency
guarantees in MIR. The checker covers supported ownership transfers, lock ordering, and
declared linearizability and progress properties. `thread_send` checks
that a value has a sendable type and an empty origin set. A borrowed view
carries an origin, and single-threaded `Shared<T>` is not sendable.

`@lock_level(N)` names an acquisition level. The checker inspects call
paths for inversions and unreleased locks. `@linearizable(State)` and
`@progress(...)` select further checks on supported synchronized,
lock-free, wait-free or sharded code. The implemented patterns are
exercised in [the concurrency verifier fixtures](../../scripts/test_phase4.py).
A passing progress check applies to those modeled patterns.

## Native runtime and instrumentation

[`wky_concurrency.h`](../../src/runtime/wky_concurrency.h) exposes
C implementations of atomic shared ownership, a bounded pthread channel,
and sharded mutexes. MIR code generation emits calls to runtime entry
points for some operations. Programs using those entry points need to
supply the runtime when linking. The installed `libwky_runtime.a` provides the I/O
runtime.

`--sanitize-thread` attaches the LLVM thread-sanitizer attribute to
MIR-emitted functions. Build and link the instrumentation and platform
TSan runtime as part of the native test. `--meter-mesi <function>` runs a
deterministic contention model. It reports simulated scaling, skew and
false sharing. Use real measurements for hardware throughput.

| Model option | Effect |
| --- | --- |
| `--mesi-cores N` | Cores in the simulation. Defaults to 4. |
| `--mesi-ops N` | Operations per core. Defaults to 256. |
| `--mesi-seed N` | Seed for reproducible simulation inputs. |
| `--mesi-min-scaling F` | Reject scaling efficiency below this threshold. |
| `--mesi-max-skew F` | Reject a shard skew ratio above this threshold. |
| `--mesi-no-false-sharing` | Reject cross-core false-sharing events. |
