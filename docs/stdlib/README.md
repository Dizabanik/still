# Library map

Some Whisky library calls are available in any source file. For example,
`println` and `std.process.arg_at` need no import. Other APIs live in
Whisky source modules, sometimes backed by a native archive.

## Source imports and native libraries

`std.vec`, `std.algo`, `std.text`, `std.sync` and the generic
collection modules use named imports. For a module shipped as source,
import a path relative to the importing file. From a file in the
repository root, for example, write
`import "lib/std/json.wky";`. An installation places these files under
`<prefix>/share/whisky/`.

Consider a program that calls `tcp_connect4`. Its source import gives
Still the Whisky wrapper and its signature, but the object will still
refer to a native socket implementation. The link needs
`-L build-cmake -l wky_net_posix` in a checkout, or the corresponding
installed library directory.

| Need | Module and link requirements |
| --- | --- |
| Caller-supplied storage, bit helpers, formatting and verification predicates | [`lib/core`](../../lib/core). Start here when a core operation must avoid heap allocation. |
| Allocator policies, arenas, growable formatting buffers | [Allocators and arenas](allocators.md). Keep the provider or arena live while its clients use the storage. |
| Vectors and searching/sorting | [`std.vec` and `std.algo`](collections.md) |
| Explicit allocation contexts and container backends | [`lib/collections`](collections.md#containers-with-an-explicit-allocator). Backend archives include `wky_col_alloc`, `wky_kama` and `wky_absl`. |
| UTF-8, numeric helpers, JSON, files and paths | [Text, files, and math](text-fs-math.md). The capability-based file APIs use `wky_fs_posix`. |
| Buffered descriptor and in-memory I/O | [Streams](std-io.md). Descriptor I/O uses `wky_fs_posix`. |
| Argument access and subprocesses | [Process APIs](std-process.md). Subprocesses use `wky_sys_posix`. |
| Time, OS information, deterministic random numbers, encoding and logging | [Host services](services.md). Native service calls use `wky_sys_posix` as applicable. |
| Threads and synchronization | [`std/sync.wky` and `std/thread.wky`](../design/concurrency-and-threads.md), backed by `wky_concurrency` |
| TCP, UDP and HTTP message heads | [Networking](services.md#network-and-http). Sockets use `wky_net_posix`. |
| C library calls | [`stdc`](stdc.md) and [C interop](../design/c-cpp-interop.md) |
