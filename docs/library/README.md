# Which library do I need?

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

If you know a name already, look it up in the [module index](../api/README.md)
or the [built-ins](../language/builtins.md). If you're deciding how to
structure a program, start with who supplies the storage.

* Already have a buffer? [Read into it](streams.md), [parse a message](services.md#network-and-http)
  or [split it into pieces](../sequences/reference.md).
* Need to keep the result? [Own a string or JSON document](data.md),
  [grow a vector](collections.md) or [build an index](maps.md).
* Need to cap allocations? [Use a fixed arena](allocators.md) or
  [provide a collection allocator](collections.md#containers-with-an-explicit-allocator).

## Running a library example

Save the example as `sample.wky`. Try `wky run sample.wky` or,
for a collection of functions without a `main`, `wky check sample.wky`.
The default check includes imported code. For instance, a vector may
grow by calling an allocator that traps on failure.

To try the library's API in that case, use `wky run --contracts sample.wky`
or `wky check --contracts sample.wky`. This still checks declared
contracts. For a program that must handle allocation failure, see
[fallible allocation](allocators.md) and [proof modes](../verification/modes.md).

## Source imports and native libraries

Use a dotted name to load a module shipped with Still. The same import works
from a checkout, an installed compiler, or a program in another directory.

| Declaration | Names you can use |
| --- | --- |
| `import std.json;` | `std.json.json_parse` and `json_parse` |
| `import std.json as js;` | `js.json_parse` and `js.json_doc` |
| `from std.json import json_parse, json_err as parse_error;` | `json_parse` and `parse_error` |

Use an alias to show which module a name comes from. Use a selective import
when a file uses only a few of the module's public functions, types, or
constants. The same library module can be imported in several files.
For a project source file, use a quoted path such as `import "support.wky";`,
relative to the file containing the import.

Still supplies the native archives used by standard modules when it links
the program. If you emit an object and link it yourself, include the
archives used by that object. For example, code that calls `tcp_connect4`
uses `wky_net_posix`.

| Need | Module and link requirements |
| --- | --- |
| Caller-supplied storage, bit helpers, formatting and verification predicates | [`lib/core`](../../lib/core). Start here when a core operation must avoid heap allocation. |
| Allocator policies, arenas, growable formatting buffers | [Allocators and arenas](allocators.md). Keep the provider or arena live while its clients use the storage. |
| Vectors and searching/sorting | [`std.vec` and `std.algo`](collections.md) |
| Explicit allocation contexts and container backends | [`lib/collections`](collections.md#containers-with-an-explicit-allocator). Backend archives include `wky_col_alloc`, `wky_kama` and `wky_absl`. |
| UTF-8, numeric helpers, JSON, files and paths | [Text, files, and math](data.md). The capability-based file APIs use `wky_fs_posix`. |
| Buffered descriptor and in-memory I/O | [Streams](streams.md). Descriptor I/O uses `wky_fs_posix`. |
| Argument access and subprocesses | [Process APIs](processes.md). Subprocesses use `wky_sys_posix`. |
| Time, OS information, deterministic random numbers, encoding and logging | [Host services](services.md). Native service calls use `wky_sys_posix` as applicable. |
| Threads and synchronization | [`std/sync.wky` and `std/thread.wky`](../concurrency/checks.md), backed by `wky_concurrency` |
| TCP, UDP and HTTP message heads | [Networking](services.md#network-and-http). Sockets use `wky_net_posix`. |
| C library calls | [`stdc`](../interop/libc.md) and [C interop](../interop/c.md) |

The module index shows declarations in the shipped Whisky sources.
Some conveniences are implemented directly in Still. For example
`std.vec` has only a couple of source functions. [The vector guide](collections.md)
also covers the methods the compiler supplies.
