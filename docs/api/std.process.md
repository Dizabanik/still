# `std.process`

[Library index](README.md) · [Guide](../library/processes.md) · [Source](../../lib/std/process.wky)

`import std.process;`

## Types

- [`pub enum proc_err { not_found, permission_denied, invalid_input, embedded_nul, limit_exceeded, timeout, interrupted, io_error }`](../../lib/std/process.wky#L20)
- [`pub enum exit_kind { exited, signaled, other }`](../../lib/std/process.wky#L43)
- [`pub struct exit_status { pub exit_kind kind; pub i32 code; }`](../../lib/std/process.wky#L49)
- [`pub struct capture_result { pub exit_status status; pub u64 stdout_len; pub u64 stderr_len; }`](../../lib/std/process.wky#L54)
- [`pub unique struct child { pub i32 pid; pub i32 stdout_fd; pub i32 stderr_fd; }`](../../lib/std/process.wky#L60)

## Functions

- [`pub fn result<child, proc_err> proc_spawn([]u8 exe, []u8 packed_argv, u32 argc)`](../../lib/std/process.wky#L72)
- [`pub fn result<u64, proc_err> child_read_stdout(mut child c, mut []u8 dst, u64 max_bytes)`](../../lib/std/process.wky#L87)
- [`pub fn result<u64, proc_err> child_read_stderr(mut child c, mut []u8 dst, u64 max_bytes)`](../../lib/std/process.wky#L98)
- [`pub fn result<i32, proc_err> child_kill(mut child c, i32 sig)`](../../lib/std/process.wky#L109)
- [`pub fn result<exit_status, proc_err> child_wait_and_close(take child c)`](../../lib/std/process.wky#L117)
- [`pub fn result<capture_result, proc_err> proc_run_capture([]u8 exe, []u8 packed_argv, u32 argc, mut []u8 stdout_dst, mut []u8 stderr_dst, u32 timeout_ms)`](../../lib/std/process.wky#L137)
