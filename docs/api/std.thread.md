# `std.thread`

[Library index](README.md) · [Guide](../concurrency/intro.md) · [Source](../../lib/std/thread.wky)

`import std.thread;`

## Types

- [`pub enum thread_err { out_of_memory, invalid_stack_budget }`](../../lib/std/thread.wky#L11)
- [`pub unique struct task_scope { pub void* raw; pub u64 stack_bytes; }`](../../lib/std/thread.wky#L16)

## Functions

- [`pub fn result<task_scope, thread_err> task_scope_create(u64 stack_bytes)`](../../lib/std/thread.wky#L21)
- [`pub fn void task_scope_cancel(mut task_scope sc, i32 err_code)`](../../lib/std/thread.wky#L30)
- [`pub fn bool task_scope_is_cancelled(task_scope sc)`](../../lib/std/thread.wky#L34)
- [`pub fn i32 task_scope_first_error(task_scope sc)`](../../lib/std/thread.wky#L38)
- [`pub fn i32 task_scope_join_all(take task_scope sc)`](../../lib/std/thread.wky#L42)
