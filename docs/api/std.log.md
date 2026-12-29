# `std.log`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/log.wky)

`import std.log;`

## Types

- [`pub enum log_level { trace, debug, info, warn, error, off }`](../../lib/std/log.wky#L5)
- [`pub enum log_err { filtered, buffer_too_small }`](../../lib/std/log.wky#L14)
- [`pub struct log_buffer { pub log_level min_level; pub u64 pos; }`](../../lib/std/log.wky#L19)

## Functions

- [`@noalloc pub fn log_buffer log_buffer_new(log_level min_level)`](../../lib/std/log.wky#L36)
- [`@noalloc pub fn bool log_enabled(log_buffer lg, log_level lv)`](../../lib/std/log.wky#L41)
- [`@noalloc pub fn result<u64, log_err> log_msg(mut log_buffer lg, mut []u8 dst, log_level lv, []u8 msg)`](../../lib/std/log.wky#L130)
- [`@noalloc pub fn result<u64, log_err> log_kv_u64(mut log_buffer lg, mut []u8 dst, log_level lv, []u8 msg, []u8 key, u64 val)`](../../lib/std/log.wky#L145)
- [`@noalloc pub fn result<u64, log_err> log_kv_str(mut log_buffer lg, mut []u8 dst, log_level lv, []u8 msg, []u8 key, []u8 val)`](../../lib/std/log.wky#L166)
