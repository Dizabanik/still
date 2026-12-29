# `std.os`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/os.wky)

`import std.os;`

## Types

- [`pub enum os_err { not_found, buffer_too_small, invalid_input, embedded_nul, permission_denied, io_error }`](../../lib/std/os.wky#L9)
- [`pub enum platform { darwin, linux, other }`](../../lib/std/os.wky#L18)

## Functions

- [`pub fn u32 os_pid()`](../../lib/std/os.wky#L34)
- [`pub fn platform os_platform()`](../../lib/std/os.wky#L38)
- [`pub fn result<u64, os_err> os_env_get_into([]u8 name, mut []u8 dst)`](../../lib/std/os.wky#L46)
- [`pub fn result<u64, os_err> os_getcwd_into(mut []u8 dst)`](../../lib/std/os.wky#L59)
