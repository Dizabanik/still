# Text, files, and math

These are source modules in [`lib/std`](../../lib/std). Import the
`.wky` file by path. For example, from a program in a directory next to
`lib/`, write `import "../lib/std/text.wky";`. The installed files live
under `<prefix>/share/whisky/std/`. The file module imports `text.wky` itself.

## Bytes and UTF-8

`ByteBuf` has an owning `data` field and a byte length in `len`.
`Utf8String` has an owning `bytes` field and a byte length in `len`.
Both are `unique struct` values. A plain function parameter borrows them
for the call. Use `move` to transfer ownership to another binding.
The text constructors validate UTF-8. Preserve that invariant when accessing
the fields. Using an owned string does not require a NUL terminator.

| Function | What it returns or checks |
| --- | --- |
| `is_valid_utf8(raw)` | Validation of a byte slice |
| `utf8_from_bytes(raw)`, `utf8_from_buf(raw, n)` | Owned validated text or `TextErr`. The latter reads the first `n` bytes of a slice and rejects lengths outside it. |
| `utf8_from_owner(raw, n)` | Copy and validate bytes from an `owner<u8>`. Requires `unsafe` because the caller supplies the allocation extent. |
| `utf8_from_cstr(ptr, max_len)` | Owned validated text from a C string. Requires unsafe access. Supply a readable terminator at or before `max_len` or enough storage for the check through index `max_len`. |
| `utf8_to_cstr(text)` | A new `ByteBuf` ending in NUL, with the terminator included in its length. Embedded NUL in the input is an error. |
| `utf8_byte_len(text)`, `utf8_codepoint_count(text)` | Bytes or Unicode scalar values, respectively |
| `utf8_codepoint_at_byte(text, index)` | Scalar value at a byte boundary. A continuation-byte index returns an error. |
| `utf8_concat(a, b)` | A newly allocated concatenation or an allocation error |

The text functions reserve `TextErr.AllocFailed` for allocation failure.
The current MIR emitter can trap inside `try_own` before the function
can return that error.

## Paths and files

`path_join(dir, leaf)` inserts the separator where needed and trims redundant
trailing slashes from the base. An absolute leaf replaces the base. An empty
leaf or embedded NUL yields an error.

`file_read_bytes(path, max_bytes)` reads a seekable file and checks its size
against the supplied limit before allocating. `file_read_utf8(path, max_bytes)`
also validates the result as UTF-8. `file_write_bytes(path, data)` writes
`data.len` bytes in binary mode and truncates an existing file. Embedded NUL
bytes are allowed in file data. Callers handle `FsErr` values such as
`IoError`, `TooLarge` and `InvalidUtf8` through `result`.

## Complex numbers and matrices

`Complex32` and `Complex64` are C-layout records with `re` and `im` fields.
The library has `c32_add`, `c32_sub`, `c32_mul` and `c32_conj`, with
`c64_*` counterparts. The 64-bit type also has `c64_abs` and `c64_div`.

Call `matmul_into(mut c, c_rows, c_cols, a, a_rows, a_cols, b, b_rows, b_cols)`
with row-major `[]f64` slices, fixed arrays, or vectors that can be borrowed
as slices. The function borrows `c` exclusively and reads `a` and `b`.
MIR rejects overlapping writable and read-only borrows. The two inputs can
share storage, as in a matrix multiplied by itself.

The function allocates no output buffer. It checks shapes and extents
before modifying `c`. Success is `Ok(0)`. Invalid shapes and short buffers
return `NumErr.InvalidShape` and `NumErr.SizeMismatch`.
