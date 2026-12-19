# Text, files, paths, and numerical library APIs

## Text, bytes, and C-string conversions (`lib/std/text.wky`)

- `ByteBuf { owner<u8> data; i64 len; }`: owned arbitrary bytes (embedded NUL
  allowed). Freed automatically at scope exit; move explicitly or clone.
- `Utf8String { owner<u8> bytes; i64 len; }`: owned buffer guaranteed to contain
  valid UTF-8 (RFC 3629). No implicit NUL terminator is assumed or appended.
- `utf8_from_bytes([]u8)` / `utf8_from_buf(ref<u8>, i64)`: strictly rejects
  lone continuations, overlong 2/3/4-byte encodings, UTF-16 surrogates
  (`U+D800..U+DFFF`), scalar values above `U+10FFFF`, and truncated sequences
  with `TextErr.InvalidUtf8`.
- `utf8_from_cstr(u8*, i64 max_len)` (`unsafe`): validates non-null pointer,
  bounds search to `max_len`, copies into an owned `Utf8String`, and validates
  UTF-8.
- Indexing units are explicit: `utf8_byte_len` returns byte length,
  `utf8_codepoint_count` returns Unicode scalar count, and
  `utf8_codepoint_at_byte` rejects out-of-range or mid-sequence byte indices.
- `utf8_to_cstr(@borrow Utf8String*)`: rejects embedded NUL (`0x00`) with
  `TextErr.EmbeddedNul`; otherwise returns a newly allocated `ByteBuf` of
  length `len + 1` with trailing NUL owned by the caller.

## Paths and files (`lib/std/fs.wky`)

- `path_join(@borrow Utf8String* dir, @borrow Utf8String* leaf)`: collapses
  redundant trailing slashes, replaces `dir` when `leaf` is absolute, and
  rejects empty leaves (`FsErr.InvalidPath`) or embedded NUL
  (`FsErr.EmbeddedNul`).
- `file_write_bytes` / `file_read_bytes` / `file_read_utf8`: accept explicit
  `max_bytes` limits (`FsErr.TooLarge`), copy bytes through temporary C
  buffers allocated with `malloc` and freed on every exit path before returning
  (never decaying managed `owner<u8>` to raw pointers), preserve embedded NUL
  in binary mode, and validate UTF-8 strictly in `file_read_utf8`
  (`FsErr.InvalidUtf8`).

## Complex arithmetic and `matmul_into` (`lib/std/math.wky`)

- `Complex64` and `Complex32` are `@c_layout` value types (`re`, `im`).
  `c64_div` uses Smith's scaled formula and `c64_abs` scales by the larger
  component to prevent intermediate overflow/underflow at extreme exponents
  (such as `1e200 + 1e200i`).
- `matmul_into(c, c_rows, c_cols, a, a_rows, a_cols, b, b_rows, b_cols)` is
  marked `@noalloc` (zero heap allocations) and executes in cache-friendly
  row-major `i-k-j` order using default strict IEEE 754 floating-point rules
  (no implicit contraction or reassociation).
- Validation before writing:
  1. Negative or incompatible dimensions return `NumErr.InvalidShape`.
  2. Overflow-safe extent checks against `mem_len` return `NumErr.SizeMismatch`.
  3. Built-in `ref_overlaps(c, a)` and `ref_overlaps(c, b)` reject exact and
     partial sub-slice destination overlap with `NumErr.AliasOverlap`, while
     allowing `a` and `b` to alias each other (`matmul_into(c, a, a)`).
