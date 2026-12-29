# `std.http`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/http.wky)

`import std.http;`

## Types

- [`pub enum http_err { malformed, header_too_large, too_many_headers, body_too_large, duplicate_content_length, unsupported_transfer_encoding, invalid_header_byte, buffer_too_small, invalid_status }`](../../lib/std/http.wky#L6)
- [`pub struct span { pub u64 off; pub u64 len; }`](../../lib/std/http.wky#L18)
- [`pub struct http_request_head { pub span method; pub span target; pub u64 header_count; pub u64 content_length; pub u64 body_off; pub bool has_content_length; }`](../../lib/std/http.wky#L23)
- [`pub struct http_response_head { pub u16 status; pub span reason; pub u64 header_count; pub u64 content_length; pub u64 body_off; pub bool has_content_length; }`](../../lib/std/http.wky#L32)

## Functions

- [`@noalloc pub fn result<http_request_head, http_err> http_parse_request_head([]u8 buf, u64 max_hdr_bytes, u64 max_headers, u64 max_body_bytes)`](../../lib/std/http.wky#L157)
- [`@noalloc pub fn result<http_response_head, http_err> http_parse_response_head([]u8 buf, u64 max_hdr_bytes, u64 max_headers, u64 max_body_bytes)`](../../lib/std/http.wky#L205)
- [`@noalloc pub fn result<u64, http_err> http_write_request_into(mut []u8 dst, []u8 method, []u8 target, []u8 host, []u8 body)`](../../lib/std/http.wky#L281)
- [`@noalloc pub fn result<u64, http_err> http_write_response_into(mut []u8 dst, u16 status, []u8 reason, []u8 content_type, []u8 body)`](../../lib/std/http.wky#L302)
