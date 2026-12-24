# C library calls

`stdc` gives access to built-in declarations for common C functions such as
`malloc`, `free`, `memcpy`, `memset`, `strlen`, and `printf`. `import stdc;`
is accepted as a namespace marker. The compiler supplies the declarations.

```wky
import stdc;

fn i32 main() {
    unsafe {
        i32* values = stdc.malloc(sizeof(i32) * 2);
        if (!values) { return 1; }
        defer stdc.free(values);
        values[0] = 20;
        values[1] = 22;
        println("{values[0] + values[1]}");
    }
    return 0;
}
```

Use these calls in an unsafe context. Check allocation failure before using
a pointer and free it with its matching deallocator. Keep the allocation
length yourself when indexing. `--bounds-check=safe` cannot infer the size
of a raw allocation. Use [managed storage](../language-guide/memory-and-errors.md)
when you want Whisky to own the buffer.

For a foreign function outside the built-in set, declare the actual
signature with `extern "c" fn ...;` or
[generate it from the header](../design/c-cpp-interop.md#generate-imports).
A `stdc` name alone cannot tell the compiler a C function's signature.
