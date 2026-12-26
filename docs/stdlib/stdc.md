# C library calls

A foreign API may take a buffer allocated by libc and expect to free
it there. `stdc` exposes the familiar C functions and their pointer
semantics. The compiler provides declarations such as `malloc`, `free`,
`memcpy`, `memset`, `strlen` and `printf`; `import stdc;` names that
namespace.

```wky
import stdc;

pub fn i32 main() {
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

The program knows the buffer has room for two integers because it supplied
the size to `malloc`. Still cannot recover that extent from `i32*`. The
null check handles allocation failure, and the defer frees a successful
allocation once on scope exit.
When the program itself can own the buffer, [managed allocation](../language-guide/memory-and-errors.md)
lets Still track those responsibilities.

For symbols outside the built-in set, supply the native signature with
`extern "c" fn ...;` or [generate it from the header](../design/c-cpp-interop.md#generate-imports).
