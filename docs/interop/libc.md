# When a C library owns the memory

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

Who frees an allocation returned by C? Find that out before choosing
a Whisky type to hold it. In this example we make the allocation with
`malloc` ourselves, which gives us a convenient place to register `free`.

The sum printed by `wky run --contracts pair.wky` is `42`.
We're responsible for checking that the allocation is large enough
for both pointer accesses.

<!-- run: 42 -->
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
When the program itself can own the buffer, [managed allocation](../ownership/intro.md)
lets Still track those responsibilities.

For symbols outside the built-in set, supply the native signature with
`extern "c" fn ...;` or [generate it from the header](c.md#generate-imports).

## Names with built-in C declarations

* Memory and strings include `malloc`, `calloc`, `realloc`, `free`,
  `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strcmp`, `strncmp`,
  `strcpy`, `strncpy`, `strcat`, `strstr` and `strchr`.
* Streams and descriptors include `printf`, `fprintf`, `sprintf`,
  `snprintf`, `scanf`, `puts`, `putchar`, `fopen`, `fclose`, `fflush`,
  `fread`, `fwrite`, `fseek`, `ftell`, `read`, `write` and `close`.
* Process and filesystem names include `exit`, `abort`, `getenv`,
  `system`, `remove`, `unlink` and `rmdir`.
* Numeric helpers include `atoi`, `atol`, `strtol`, `strtod`, `abs`,
  `labs`, `sqrt`, `sin`, `cos`, `tan`, `fabs`, `floor`, `ceil`, `round`,
  `log`, `exp`, `pow`, `fmin`, `fmax` and `fmod`.

Check [the declarations Still uses](../../src/mir/mir_build/call_helpers.c)
against the platform header. A symbol resolving at link time doesn't
establish that your argument layout, format string or return type is correct.
