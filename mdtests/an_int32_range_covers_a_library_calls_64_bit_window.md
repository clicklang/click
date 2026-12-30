# An `int32` range covers a library call's 64-bit window

`memset` takes a `size_t`, so it asks for `(b + pos)[0u64..(size as uint64)]`. An
`int32` range whose bounds are not negative counts the same elements in 64 bits.

```c filename=window.c
#include <string.h>
void f(char *b, int pos, int size, int n) { memset(b + pos, 0, size); }
```

```click
verifying "window.c";

void f(char *b, int32 pos, int32 size, int32 n) {
    requires b != 0;
    requires 0 <= pos and pos < n;
    requires 0 < size;
    requires to_integer(size as uint64) <= to_integer((n as uint64) - (pos as uint64));
    owns uninitialized(b[0..n]);
}
```

```expect
pass
```
