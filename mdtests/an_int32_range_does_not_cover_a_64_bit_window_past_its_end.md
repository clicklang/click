# An `int32` range does not cover a 64-bit window past its end

Nothing bounds `pos + size` by `n`.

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
    owns uninitialized(b[0..n]);
}
```

```expect
fail: missing resource fact `owns b[pos][0u64..(size as uint64)]`
```
