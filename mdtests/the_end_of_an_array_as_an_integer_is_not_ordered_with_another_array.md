# The end of an array, as an integer, is not ordered with another array

`p` is one past the end of `a` and may have the address of `b`. Equality written with `<=`
lets Clang 18.1 at `-O2` take the store through `q` to miss `b[0]` and return 5
([the run](../docs/concepts/c-model-differences.md#the-end-of-an-array)).

```c filename=t.c
#include <stdint.h>
int f(int *a, int n, int *b, int m) {
    int *p = a + n;
    int *q = b + m;
    b[0] = 5;
    if ((uintptr_t)p <= (uintptr_t)q && (uintptr_t)q <= (uintptr_t)p) {
        *q = 7;
        return b[0];
    }
    return 7;
}
```

```click
verifying "t.c";

int32 f(int32* a, int32 n, int32* b, int32 m) {
    views a[0..4];
    owns b[0..4];
    requires n == 4;
    requires m == 0;
    ensures result == 7;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
