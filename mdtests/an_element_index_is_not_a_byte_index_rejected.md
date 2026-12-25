# An element index is not a byte index

`malloc(n)` holds `n` bytes, and `i <= n` lets `p + i` go `4 * n` bytes in.

```c filename=run.c
#include <stdlib.h>
int f(int n, int i) {
    int *p = malloc(n);
    if (p == 0) return 0;
    int *y = p + i;
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 n, int32 i) {
    requires 0 < n and n <= 1000;
    requires 0 <= i and i <= n;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
