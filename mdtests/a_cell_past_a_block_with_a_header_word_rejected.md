# A cell past a block with a header word is refused

With `i == n + 1` the sum is two cells past the last one.

```c filename=run.c
#include <stdlib.h>
int f(int n, int i) {
    int *p = malloc(4 + n * 4);
    if (p == 0) return 0;
    int *y = p + 1 + i;
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 n, int32 i) {
    requires 0 < n and n <= 1000;
    requires 0 <= i and i <= n + 1;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
