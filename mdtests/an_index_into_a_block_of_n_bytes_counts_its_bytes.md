# An index into a block of `n` bytes counts its bytes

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
    requires 0 < n;
    requires 0 <= i and i * 4 <= n;
    ensures result == 0;
}
```

```expect
pass
```
