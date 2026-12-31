# Cells after a header word stay in their block

A block of `4 + n * 4` bytes holds a header word and `n` cells. `p + 1 + n` is one past its end.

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
    requires 0 <= i and i <= n;
    ensures result == 0;
}
```

```expect
pass
```
