# A pointer read at a symbolic index

Click should refuse this. It proves 7, and gcc prints 1 at `-O2`.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int i, int *p) {
    free(p);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = a[i];
    if (a[i] == q) t = q;
    *q = 1;
    if (a[i] == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
verifying "t.c";
int32 f(int32** a, int32 i, int32* p) {
    views a[0..3];
    requires 0 <= i and i < 3;
    requires a[i] == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
}
```

```expect
fail: use of a pointer into a freed allocation
```
