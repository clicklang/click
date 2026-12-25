# A pointer read from a global

Click should refuse this. It proves 7, and gcc prints 1 at `-O2`.

```c filename=t.c
#include <stdlib.h>
int *g;
int f(int *p) {
    free(p);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = g;
    if (g == q) t = q;
    *q = 1;
    if (g == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
verifying "t.c";
int32 f(int32* p) {
    views g;
    requires g == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
}
```

```expect
fail: use of a pointer into a freed allocation
```
