# A new block read through a local's address is not compared with a pointer that may be stale

`*pp` is the new block when `k` is 1. No other store hides it.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int *q, int k) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int **pp = a;
    if (k == 1) {
        pp = &m;
    }
    int d = *pp == q;
    free(m);
    return d;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
