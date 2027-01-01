# A stored new block read at an unknown index is not compared with a pointer that may be stale

`a[k]` is the new block when `k` is 0, and `q` may be a pointer to a block that
was freed earlier.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int *q, int k) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int *z = a[0];
    a[0] = m;
    int d = a[k] == q;
    a[0] = z;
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
fail: a pointer comparison requires both pointers to be live, or one to be null
```
