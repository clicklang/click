# A new block stored as a call's result is not compared with a pointer that may be stale

`same(n)` is the new block, so storing it has the effect of storing `n`: `a[k]`
may then be to the new block.

```c filename=t.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
int f(int **a, int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *z = a[0];
    a[0] = same(n);
    int d = a[k] == q;
    a[0] = z;
    free(n);
    return d;
}
```

```click
verifying "t.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 f(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
