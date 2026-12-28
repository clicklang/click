# A new block returned in a record is not compared with a pointer that may be stale

The record `wrap` returns may hold the block the call was given, although an
earlier store already left a new block in memory.

```c filename=t.c
#include <stdlib.h>
struct pair {
    int *p;
    int n;
};
struct pair wrap(int *p) {
    struct pair v;
    v.p = p;
    v.n = 1;
    return v;
}
int f(int **a, int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *z = a[0];
    a[0] = n;
    struct pair w = wrap(n);
    int d = w.p == q;
    a[0] = z;
    free(n);
    return d;
}
```

```click
verifying "t.c";

struct pair wrap(int32* p) {
    ensures result.n == 1;
}

int32 f(int32** a, int32* q) {
    owns a[0..1];
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
