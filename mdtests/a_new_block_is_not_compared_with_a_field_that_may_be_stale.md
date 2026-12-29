# A new block is not compared with a field that may hold a stale pointer

The caller may have freed what `b->p` points to, so no free is seen here.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int f(struct box *b) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = b->p == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(struct box* b) {
    views b->p;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
