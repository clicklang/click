# A freed pointer read from a viewed cell is refused

The free changes no byte of `b->p`, so the cell still holds the freed pointer.
gcc assumes that pointer differs from the new block: when the new block reuses
the address, it returns 1 at `-O2`, not 7.

```c filename=box.c
#include <stdlib.h>
struct box { int *p; };
int f(struct box *b, int *p) {
    free(p);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = b->p;
    if (b->p == q) t = q;
    *q = 1;
    if (b->p == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
verifying "box.c";
int32 f(struct box* b, int32* p) {
    views b->p;
    requires b->p == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
