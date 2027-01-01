# A freed pointer in a viewed field is refused after a store

The store to `a[1]` leaves `b->p` as it was, so it still holds the freed `p`.
gcc returns 1 at `-O2`, not 7.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; int v; };
int f(struct box *b, int *p, int **a, int *r) {
    free(p);
    a[1] = r;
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
verifying "t.c";
int32 f(struct box* b, int32* p, int32** a, int32* r) {
    views b->p;
    views b->v;
    owns a[0..2];
    requires b->p == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
