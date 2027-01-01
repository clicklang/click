# A call frees a block beside a kept fold

The caller keeps `holding(h)`, which owns another allocation, across the call.
It held both, so `drop` freed a block that is not the fold's, and `s`, which
equals `r`, is a freed pointer. gcc returns 1 at `-O2`, not 7.

```c filename=t.c
#include <stdlib.h>
struct holder { int *d; };
void drop(int *x) { free(x); }
int f(struct holder *h, int *r, int *s) {
    drop(r);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = s;
    if (s == q) t = q;
    *q = 1;
    if (s == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
resource holding(h: struct holder*) {
    owns h->d;
    owns allocation(h->d, 4);
    owns h->d[0..1];
}

verifying "t.c";

void drop(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
}
int32 f(struct holder* h, int32* r, int32* s) {
    owns holding(h);
    consumes r[0..1];
    consumes allocation(r, 4);
    requires s == r;
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
