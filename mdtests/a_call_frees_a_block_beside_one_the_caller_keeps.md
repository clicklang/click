# A call frees a block beside one the caller keeps

`drop` consumes `r`'s allocation and returns none, so it freed the block. The
caller held `p`'s allocation at the same time, so `p` cannot be that block, and
`s`, which equals `r`, is a freed pointer. gcc returns 1 at `-O2`, not 7.

```c filename=t.c
#include <stdlib.h>
void drop(int *x) { free(x); }
int f(int **a, int *p, int *r, int *s) {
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
verifying "t.c";
void drop(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
}
int32 f(int32** a, int32* p, int32* r, int32* s) {
    views a[0];
    owns p[0..1];
    owns allocation(p, 4);
    consumes r[0..1];
    consumes allocation(r, 4);
    requires s == r;
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
