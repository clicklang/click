# A freed pointer reached through a call and an offset is refused

`u` equals `r`, and `r` is `p + 1`, so two equalities lie between `u` and the
freed block. gcc assumes `u` differs from the new block's `z`: when the new
block reuses the address, it returns 1 at `-O2`, not 7.

```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int f(int *p, int *r) {
    int *u = id(r);
    free(p);
    int *q = malloc(12);
    if (q == 0) return 7;
    int *z = q + 1;
    int *t = u;
    if (u == z) t = z;
    *z = 1;
    if (u == z) *t = 7; else *z = 7;
    int x = *z;
    free(q);
    return x;
}
```

```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32 f(int32* p, int32* r) {
    requires r == p + 1;
    consumes p[0..3];
    consumes allocation(p, 12);
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
