# A freed pointer is followed whichever way its equality is written

As `a_freed_pointer_reached_through_a_call_and_an_offset_is_refused.md`, with the
precondition written `p + 1 == r`. gcc -O2 returns 1 from `f(p, p + 1)`.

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
    requires p + 1 == r;
    consumes p[0..3];
    consumes allocation(p, 12);
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
