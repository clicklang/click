# A quantifier's `viewable` claim does not borrow an outer cell of the same name

The quantifier rebinds `p`, so the claim is about any pointer equal to `q` and
not about the cell that `r` owns.

```c filename=release.c
#include <stdlib.h>
void release(int *p, int *q) { free(q); }
void f(int *p, int *q) { release(p, q); }
```

```click
verifying "release.c";

resource r(p: int32*, q: int32*) {
    owns p[0..1];
    fact forall (p: int32*) { p == q implies viewable(p[0..1]) };
}

void release(int32* p, int32* q) {
    views r(p, q);
    consumes allocation(q, 4);
    consumes q[0..1];
    requires separate(memory(p[0..1]), memory(((q as (void *)) as (uint8 *))[0..4]));
    requires separate(memory(p[0..1]), memory(q[0..1]));
} by {
    unfold(r(p, q));
    step_until(function.exit);
    close();
}

void f(int32* p, int32* q) {
    consumes r(p, q);
    produces p[0..1];
    consumes allocation(q, 4);
    consumes q[0..1];
    requires separate(memory(p[0..1]), memory(((q as (void *)) as (uint8 *))[0..4]));
    requires separate(memory(p[0..1]), memory(q[0..1]));
    ensures forall (p: int32*) { p == q implies viewable(p[0..1]) };
} by {
    step();
    unfold(r(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: without a covering contained memory resource
```
