# A `viewable` claim through a predicate is about the predicate's argument

`live(q)` claims `q[0]`, though the predicate's own parameter is spelled `p`
like the cell that `r` owns. `f` lends `r` to a function that frees `q`, and
was proved to get `live(q)` back.

```c filename=release.c
#include <stdlib.h>
void release(int *p, int *q) { free(q); }
void f(int *p, int *q) { release(p, q); }
```

```click
verifying "release.c";

predicate live(p: int32*) { viewable(p[0..1]) }

resource r(p: int32*, q: int32*) {
    owns p[0..1];
    fact live(q);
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
    ensures live(q);
} by {
    step();
    unfold(r(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: fact claims `viewable(q[0..1])` without a covering contained memory resource
```
