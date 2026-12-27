# A pool may return the block it was given

The contracts say that `give` keeps `p` and `take` returns what is kept, so
`held` and `p` are one pointer and comparing them is defined.

```c filename=t.c
#include <stdlib.h>
struct pool { int *slot; };
int *take(struct pool *a) { int *p = a->slot; a->slot = 0; return p; }
void give(struct pool *a, int *p) { a->slot = p; }
int f(struct pool *a) {
    int *held = take(a);
    give(a, held);
    int *p = take(a);
    int r = p == held;
    give(a, p);
    return r;
}
```

```click
verifying "t.c";

resource full(a: struct pool*) {
    owns a->slot;
    owns allocation(a->slot, 4);
    owns a->slot[0..1];
}

int32* take(struct pool* a) {
    consumes full(a);
    produces a->slot;
    produces allocation(result, 4);
    produces result[0..1];
    ensures result == old(a->slot);
} by {
    unfold(full(a));
    step_until(function.exit);
}

void give(struct pool* a, int32* p) {
    consumes a->slot;
    consumes allocation(p, 4);
    consumes p[0..1];
    produces full(a);
    ensures a->slot == p;
} by {
    step_until(function.exit);
    fold(full(a));
}

int32 f(struct pool* a) {
    owns full(a);
    ensures result == 1;
}
```

```expect
pass
```
