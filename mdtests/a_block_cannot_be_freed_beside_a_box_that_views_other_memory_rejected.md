# A block cannot be freed beside a box that views other memory

The box only views `b->other[0]`, which nothing says is apart from the block at `r`.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; int *other; };
int f(struct box *b, int *r) {
    free(r);
    return 0;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns b->other;
    views b->other[0..1];
    owns q[0..1];
    owns allocation(q, 4);
}

int32 f(struct box* b, int32* r) {
    owns held_box(b);
    requires r != 0;
    requires aligned(r, 4);
    consumes r[0..1];
    consumes allocation(r, 4);
    ensures 0 == 0;
}
```

```expect
fail: resource would remain usable after its allocation is freed
```
