# A call given a named resource that hides a block is refused

`end` may free the block that `held_box` hides. A named resource stays folded at
a call, so the block has no name to record as freed, and nothing would stop the
comparison of `x` afterwards.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; int v; };
void end(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    end(b);
    return x == 0;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    field v: int32;
    let q: int32* where b->p == q;
    owns b->p;
    owns b->v;
    fact b->v == v;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void end(struct box* b) { consumes h: held_box(b); }

int32 f(struct box* b) {
    consumes h: held_box(b);
} by {
    unfold(h);
    step();
    step();
    let h = fold(held_box(b), { v: b->v });
    step(end, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: could not inspect input allocation effects at call
```
