# A pointer is not used after a box that one path refilled frees its block

After the paths join, `x` is still `b->p`, whichever path ran. The last `refill` frees that
block.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };

/* Frees b->p and stores a new block there. */
void refill(struct box *b);

int f(struct box *b, int empty) {
    int u = 0;
    int *x = b->p;
    if (empty) {
        refill(b);
        x = b->p;
    }
    refill(b);
    u = x == 0;
    return u;
}
```

```click
verifying "t.c";

resource full(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

extern void refill(struct box* b) {
    owns full(b);
}

int32 f(struct box* b, int32 empty) {
    owns full(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
