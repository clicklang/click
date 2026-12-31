# A pointer is used after one path replaced its block

`refill` frees the block at `b->p`. The path that calls it reads `x` again, and the
other path keeps the old `x`, which nothing has freed there. So `x` is usable
after the two join. A free after the join may be of the block `x` had on either
path, so the second proof does not join them.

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
    u = x == 0;
    return u;
}

int before_a_free(struct box *b, int *q, int empty) {
    int u = 0;
    int *x = b->p;
    if (empty) {
        refill(b);
        x = b->p;
    }
    free(q);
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

int32 before_a_free(struct box* b, int32* q, int32 empty) {
    owns full(b);
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    if empty == 0 {
        branch {
            true => { step(); step(); }
            false => {}
        }
        step();
        step_until(function.exit);
        close();
    } else {
        branch {
            true => { step(); step(); }
            false => {}
        }
        step();
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
