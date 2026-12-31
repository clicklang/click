# A pointer a store replaced in a box outlives the new block

The store through `d` surely wrote `b->p`, so the block freed is the one at `y` and
not the one `b->p` held before.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
};
struct count {
    int n;
};
int f(struct box *b, struct box *d, int *y, struct count *c) {
    int *x = b->p;
    d->p = y;
    c->n = 1;
    free(b->p);
    b->p = x;
    return x == 0;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

resource counted(c: struct count*) {
    owns c->n;
}

int32 f(struct box* b, struct box* d, int32* y, struct count* c) {
    requires d == b;
    owns counted(c);
    owns bx(b);
    consumes y[0..1];
    consumes allocation(y, 4);
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    step();
    unfold(counted(c));
    step();
    fold(counted(c));
    step();
    step();
    fold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
