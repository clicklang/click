# A pointer read before a store to folded memory is not usable after the free

`c->n` is inside `counted(c)` again when `b->p` is freed. The store to it left
`b->p` alone, so the block freed is the one at `x`.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
};
struct count {
    int n;
};
int f(struct box *b, struct count *c) {
    int *x = b->p;
    c->n = 1;
    free(b->p);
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

int32 f(struct box* b, struct count* c) {
    owns counted(c);
    consumes bx(b);
    produces b->p;
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    unfold(counted(c));
    step();
    fold(counted(c));
    unfold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
