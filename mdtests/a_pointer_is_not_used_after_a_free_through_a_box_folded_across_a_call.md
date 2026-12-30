# A pointer is not used after a free through a box folded across a call

Only `e` is lent, so `b->p` is what it was and the free ends the block at `x`. The
freed block has the name `r` that `hd` gives it.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
void look(struct box *b);
int f(struct box *b, struct box *e) {
    int *x = b->p;
    look(e);
    free(b->p);
    return x == 0;
}
```

```click
verifying "t.c";

resource hd(x: int32*) {
    let r: int32* where r == x;
    owns r[0..1];
    owns allocation(r, 4);
}

resource bx(b: struct box*) {
    owns b->p;
    owns hd(b->p);
}

extern void look(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b, struct box* e) {
    consumes bx(b);
    produces b->p;
    owns bx(e);
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    unfold(bx(b));
    unfold(hd(b->p));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
