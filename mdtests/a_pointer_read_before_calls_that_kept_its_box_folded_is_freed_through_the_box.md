# A pointer read before calls that kept its box folded is freed through the box

`tick` is not handed the box, and `*n` is no part of it, so `b->p` is still `x`
when it is freed.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
};
void tick(void);
int f(struct box *b, struct box *c, int *n) {
    int *x = b->p;
    tick();
    *n = 1;
    tick();
    free(b->p);
    return x == 0;
}
```

```click
verifying "t.c";

abstract resource token();

resource bx(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

extern void tick() {
    owns token();
}

int32 f(struct box* b, struct box* c, int32* n) {
    owns token();
    owns n[0..1];
    consumes bx(b);
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    step();
    step();
    unfold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
