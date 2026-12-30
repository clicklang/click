# A pointer read before calls that kept its box folded outlives another box

The block freed is the one in `c`, so `x` still points to the live one in `b`.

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
    free(c->p);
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
    owns bx(b);
    consumes bx(c);
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    step();
    step();
    unfold(bx(c));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
