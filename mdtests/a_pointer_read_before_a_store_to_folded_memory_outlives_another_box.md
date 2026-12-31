# A pointer read before a store to folded memory outlives another box

The block freed is the one in `d`, so `x` still points to the live one in `b`.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
};
struct count {
    int n;
};
int f(struct box *b, struct box *d, struct count *c) {
    int *x = b->p;
    c->n = 1;
    free(d->p);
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

int32 f(struct box* b, struct box* d, struct count* c) {
    owns counted(c);
    owns bx(b);
    consumes bx(d);
    produces d->p;
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    unfold(counted(c));
    step();
    fold(counted(c));
    unfold(bx(d));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
