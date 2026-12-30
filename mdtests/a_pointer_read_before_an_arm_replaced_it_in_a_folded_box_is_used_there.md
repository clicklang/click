# A pointer read before an arm replaced it in a folded box is used there

Where `c` is not 0 the block that `x` points to went to the box in `e`, so
freeing `b->p` after the `if` leaves it live there.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
};
void tick(void);
int f(struct box *b, struct box *e, int c) {
    int *x = b->p;
    tick();
    if (c != 0) {
        int *t = e->p;
        e->p = b->p;
        b->p = t;
    }
    free(b->p);
    if (c != 0) {
        return x == 0;
    }
    return 0;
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

int32 f(struct box* b, struct box* e, int32 c) {
    owns token();
    consumes bx(b);
    owns bx(e);
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    unfold(bx(b));
    unfold(bx(e));
    branch ensuring {
        owns token();
        owns b->p;
        owns b->p[0..1];
        owns allocation(b->p, 4);
        owns bx(e);
    } {
        true => {
            step(); step(); step(); step();
            fold(bx(e));
        }
        false => {
            fold(bx(e));
        }
    }
    step();
    if c != 0 {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
