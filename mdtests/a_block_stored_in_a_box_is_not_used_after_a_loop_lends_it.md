# A block stored in a box is not used after a loop lends it

`look` may free the block that the function stored in the box. The box was folded
around `r`, which is not a name of its own.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
void look(struct box *b);
int f(struct box *b, int *r) {
    free(b->p);
    b->p = r;
    int i = 0;
    while (i < 2) {
        look(b);
        i = i + 1;
    }
    return r == 0;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void look(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b, int32* r) {
    owns bx(b);
    consumes r[0..1];
    consumes allocation(r, 4);
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        owns bx(b);
        maintain by {
            step();
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
