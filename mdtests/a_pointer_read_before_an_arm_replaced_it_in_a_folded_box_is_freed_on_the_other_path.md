# A pointer read before an arm replaced it in a folded box is freed on the other path

Where `c` is 0 no arm moved the block that `x` points to, so `free(b->p)` frees
it. The proof splits on `c` as in
`a_pointer_read_before_an_arm_replaced_it_in_a_folded_box_is_used_there.md`,
where `x` is used on the path that moved it.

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
    if (c == 0) {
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
    if c != 0 {
        step_until(function.exit);
        fold(bx(e));
        close();
    } else {
        step_until(function.exit);
        fold(bx(e));
        close();
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
