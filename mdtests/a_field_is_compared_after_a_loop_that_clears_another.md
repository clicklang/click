# A field is compared after a loop that clears another

The loops store null and integers, never the new block's pointer, and no arm of
the `if` touches `b->q`. So `b->q` still holds `r`, which is no new block, though
`b->p` held one.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
    int n;
};
int *make(void);
int f(struct box *b, int *r) {
    int *m = make();
    b->p = m;
    b->q = r;
    int i = 0;
    while (i < 1) {
        b->n = i;
        i = i + 1;
    }
    i = 0;
    while (i < 1) {
        free(m);
        b->p = 0;
        i = i + 1;
    }
    return b->q == r;
}
int g(struct box *b, int *r, int c) {
    int *m = make();
    b->p = m;
    b->q = r;
    int i = 0;
    while (i < 1) {
        b->n = i;
        i = i + 1;
    }
    if (c) {
        b->n = 7;
    }
    free(m);
    b->p = 0;
    return b->q == r;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b, int32* r) {
    owns *b;
    views r[0..1];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        invariant b->q == r;
        decreases 1 - i;
    }
    step_until(loop(1).entry);
    loop {
        invariant 0 <= i and i <= 1;
        invariant b->q == r;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}

int32 g(struct box* b, int32* r, int32 c) {
    owns *b;
    views r[0..1];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        invariant b->q == r;
        decreases 1 - i;
    }
    branch ensuring { fact b->q == r; } {
        true => { step(); }
        false => { }
    }
    step_until(statement(8).entry);
    have b->q == r by { close(); }
    have viewable(b->q[0..1]) by { rewrite(b->q, r); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
