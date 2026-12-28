# A new block a loop moved is not compared with a stale pointer

The loop copies the new block's pointer from `b->p` to `b->q`. Nothing shows that
`r` points to a live object, so the two are not compared. The second loop stores
no pointer, which does not undo the first.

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
        b->q = b->p;
        i = i + 1;
    }
    i = 0;
    while (i < 1) {
        b->n = i;
        i = i + 1;
    }
    i = b->q == r;
    free(m);
    return i;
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
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(loop(1).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
