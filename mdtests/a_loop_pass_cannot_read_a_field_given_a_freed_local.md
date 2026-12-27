# A loop pass cannot read a field given a freed local

The block `m` points to is freed before the loop and in each pass. A pass stores
the old `m` in `b->p` before it gets a new block, so the next pass would compare
a pointer into a freed one. The unknown value `m` has at the start of a pass
stays marked as one that may be freed when it is stored.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b) {
    int empty = 0;
    int *m = make();
    free(m);
    int i = 0;
    while (i < 2) {
        empty = b->p == 0;
        b->p = m;
        m = make();
        free(m);
        i = i + 1;
    }
    return empty;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b) {
    owns *b;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the next pass of the loop may read a pointer cell that
```
