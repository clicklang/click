# A cell a helper fills in a loop is not usable after the loop frees it

Each pass hands `set` a new block to keep in `b->p`, then frees the block. The
contract of `set` says what the cell holds, so `b->p` is stale after the loop,
as it is when the pass stores the pointer itself.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
void set(struct box *b, int *x);
int f(struct box *b) {
    int i = 0;
    while (i < 3) {
        int *m = make();
        set(b, m);
        free(m);
        i = i + 1;
    }
    return b->p == 0;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern void set(struct box* b, int32* x) {
    owns b->p;
    ensures b->p == x;
}

int32 f(struct box* b) {
    owns *b;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns *b;
        owns i;
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
