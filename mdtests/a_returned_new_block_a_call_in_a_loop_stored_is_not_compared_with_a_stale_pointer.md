# A returned new block a call in a loop stored is not compared with a stale pointer

`same(m)` may return the new block, and the loop passes its result to `put`, which
may store it in `b->q`. No new block is in memory before the loop.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
    int n;
};
int *make(void);
int *same(int *p);
void put(struct box *b, int *p);
int f(struct box *b, int *r) {
    int *m = make();
    int *z = same(m);
    b->q = r;
    int i = 0;
    while (i < 1) {
        put(b, z);
        i = i + 1;
    }
    int found = b->q == r;
    free(m);
    return found;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern int32* same(int32* p) {
    ensures 0 == 0;
}

extern void put(struct box* b, int32* p) {
    owns *b;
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
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
