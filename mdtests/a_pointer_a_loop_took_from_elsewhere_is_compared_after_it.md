# A pointer a loop assigned is compared after it

The loop head forgets `x` and `b->p`. The invariants say that each is `r` once a pass
has run, and a view shows `r` live.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b, int *r) {
    int *m = make();
    int *x = 0;
    int empty = 0;
    int i = 0;
    while (i < 1) {
        x = r;
        b->p = x;
        empty = m == 0;
        i = i + 1;
    }
    int same = x == r;
    same = b->p == r;
    free(m);
    return same;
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
        owns *b;
        invariant 0 <= i and i <= 1;
        invariant i == 0 or x == r;
        invariant i == 0 or b->p == r;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
