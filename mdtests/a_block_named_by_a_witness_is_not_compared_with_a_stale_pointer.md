# A block a resource names by a witness is not compared with a pointer that may be stale

The call returns the block inside `bx(&s)`, whose witness and `s.p` are two names of it.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
void fill(struct box *b);
int f(int *p, int *q) {
    free(p);
    struct box s;
    s.p = 0;
    fill(&s);
    int d = q == s.p;
    free(s.p);
    return d;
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

extern void fill(struct box* b) {
    consumes b->p;
    produces bx(b);
}

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    step();
    unfold(bx(&s));
    step_until(function.exit);
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
