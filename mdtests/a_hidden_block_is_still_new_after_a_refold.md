# A block a resource hides is still new after its resource is folded again

The proof opens `bx(&s)` before the later call and closes it again, so the call gives the hidden pointer another name.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
void fill(struct box *b);
void tick(void);
int f(int *p, int *q) {
    free(p);
    struct box s;
    s.p = 0;
    fill(&s);
    tick();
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

abstract resource token(n: int32);
extern void tick() { owns token(0); }

extern void fill(struct box* b) {
    consumes b->p;
    produces bx(b);
}

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    owns token(0);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(4).entry);
    unfold(bx(&s));
    fold(bx(&s));
    step();
    unfold(bx(&s));
    step_until(function.exit);
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
