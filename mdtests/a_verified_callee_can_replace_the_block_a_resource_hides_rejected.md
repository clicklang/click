# A verified callee can replace the block a resource hides

`renew` gives `bb(b)` back around a new block, so a caller cannot take `b->p` to
be what it was. `f` returns 0 whenever `malloc` succeeds.

```c filename=renew.c
#include <stdint.h>
#include <stdlib.h>
struct box { int *p; };
void renew(struct box *b) {
    int *n = malloc(4);
    if (n == 0) { return; }
    *n = 7;
    int *o = b->p;
    b->p = n;
    free(o);
}
int f(struct box *b) {
    uintptr_t before = (uintptr_t)b->p;
    renew(b);
    uintptr_t after = (uintptr_t)b->p;
    return before == after;
}
```

```click
verifying "renew.c";

resource cell(q: int32*) {
    owns q[0..1];
    owns allocation(q, 4);
}

resource bb(b: struct box*) {
    owns *b;
    let q: int32* where b->p == q;
    owns cell(q);
}

void renew(struct box* b) { owns bb(b); } by {
    unfold(bb(b));
    unfold(cell(b->p));
    step();
    step();
    if n == 0 {
        step_until(function.exit);
        fold(cell(b->p));
        fold(bb(b));
        close();
    } else {
        step_until(function.exit);
        fold(cell(b->p));
        fold(bb(b));
        close();
    }
}

int32 f(struct box* b) {
    owns bb(b);
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```
