# A block still folded in a resource is not compared with a pointer that may be stale

`fill` returns a new block inside `box_block(&s)`. The comparison is refused
before the `unfold` as it is after it: opening a resource does not change what
the C compares. `a_block_folded_since_entry_is_compared_with_any_pointer.md` is
the control.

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

resource box_block(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void fill(struct box* b) {
    consumes b->p;
    produces box_block(b);
}

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(5).entry);
    unfold(box_block(&s));
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
