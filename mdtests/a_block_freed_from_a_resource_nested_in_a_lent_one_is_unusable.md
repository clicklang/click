# a block freed from a resource nested in a lent one is unusable

`hd` hides the block again under a pointer of its own. Freeing it after `look`
ends what the outer resource hid before the call.

```c filename=owner.c
#include <stdlib.h>
struct box { int *p; };
void look(struct box *e);
int f(struct box *e, int *w) {
    int *x = e->p;
    look(e);
    free(e->p);
    return x == w;
}
```

```click
verifying "owner.c";

resource hd(x: int32*) {
    let r: int32* where r == x;
    owns r[0..1];
    owns allocation(r, 4);
}

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns hd(q);
    fact q != 0;
}

extern void look(struct box* e) { owns bx(e); }

int32 f(struct box* e, int32* w) {
    consumes bx(e);
    produces e->p;
    ensures 0 == 0;
} by {
    unfold(bx(e));
    step();
    step();
    fold(bx(e));
    step();
    unfold(bx(e));
    unfold(hd(e->p));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
