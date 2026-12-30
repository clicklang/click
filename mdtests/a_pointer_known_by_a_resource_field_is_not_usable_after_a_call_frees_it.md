# A pointer known by a resource field is not usable after a call frees it

`look` says only that the field `h.q` stays the same, and the resource says that
`a->p` is `q`. So `end` frees the block that `s` points to.

```c filename=t.c
#include <stdlib.h>
struct item { int v; };
struct box { struct item *p; };
void look(struct box *a);
void end(struct box *a);
int f(struct box *a) {
    struct item *s = a->p;
    look(a);
    end(a);
    return s == 0;
}
```

```click
verifying "t.c";

resource held(o: struct box*) {
    field q: struct item*;
    owns o->p;
    owns o->p->v;
    owns allocation(o->p, 4);
    fact o->p == q;
}

extern void look(struct box* a) {
    owns h: held(a);
    ensures h.q == old(h.q);
}

extern void end(struct box* a) {
    consumes h: held(a);
}

int32 f(struct box* a) {
    consumes h: held(a);
    ensures 0 == 0;
} by {
    unfold(h);
    step();
    step();
    let h = fold(held(a), { q: a->p });
    step(look, { h: h });
    step(end, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
