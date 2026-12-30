# A pointer known by a resource field stays usable after a call frees another

`end` frees the block in `b`. The one that `s` points to is still held in `a`.

```c filename=t.c
#include <stdlib.h>
struct item { int v; };
struct box { struct item *p; };
void look(struct box *a);
void end(struct box *a);
int f(struct box *a, struct box *b) {
    struct item *s = a->p;
    look(a);
    end(b);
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

int32 f(struct box* a, struct box* b) {
    owns h: held(a);
    consumes g: held(b);
    ensures 0 == 0;
} by {
    unfold(h);
    step();
    step();
    let h = fold(held(a), { q: a->p });
    step(look, { h: h });
    step(end, { h: g });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
