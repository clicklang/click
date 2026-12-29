# a block is not usable after a setter replaces it

`set` frees the block in `*o` and stores the one at `q`. Its contract says so of
the resource's field, `g.q == q`; that the cell `o->p` holds that block is a
`fact` of the resource. The two blocks were separate, so the old one did not
come back.

```c filename=t.c
#include <stdlib.h>
struct n { int v; };
struct o { struct n *p; int k; };
void set(struct o *o, struct n *q) {
    free(o->p);
    o->p = q;
}
int f(struct o *a, struct n *q) {
    struct n *s = a->p;
    set(a, q);
    return s == 0;
}
```

```click
verifying "t.c";
resource held(o: struct o*) {
    field q: struct n*;
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p == q;
    fact q != 0;
}
void set(struct o* o, struct n* q) {
    consumes h: held(o);
    requires q != 0;
    consumes *q;
    consumes allocation(q, 4);
    produces g: held(o);
    ensures g.q == q;
} by {
    let {} = unfold(h);
    have separate(memory(*(o->p)), memory(*q)) by { close(); }
    step();
    step();
    let g = fold(held(o), { q: q });
    step_until(function.exit);
    close();
}
int32 f(struct o* a, struct n* q) {
    consumes h: held(a);
    produces r: held(a);
    requires q != 0;
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    let {} = unfold(h);
    step();
    step();
    let h2 = fold(held(a), { q: a->p });
    let { g: r } = step(set, { h: h2 });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
