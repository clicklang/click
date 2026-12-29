# a block is not usable after a call replaces it in a nested resource

The resource names the block it holds as an argument, and the `fact` that ties
the cell `o->p` to it is in a resource inside. `t` is the old block, which the
call did not give back.

```c filename=t.c
struct n { int v; };
struct o { struct n *p; int k; };
void set(struct o *o, struct n *q, struct n *t);
int f(struct o *a, struct n *q, struct n *t) {
    struct n *s = a->p;
    set(a, q, t);
    return s == q;
}
```

```click
verifying "t.c";
resource inner(o: struct o*, q: struct n*) {
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p == q;
    fact q != 0;
}
resource held(o: struct o*, q: struct n*) { owns inner(o, q); }
extern void set(struct o* o, struct n* q, struct n* t) {
    consumes held(o, t);
    requires q != 0;
    consumes *q;
    consumes allocation(q, 4);
    produces held(o, q);
}
int32 f(struct o* a, struct n* q, struct n* t) {
    consumes held(a, t);
    produces held(a, q);
    requires q != 0;
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    unfold(held(a, t));
    unfold(inner(a, t));
    step();
    step();
    fold(inner(a, t));
    fold(held(a, t));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
