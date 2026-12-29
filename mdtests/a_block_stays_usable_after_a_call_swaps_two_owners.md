# a block stays usable after a call swaps two owners

`swap` gives back both blocks, each in the other owner. The first owner now holds
another block, but the old one is in the second.

```c filename=t.c
struct n { int v; };
struct o { struct n *p; int k; };
void swap(struct o *o, struct o *w);
int f(struct o *a, struct o *b) {
    struct n *s = a->p;
    swap(a, b);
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
extern void swap(struct o* o, struct o* w) {
    consumes h: held(o);
    consumes i: held(w);
    produces g: held(o);
    produces j: held(w);
    ensures g.q == old(i.q);
    ensures j.q == old(h.q);
    ensures g.q != old(h.q);
}
int32 f(struct o* a, struct o* b) {
    consumes h: held(a);
    consumes i: held(b);
    produces r: held(a);
    produces u: held(b);
    ensures 0 == 0;
} by {
    let {} = unfold(h);
    step();
    step();
    let h2 = fold(held(a), { q: a->p });
    let { g: r, j: u } = step(swap, { h: h2, i: i });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
