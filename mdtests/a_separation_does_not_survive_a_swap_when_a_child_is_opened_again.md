# A separation does not survive a swap when a child is opened again

The parent is opened and folded twice in a row, and the child takes the same
name both times. The second write gives the child `w`'s cells, and `z` can
point into them.

```c filename=t.c
struct vec { int *data; int len; int cap; };
void f(struct vec *m, int *z, int *w) {
    m->len = 3;
    m->data = w;
}
```

```click
import click::separation;

resource cells(p: struct vec*) {
    field cap: int32;
    owns *p;
    owns p->data[0..3];
    fact p->cap == cap;
}

resource outer(p: struct vec*) {
    field size: int32;
    owns inner: cells(p);
    fact inner.cap == size;
}

verifying "t.c";

void f(struct vec* m, int32* z, int32* w) {
    owns l: outer(m);
    consumes w[0..3];
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    let { inner: c } = unfold(l);
    unfold(c);
    step();
    fold(c);
    fold(l);
    let { inner: c } = unfold(l);
    unfold(c);
    step();
    fold(c);
    fold(l);
    step_until(function.exit);
    close();
}
```

```expect
fail: did not retain a complete proof
```
