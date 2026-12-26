# A separation survives opening a child again under one name

The parent is opened, written through its child and folded, twice in a row, and
the child takes the same name both times. Neither write changes what the parent
covers.

```c filename=t.c
struct vec { int *data; int len; int cap; };
void f(struct vec *m, int *z) {
    m->len = 3;
    m->len = 1;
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

void f(struct vec* m, int32* z) {
    owns l: outer(m);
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
pass
```
