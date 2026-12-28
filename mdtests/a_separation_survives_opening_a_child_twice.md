# A separation survives opening a child twice

The inner buffer is opened twice inside one opening of the box, and folded where
no statement stands between. No program point names the buffer in the middle,
but the box still covers what it covered.

```c filename=a_separation_survives_opening_a_child_twice.c
struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *n, int *q, int *z, int *w) {
    n->v->len = 1; *q = 1;
}
```

```click
import click::separation;
verifying "a_separation_survives_opening_a_child_twice.c";
resource C(p: struct vec*) {
    field cap: int32;
    owns *p;
    owns p->data[0..4];
    fact p->cap == cap;
}
resource B(p: struct box*) {
    field size: int32;
    owns *p;
    owns inner: C(p->v);
    fact inner.cap == size;
}
void f(struct box* n, int32* q, int32* z, int32* w) {
    owns l: B(n);
    owns *q;
    owns w[0..4];
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    let { inner: w1 } = unfold(l);
    unfold(w1);
    step();
    fold(w1);
    unfold(w1);
    step();
    fold(w1);
    fold(l);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
