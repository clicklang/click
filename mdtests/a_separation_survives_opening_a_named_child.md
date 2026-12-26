# A separation survives opening a named child

Nothing is written while the child is open, and the later write is to `*q`.

```c filename=a_separation_survives_opening_a_named_child.c
struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *n, int *q, int *z, int k) {
    *q = 1;
}
```

```click
import click::separation;
verifying "a_separation_survives_opening_a_named_child.c";
resource vecf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..p->cap]; fact p->cap == cap; fact 0 <= p->len; fact 1 <= p->cap; fact p->cap <= 1000; }
resource boxf(p: struct box*) { field size: int32; owns *p; owns inner: vecf(p->v); fact inner.cap == size; }
void f(struct box* n, int32* q, int32* z, int32 k) {
owns l: boxf(n);
owns *q;
requires separate(l, memory(*z));
ensures separate(l, memory(*z));
} by {
let { inner: w } = unfold(l);
unfold(w);
fold(w);
fold(l);
step_until(function.exit);
close();
}
```

```expect
pass
```
