# A containment does not survive a swap after an opening

The first buffer is given back as it was, then trades places with the second.
The chain of what each fold said stops at the trade.

```c filename=a_containment_does_not_survive_a_swap_after_an_opening.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    n->len = 1; { int *t = n->data; n->data = m->data; m->data = t; }
}
```

```click
import click::separation;
verifying "a_containment_does_not_survive_a_swap_after_an_opening.c";
resource R(p: struct vec*) {
    field cap: int32;
    owns *p;
    owns p->data[0..4];
    fact p->cap == cap;
}
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
    owns l: R(n);
    owns l2: R(m);
    owns *q;
    requires contains(l, memory(*z));
    ensures contains(l, memory(*z));
} by {
    unfold(l);
    step();
    fold(l);
    unfold(l);
    unfold(l2);
    step();
    step();
    step();
    step();
    fold(l2);
    fold(l);
    step_until(function.exit);
    close();
}
```

```expect
fail: did not retain a complete proof
```
