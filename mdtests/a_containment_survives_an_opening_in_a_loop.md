# A containment survives an opening in a loop

The fold says the buffer covers what it did at the head of the loop, which
contains `z`. Closing the invariant follows the two.

```c filename=a_containment_survives_an_opening_in_a_loop.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int i = 0; while (i < 3) { m->len = 2; n->len = 1; i = i + 1; }
}
```

```click
import click::separation;
verifying "a_containment_survives_an_opening_in_a_loop.c";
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
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i;
        invariant i <= 3;
        invariant contains(l, memory(*z));
        decreases 3 - i;
        owns l: R(n);
        owns l2: R(m);
        owns *q;
        maintain by {
            unfold(l2);
            step();
            fold(l2);
            unfold(l);
            step();
            fold(l);
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
