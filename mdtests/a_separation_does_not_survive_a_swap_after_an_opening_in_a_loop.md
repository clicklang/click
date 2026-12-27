# A separation does not survive a swap after an opening in a loop

Each iteration opens the first buffer and gives it back, then swaps the two
buffers. `z` can point into the second, so the claim is false after one
iteration.

```c filename=a_separation_does_not_survive_a_swap_after_an_opening_in_a_loop.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int i = 0; while (i < 3) { n->len = 1; { int *t = n->data; n->data = m->data; m->data = t; } i = i + 1; }
}
```

```click
import click::separation;
verifying "a_separation_does_not_survive_a_swap_after_an_opening_in_a_loop.c";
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
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i;
        invariant i <= 3;
        invariant separate(l, memory(*z));
        decreases 3 - i;
        owns l: R(n);
        owns l2: R(m);
        owns *q;
        maintain by {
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
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `separate(l, memory(z[0..1]))` remained open
```
