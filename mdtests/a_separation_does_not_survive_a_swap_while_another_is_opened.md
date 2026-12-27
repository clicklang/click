# A separation does not survive a swap where another resource was opened

The second buffer is opened and folded first. What that says is about the second
buffer, and nothing about the first.

```c filename=a_separation_does_not_survive_a_swap_while_another_is_opened.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int i = 0; while (i < 3) { m->len = 1; { int *t = n->data; n->data = m->data; m->data = t; } i = i + 1; }
}
```

```click
import click::separation;
verifying "a_separation_does_not_survive_a_swap_while_another_is_opened.c";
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
            unfold(l2);
            step();
            fold(l2);
            unfold(l);
            unfold(l2);
            step();
            step();
            step();
            step();
            fold(l);
            fold(l2);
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
