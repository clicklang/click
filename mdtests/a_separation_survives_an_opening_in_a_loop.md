# A separation survives an opening in a loop

Each iteration opens the buffer, writes through it and folds it again. The
opening rewrites memory into a view the proof reads, which writes nothing, so
what the fold gives back still compares with what was opened.

```c filename=a_separation_survives_an_opening_in_a_loop.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int i = 0; while (i < 3) { m->len = 2; n->len = 1; i = i + 1; }
}
```

```click
import click::separation;
verifying "a_separation_survives_an_opening_in_a_loop.c";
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
    requires separate(l2, memory(*z));
    ensures separate(l2, memory(*z));
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i;
        invariant i <= 3;
        invariant separate(l, memory(*z));
        invariant separate(l2, memory(*z));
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
