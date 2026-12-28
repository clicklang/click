# A separation does not survive a call before an opening in a loop

`swp` exchanges the two buffers and promises nothing about where they are. The
opening after it, and the one in the next iteration, start from what the call
returned.

```c filename=a_separation_does_not_survive_a_call_before_an_opening_in_a_loop.c
struct vec { int *data; int len; int cap; };
void swp(struct vec *n, struct vec *m) { int *t = n->data; n->data = m->data; m->data = t; }
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int i = 0; while (i < 3) { swp(n, m); n->len = 1; i = i + 1; }
}
```

```click
import click::separation;
verifying "a_separation_does_not_survive_a_call_before_an_opening_in_a_loop.c";
resource R(p: struct vec*) {
    field cap: int32;
    owns *p;
    owns p->data[0..4];
    fact p->cap == cap;
}
void swp(struct vec* n, struct vec* m) { owns a: R(n); owns b: R(m); } by { unfold(a); unfold(b); step(); step(); step(); step(); fold(b); fold(a); step_until(function.exit); close(); }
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
            step(swp, { a: l, b: l2 });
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
fail: `separate(l, memory(z[0..1]))` remained open
```
