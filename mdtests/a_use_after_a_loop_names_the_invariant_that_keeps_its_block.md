# A use after a loop names the invariant that keeps its block

`look` leaves the block of `b` alone, but the loop does not say so. The refusal
gives the line to add; `a_loop_that_states_it_keeps_a_block_leaves_its_pointer_usable.md`
is this proof with that line.

```c filename=t.c
struct box { int *p; };
struct bex { int *p; };

void look(struct box *b);
void refill(struct bex *e);

int f(struct box *b, struct bex *e, int n, int s) {
    int *x = b->p;
    int i = 0;
    while (i < n) {
        if (s == 0) {
            look(b);
        }
        refill(e);
        i = i + 1;
    }
    return x == 0;
}
```

```click
verifying "t.c";

resource held(b: struct box*) {
    field q: int32*;
    owns *b;
    owns b->p[0..1];
    owns allocation(b->p, 4);
    fact b->p == q;
}

resource other(e: struct bex*) {
    field r: int32*;
    owns *e;
    owns e->p[0..1];
    owns allocation(e->p, 4);
    fact e->p == r;
}

extern void look(struct box* b) {
    owns h: held(b);
    ensures h.q == old(h.q);
}

extern void refill(struct bex* e) {
    owns o: other(e);
}

int32 f(struct box* b, struct bex* e, int32 n, int32 s) {
    owns hb: held(b);
    owns oe: other(e);
    requires n >= 0;
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step_until(loop(0).entry);
    loop {
        owns hb: held(b);
        owns oe: other(e);
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the loop before this may have replaced the block in `held(b)`, which `x` was read from; if no pass does, state it in the loop: invariant hb.q == at(loop(0).entry, hb.q);
```
