# A saved pointer is freed with its box inside another resource

`wrap` puts the box in a crate, and `end` frees the block of the box in it.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
void wrap(struct box *b);
int f(struct box *b, int *w, int k) {
    int *x = b->p;
    wrap(b);
    end(b);
    return x == 0;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

resource crate(b: struct box*) {
    owns held_box(b);
}

extern void end(struct box* b) { consumes crate(b); produces b->p; }
extern void wrap(struct box* b) { consumes held_box(b); produces crate(b); }

int32 f(struct box* b, int32* w, int32 k) {
    consumes held_box(b);
    produces b->p;
    ensures 0 == 0;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
