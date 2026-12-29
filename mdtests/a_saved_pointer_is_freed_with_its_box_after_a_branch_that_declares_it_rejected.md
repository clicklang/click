# A saved pointer is freed with its box after a branch that declares the box

The `ensuring` lists the box, which one arm lends, and `end` frees the block in it.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
void look(struct box *b);
int f(struct box *b, int *w, int k) {
    int *x = b->p;
    if (k) { look(b); }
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

extern void end(struct box* b) { consumes held_box(b); produces b->p; }
extern void look(struct box* b) { owns held_box(b); ensures b->p == old(b->p); }

int32 f(struct box* b, int32* w, int32 k) {
    consumes held_box(b);
    produces b->p;
    ensures 0 == 0;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    branch ensuring { owns held_box(b); } { true => { step(); } false => { } }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
