# A saved pointer may be freed in a loop

A pass frees the block `x` points to and puts another in the box.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
void begin(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    int i = 0;
    while (i < 1) {
        end(b);
        begin(b);
        i = i + 1;
    }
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
extern void begin(struct box* b) { consumes b->p; produces held_box(b); }

int32 f(struct box* b) {
    owns held_box(b);
    ensures 0 == 0;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    step_until(loop(0).entry);
    loop {
        decreases 1 - i;
        invariant 0 <= i and i <= 1;
        owns held_box(b);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
