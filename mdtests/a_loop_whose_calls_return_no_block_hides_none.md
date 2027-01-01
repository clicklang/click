# A box's pointer is compared after a loop whose calls do not take it

`tick` takes no resource, and the invariant says that `b->p` is still `q`.
`a_block_a_loop_renewed_is_not_compared_with_a_stale_pointer.md` has a loop that
replaces the block.

```c filename=t.c
struct box { int *p; };
void tick(void);
int f(struct box *b) {
    int *q;
    int d;
    int i;
    q = b->p;
    i = 0;
    while (i < 2) {
        tick();
        i = i + 1;
    }
    d = q == b->p;
    return d;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

extern void tick() {
    ensures 0 == 0;
}

int32 f(struct box* b) {
    owns bx(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    unfold(bx(b));
    step();
    step_until(loop(0).entry);
    loop {
        invariant q == b->p;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
pass
```
