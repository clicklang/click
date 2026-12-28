# A box kept folded across calls still holds older pointers

`tick` may make a block inside `token`, but `bx(b)` stayed with `f`, so `b->p`
is older. The body's `b->p[0..1]` goes through memory; the clause for `b->p`
itself is what counts. `a_box_lent_before_a_later_call_may_hold_a_new_block.md` is the
refused twin.

```c filename=t.c
struct box { int *p; };
void tick(void);
int f(struct box *b) {
    int *q;
    int d;
    q = b->p;
    tick();
    tick();
    d = q == b->p;
    return d;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
}

abstract resource token(n: int32);

extern void tick() {
    owns token(0);
}

int32 f(struct box* b) {
    owns bx(b);
    owns token(0);
    ensures 0 == 0;
} by {
    step();
    step();
    unfold(bx(b));
    step();
    fold(bx(b));
    step();
    step();
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
pass
```
