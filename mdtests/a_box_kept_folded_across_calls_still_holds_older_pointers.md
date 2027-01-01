# A box kept across calls keeps its pointer

Neither call is given `b->p`, so it is still the pointer that `q` copied.
`a_box_lent_before_a_later_call_may_hold_a_new_block.md` is the refused twin.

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
    step();
    step();
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
pass
```
