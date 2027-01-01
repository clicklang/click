# A loop that does not list a box keeps its pointer

The loop takes only `token`, so its body cannot change `b->p`. After it, `q` and
`b->p` are still one pointer, which is enough to compare them.
`a_loop_that_lends_a_box_may_hide_a_new_block.md` is the refused twin.

```c filename=t.c
struct box { int *p; };
void tick(void);
void renew(struct box *b);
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

abstract resource cell(p: int32*);

resource bx(b: struct box*) {
    owns b->p;
    owns cell(b->p);
}

abstract resource token(n: int32);

extern void tick() {
    owns token(0);
}

extern void renew(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b) {
    owns bx(b);
    owns token(0);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    unfold(bx(b));
    step();
    step_until(loop(0).entry);
    loop {
        owns token(0);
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
