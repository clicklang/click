# A box both arms leave folded still holds older pointers

Each arm's call may make a block, but neither is given `bx(b)`.
`a_box_one_arm_lends_may_hold_a_new_block.md` is the refused twin.

```c filename=t.c
struct box { int *p; };
void tick(void);
void renew(struct box *b);
int f(struct box *b, struct box *c, int n) {
    int *q;
    int d;
    q = b->p;
    if (n) {
        tick();
    } else {
        renew(c);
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

abstract resource token(n: int32);

extern void tick() {
    owns token(0);
}

extern void renew(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b, struct box* c, int32 n) {
    owns bx(b);
    owns bx(c);
    owns token(0);
    ensures 0 == 0;
} by {
    step();
    step();
    unfold(bx(b));
    step();
    fold(bx(b));
    branch {
        true => { step(); }
        false => { step(); }
    }
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
pass
```
