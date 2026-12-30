# a block freed after a loop that holds its owner by an equal name is unusable

The loop declares the box as `c`, which equals `b`. Its passes may put another
block in it, so the pointer saved before is not usable once the block ends.

```c filename=owner.c
struct box { int *p; };
void rn(struct box *b);
int f(struct box *b, struct box *c, int k) {
    int *x = b->p;
    int i = 0;
    while (i < k) {
        rn(b);
        i = i + 1;
    }
    int d = x == b->p;
    return d;
}
```

```click
verifying "owner.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

extern void rn(struct box* b) { owns bx(b); }

int32 f(struct box* b, struct box* c, int32 k) {
    requires b == c;
    owns bx(b);
    ensures result == 1;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        invariant 0 <= i;
        invariant b == c;
        owns bx(c);
        maintain by {
            step();
            step();
            close();
        }
    }
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
