# A loop may replace a block its resource names by a witness

Any pass may free the block that `x` points to, through `op`.

```c filename=t.c
struct box { int *p; };
void op(struct box *b);
int f(struct box *b, int n) {
    int *x = b->p;
    int i = 0;
    while (i < n) {
        op(b);
        i = i + 1;
    }
    return x == 0;
}
```

```click
verifying "t.c";

resource st(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void op(struct box* b) {
    owns st(b);
}

int32 f(struct box* b, int32 n) {
    owns st(b);
    requires n >= 0;
    ensures 0 == 0;
} by {
    let { q: q0 } = unfold(st(b));
    step();
    step();
    step();
    step();
    fold(st(b));
    loop {
        owns st(b);
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
