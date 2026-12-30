# A pointer is not usable after a loop that keeps its cell but not the case that owns the block

`op` keeps the holder's cell, but may free the array and leave the case `Empty`.
Only `ensures h.mode == old(h.mode)` and an invariant like it would rule that out.

```c filename=t.c
struct box { int *cell; };
void op(struct box *b, int n);
int f(struct box *b, int n, int k) {
    int *p = b->cell;
    while (k > 0) {
        op(b, n);
        k = k - 1;
    }
    return p == 0;
}
```

```click
verifying "t.c";

spec enum Mode { Empty, Full }

resource array(q: int32*, n: int32) {
    field mode: Mode;
    match mode {
        Mode::Empty => { },
        Mode::Full => {
            owns q[0..n];
            owns allocation(q, n * 8);
        },
    }
}

resource holder(b: struct box*, n: int32) {
    field c: int32*;
    field mode: Mode;
    owns b->cell;
    fact b->cell == c;
    owns in: array(b->cell, n);
    fact in.mode == mode;
}

extern void op(struct box* b, int32 n) {
    owns h: holder(b, n);
    ensures h.c == old(h.c);
}

int32 f(struct box* b, int32 n, int32 k) {
    requires n >= 1;
    requires n <= 100;
    owns h: holder(b, n);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        owns h: holder(b, n);
        invariant h.c == old(h.c);
        maintain by {
            step(op, { h: h });
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
