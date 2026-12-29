# A pointer stays usable after a call that keeps a block whose size has no stated bound

`op` says that the cell and the array's case are unchanged, so the holder still owns the array `p` points
to, though the array's body does not say that `n * 8` is in range.

```c filename=t.c
struct box { int *cell; };
void op(struct box *b, int n);
int f(struct box *b, int n) {
    int *p = b->cell;
    op(b, n);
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
    ensures h.mode == old(h.mode);
}

int32 f(struct box* b, int32 n) {
    requires n >= 1;
    requires n <= 100;
    owns h: holder(b, n);
    ensures 0 == 0;
} by {
    step();
    step();
    step(op, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
