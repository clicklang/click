# A block is not usable after a call returns another of an unbounded size

Nothing bounds `n` for the caller, but whoever folded `array` evaluated `n * 8`,
so the block it could own is known, and it is not the one at `p`.

```c filename=t.c
int *trade(int *p, int n);
void drop(int *p, int n);
int f(int *p, int n) {
    int *r = 0;
    r = trade(p, n);
    int u = p == 0;
    drop(r, n);
    return u;
}
```

```click
verifying "t.c";

spec enum Kind { Empty, Full }

resource box(p: int32*) {
    field kind: Kind;
    match kind {
        Kind::Empty => { fact p == 0; },
        Kind::Full => {
            owns p[0..1];
            owns allocation(p, 4);
            fact p != 0;
        },
    }
}

resource array(p: int32*, n: int32) {
    field kind: Kind;
    match kind {
        Kind::Empty => { fact p == 0; },
        Kind::Full => {
            fact 1 <= n;
            owns p[0..n];
            owns allocation(p, n * 8);
            fact p != 0;
        },
    }
}

extern int32* trade(int32* p, int32 n) {
    consumes h: box(p);
    produces k: array(result, n);
    ensures result != p;
}

extern void drop(int32* p, int32 n) { consumes h: array(p, n); }

int32 f(int32* p, int32 n) {
    consumes h: box(p);
    requires p != 0;
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    let { k: k } = step(trade, { h: h });
    step_until(statement(3).entry);
    step(drop, { h: k });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
