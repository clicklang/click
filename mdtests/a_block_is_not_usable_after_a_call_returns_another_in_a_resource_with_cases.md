# A block is not usable after a call returns another in a resource with cases

`trade` takes the box at `p` and gives back one at another pointer. A box can own
only the allocation its cases name, at its own parameter, so nothing the caller
holds owns the block at `p`, which may be freed.

```c filename=t.c
int *trade(int *p);
void drop(int *p);
int f(int *p) {
    int *r = 0;
    r = trade(p);
    int u = p == 0;
    drop(r);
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

extern int32* trade(int32* p) {
    consumes h: box(p);
    produces k: box(result);
    ensures result != p;
}

extern void drop(int32* p) { consumes h: box(p); }

int32 f(int32* p) {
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
