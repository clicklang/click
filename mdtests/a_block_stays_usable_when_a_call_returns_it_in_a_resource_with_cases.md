# A block stays usable when a call returns it in a resource with cases

`trade` gives back the box it took, so the caller still holds the block at `p`.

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
    ensures result == p;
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
pass
```
