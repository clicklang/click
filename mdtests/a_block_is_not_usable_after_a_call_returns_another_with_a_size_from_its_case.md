# A block is not usable after a call returns another with a size from its case

Neither block has a size the caller knows, but the two start at different
pointers, so nothing it holds owns the block at `p`.

```c filename=t.c
int *resize(int *p);
void drop(int *p);
int f(int *p) {
    int *r = 0;
    r = resize(p);
    int u = p == 0;
    drop(r);
    return u;
}
```

```click
verifying "t.c";

spec enum Size { None, Some(int32) }

resource array(p: int32*) {
    field size: Size;
    match size {
        Size::None => { fact p == 0; },
        Size::Some(n) => {
            fact 1 <= n;
            fact n <= 100;
            owns p[0..n];
            owns allocation(p, n * 4);
            fact p != 0;
        },
    }
}

extern int32* resize(int32* p) {
    consumes h: array(p);
    produces k: array(result);
    ensures result != p;
}

extern void drop(int32* p) { consumes h: array(p); }

int32 f(int32* p) {
    consumes h: array(p);
    requires p != 0;
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    let { k: k } = step(resize, { h: h });
    step_until(statement(3).entry);
    step(drop, { h: k });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
