# An array stays usable after another of unknown size is freed

Neither size is known. The caller holds both arrays, so freeing one leaves the
other alone.

```c filename=t.c
void drop(int *p);
int f(int *p, int *q) {
    drop(p);
    int u = q == 0;
    drop(q);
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

extern void drop(int32* p) { consumes h: array(p); }

int32 f(int32* p, int32* q) {
    consumes h: array(p);
    consumes j: array(q);
    requires p != 0;
    ensures 0 == 0;
} by {
    step(drop, { h: h });
    step_until(statement(2).entry);
    step(drop, { h: j });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
