# A block is not usable after a call frees it with a size from its case

The size of the block is `n`, a value of the case `array` is in, which the caller
does not know. The block starts at `p` whatever its size, so `p` is not usable.

```c filename=t.c
void drop(int *p);
int f(int *p) {
    drop(p);
    return p == 0;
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

int32 f(int32* p) {
    consumes h: array(p);
    requires p != 0;
    ensures 0 == 0;
} by {
    step(drop, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
