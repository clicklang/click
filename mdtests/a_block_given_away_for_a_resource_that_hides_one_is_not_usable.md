# A block given away for a resource that hides one is not usable

`d(x)` does not say which block it owns. `op` may have freed the block at `x` and
allocated another.

```c filename=t.c
void op(int *x);
int f(int *x) {
    op(x);
    return x == 0;
}
```

```click
verifying "t.c";

resource d(x: int32*) {
    let q: int32* where 0 == 0;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void op(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
    produces d(x);
}

int32 f(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
    produces d(x);
} by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
