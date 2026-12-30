# A block given away comes back in a resource that names it

`d(x)` hides a pointer but says that it equals `x`, so the block at `x` came back.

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
    let q: int32* where q == x;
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
pass
```
