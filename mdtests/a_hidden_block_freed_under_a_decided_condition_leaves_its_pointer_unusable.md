# A hidden block freed under a decided condition leaves its pointer unusable

The body says `x` is the block it hides when `n` is one. Each side of the proof
`if` knows whether it is. Where it is, the call freed the block at `x`.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int n) {
    int c = 0;
    ec(x, y, n);
    if (n == 1) { c = x == 0; }
    return c;
}
```

```click
verifying "t.c";
resource c(x: int32*, y: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact n == 1 implies q == x;
}
extern void ec(int32* x, int32* y, int32 n) { consumes c(x, y, n); }
int32 f(int32* x, int32* y, int32 n) {
    consumes c(x, y, n);
    ensures 0 == 0;
} by {
    if n == 1 {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
