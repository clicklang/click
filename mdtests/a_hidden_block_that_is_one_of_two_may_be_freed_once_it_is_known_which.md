# A hidden block that is one of two may be freed once it is known which

The body hides the block at `x` or the one at `y`. The proof opens it, decides
which one it is, and folds it again. The call frees the pointer the fold closed
the body with.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int n) {
    int c = 0;
    ec(x, y, n);
    return c;
}
```

```click
verifying "t.c";
resource c(x: int32*, y: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact q == x or q == y;
}
extern void ec(int32* x, int32* y, int32 n) { consumes c(x, y, n); }
int32 f(int32* x, int32* y, int32 n) {
    consumes c(x, y, n);
    ensures 0 == 0;
} by {
    let { q: r } = unfold(c(x, y, n));
    if r == x {
        fold(c(x, y, n));
        step_until(function.exit);
        close();
    } else {
        fold(c(x, y, n));
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
