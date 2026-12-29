# A hidden block named by a choice is freed with the pointer chosen

`n` is one, so the choice is `x`: the block the body hides is the one at `x`,
and the call may free it.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int n) {
    int c = 0;
    ec(x, y, n);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";
resource c(x: int32*, y: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact q == (if n == 1 { x } else { y });
}
extern void ec(int32* x, int32* y, int32 n) { consumes c(x, y, n); }
int32 f(int32* x, int32* y, int32 n) {
    requires n == 1;
    consumes c(x, y, n);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
