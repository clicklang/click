# A pointer beside a count known to be one is usable after the call

The call may free the block at `x`, and the function still owns the cell at `y`.

```c filename=t.c
void ek(int *x, int *y, int k);
int f(int *x, int *y, int k) {
    ek(x, y, k);
    return y == 0;
}
```

```click
verifying "t.c";
resource c(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact q == x;
}
resource counted(x: int32*, k: int32) {
    owns k of c(x);
}
extern void ek(int32* x, int32* y, int32 k) {
    requires 0 <= k;
    consumes k of c(x);
}
int32 f(int32* x, int32* y, int32 k) {
    requires k == 1;
    consumes k of c(x);
    owns y[0..1];
    ensures 0 == 0;
}
```

```expect
pass
```
