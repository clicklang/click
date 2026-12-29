# A call may free a hidden block that the caller does not use again

The body leaves open whether the block is at `x` or at `y`. The call borrows the
resource, and may give it back around another block. Only `z` is used after it.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int *z, int n) {
    ec(x, y, n);
    return z == 0;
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
extern void ec(int32* x, int32* y, int32 n) { owns c(x, y, n); }
int32 f(int32* x, int32* y, int32* z, int32 n) {
    owns c(x, y, n);
    ensures 0 == 0;
}
```

```expect
pass
```
