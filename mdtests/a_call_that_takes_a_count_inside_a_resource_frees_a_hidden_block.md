# A call that takes a count inside a resource frees a hidden block

The count is a clause of `counted(x, k)`. The call opens both to see which blocks
it may free.

```c filename=t.c
void ek(int *x, int *y, int k);
int f(int *x, int *y, int k) {
    ek(x, y, k);
    return x == 0;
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
    consumes counted(x, k);
}
int32 f(int32* x, int32* y, int32 k) {
    requires k == 1;
    consumes counted(x, k);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
