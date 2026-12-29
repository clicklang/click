# A call that takes a count known to be one frees a hidden block

`k` is one, so the call takes the single instance the function holds, and may
free the block at `x`. The caller passes the count as a term, never as `1`.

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
    consumes k of c(x);
}
int32 f(int32* x, int32* y, int32 k) {
    requires k == 1;
    consumes c(x);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
