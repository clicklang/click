# A fold cannot package a reversed owned range

`p[0..k]` with `k < 0` names no cell, so its endpoints alone place it inside
`p[0..n]`. Taking it out would leave `p[k..n]`, which holds `p[-1]`, a cell the
function never owned: the store would verify, and a caller holding `q[0..2]`
and passing `q + 1` would keep a stale `q[0]`. Holding a folded `buf(p, k)`
also states `0 <= k`, so the fold owes that order.

```c filename=overrun.c
void overrun(int *p, int k, int n) {
    p[-1] = 7;
}
```

```click
resource buf(p: int32*, k: int32) { owns p[0..k]; }

verifying "overrun.c";

void overrun(int32 *p, int32 k, int32 n) {
    requires k <= -1;
    requires 0 < n;
    owns p[0..n];
} by {
    fold(buf(p, k));
    step();
    unfold(buf(p, k));
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns p[0..k]`
```
