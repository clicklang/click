# A nested index with the same name keeps its own range

The inner `k` ranges over `0..9`. The outer `k`, which ranges over `0..1`, is a
different variable and must not supply the range for `p[k]`. Otherwise `zeros(p)`
claims cells it does not own, and `f` returns 1 where `result == 0` is claimed.

```c filename=zeros.c
int g(int *p) { return p[5]; }
int f(int *p) { p[5] = 1; return g(p); }
```

```click
resource zeros(p: int32*) { owns p[0..1]; fact forall (k: int32) { 0 <= k and k < 1 implies (forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }) }; }
verifying "zeros.c";
int32 g(int32 *p) {
    owns zeros(p);
    views p[1..9];
    ensures result == 0;
} by {
    unfold(zeros(p));
    have forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 } by { instantiate(forall (k: int32) { 0 <= k and k < 1 implies (forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }) }, 0); close(); }
    have p[5] == 0 by { instantiate(forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }, 5); close(); }
    fold(zeros(p));
    step_until(function.exit);
    close();
}
int32 f(int32 *p) {
    owns zeros(p);
    owns p[1..9];
    ensures result == 0;
}
```

```expect
fail: fact reads `p[k]` without a covering contained memory resource with current read authority
```
