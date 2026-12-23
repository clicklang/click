# A fold cannot package a reversed viewed range

A holder of `buf(p, k)` reads `0 <= k` from its viewed `p[0..k]`, as `g` does.
Folding it at `k == -1` would hand `f` that order as a call result and prove
`false`, so the fold must establish the order itself.

```c filename=reversed.c
void g(int *p, int k) { }
int f(int *p, int k) { g(p, k); return 0; }
```

```click
resource buf(p: int32*, k: int32) { views p[0..k]; }

verifying "reversed.c";

void g(int32 *p, int32 k) {
    owns buf(p, k);
    ensures 0 <= k;
} by {
    unfold(buf(p, k));
    have 0 <= k by { close(); }
    fold(buf(p, k));
    step_until(function.exit);
    close();
}

int32 f(int32 *p, int32 k) {
    requires k == -1;
    views p[0..1];
    ensures result == 1;
} by {
    fold(buf(p, k));
    step();
    have false by { deduce(k == -1, 0 <= k); }
    close();
}
```

```expect
fail: missing resource fact `views p[0..k]`
```
