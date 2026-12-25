# Unfolding a whole clause does not make a range longer than one may be

The clause owns `n` separate cells. The guards bound `n` by 1,073,741,823, the
most `int32` cells one range holds, but an `int64` range holds at most
536,870,911. `g` reads that limit from the range it owns. Without the check,
`f` was proved to return 1, and with 600,000,000 real cells it returns 0.

```c filename=cells.c
int g(int64* d, int n) { return n <= 536870911; }
int f(int64* d, int* occ, int n) { return g(d, n); }
```

```click
resource cells(d: int64*, occ: int32*, n: int32) {
    owns occ[0..n];
    forall (k: int32) where 0 <= k and k < n {
        if occ[k] == 0 {
            owns d[k..k + 1];
        }
    }
}

verifying "cells.c";

int32 g(int64* d, int32 n) {
    owns d[0..n];
    ensures result == 1;
}

int32 f(int64* d, int32* occ, int32 n) {
    consumes cells(d, occ, n);
    requires 0 < n;
    requires forall (k: int32) { 0 <= k and k < n implies occ[k] == 0 };
    ensures result == 1;
} by {
    unfold(cells(d, occ, n));
    unfold(cells(d, occ, n)[..]);
    step();
    step();
    close();
}
```

```expect
fail: the unfolded cells may not fit in one `int32` range
```
