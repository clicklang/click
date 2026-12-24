# A bounded clause unfolds to one range

The bound on `n` keeps the `int64` cells within what one `int32` range may
hold, so the whole clause becomes `d[0..n]`.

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
    requires n <= 536870911;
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
pass
```
