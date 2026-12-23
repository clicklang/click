# One element of a clause may not be longer than a range may be

Each element is 600,000,000 `int64` cells, and a range with `int32` bounds holds
at most 536,870,911. `g` relies on that limit.

```c filename=cells.c
int g(int64* d, int a, int b) { return (unsigned)b - (unsigned)a <= 536870911u; }
int f(int64* d, int* occ) { return g(d, 0, 600000000); }
```

```click
resource blocks(d: int64*, occ: int32*) {
    owns occ[0..1];
    forall (k: int32) where 0 <= k and k < 1 {
        if occ[k] == 0 {
            owns d[600000000 * k..600000000 * k + 600000000];
        }
    }
}

verifying "cells.c";

int32 g(int64* d, int32 a, int32 b) {
    owns d[a..b];
    ensures result == 1;
}

int32 f(int64* d, int32* occ) {
    consumes blocks(d, occ);
    requires occ[0] == 0;
    ensures result == 1;
} by {
    unfold(blocks(d, occ));
    unfold(blocks(d, occ)[0]);
    step();
    step();
    close();
}
```

```expect
fail: the unfolded cells may not fit in one `int32` range
```
