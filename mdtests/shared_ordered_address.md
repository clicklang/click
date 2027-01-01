# A sampled pointer cannot hide an atomic cell from a stable view

The address must be available when the contract reserves the cells.
An equality learned inside the opening comes too late to check the
view of the second cell.

```c filename=ordered.c
#include <stdatomic.h>

int raise_high(atomic_int *x, atomic_int *y) {
    (void)x;
    return atomic_exchange(y, 2147483647);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "ordered.c";

resource cells(x: void*, y: void*) {
    field q: void*;
    field low: int32;
    field high: int32;
    owns a: atomic_cell(x);
    owns b: atomic_cell(q);
    fact q == y;
    fact a.value == low;
    fact b.value == high;
}

int32 raise_high(atomic_int* x, atomic_int* y) {
    shares cells(x, y) as pair;
    views (y as (uint8*))[1..3];
} by {
    step();
    with(pair) {
        step(atomic_exchange, { c: pair.b });
    }
    step();
    close();
}
```

```expect
fail: `shares` requires opaque children at fixed addresses
```
